import AmmMath.TickMath

open AmmMath.TickMath

namespace TickCarry

private def factors : List Nat := BIT0_FACTOR :: FACTORS.map Prod.snd

private def indexed : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | c :: cs, i => (i, c) :: indexed cs (i + 1)

private def applyFactors : List Nat → Nat → Nat → Nat
  | [], _, r => r
  | c :: cs, a, r =>
      applyFactors cs (a / 2) (if a.testBit 0 then mulShift r c else r)

private theorem applyFactors_eq (cs : List Nat) (a i r : Nat) :
    applyFactors cs (a / 2^i) r = applyBits a (indexed cs i) r := by
  induction cs generalizing i r with
  | nil => rfl
  | cons c cs ih =>
    have hbit : (a / 2^i).testBit 0 = a.testBit i := by
      rw [Nat.testBit_div_two_pow, Nat.zero_add]
    have hdiv : (a / 2^i) / 2 = a / 2^(i+1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    simp only [applyFactors, indexed, applyBits, hbit, hdiv, ih]

private theorem ratio_eq (a : Nat) : applyFactors factors a Q64 = ratioAtAbsTick a := by
  change applyFactors (BIT0_FACTOR :: FACTORS.map Prod.snd) a Q64 = _
  simp only [applyFactors, ratioAtAbsTick]
  have hseed : mulShift Q64 BIT0_FACTOR = BIT0_FACTOR := rfl
  have hind : indexed (FACTORS.map Prod.snd) 1 = FACTORS := rfl
  rw [hseed]
  exact (applyFactors_eq _ a 1 _).trans (congrArg (fun fs => applyBits a fs _) hind)

private theorem mulShift_gap (r s d c : Nat) (h : s + d ≤ r) :
    mulShift s c + mulShift d c ≤ mulShift r c := by
  unfold mulShift
  calc
    s * c / Q64 + d * c / Q64 ≤ (s * c + d * c) / Q64 := Nat.div_add_div_le_add_div
    _ ≤ r * c / Q64 := by
      rw [← Nat.add_mul]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right c h)

/-- A step can apply its factor or keep both ratios unchanged. -/
private def gapLower : List Nat → Nat → Nat
  | [], d => d
  | c :: cs, d => gapLower cs (min d (mulShift d c))

private theorem applyFactors_gap (cs : List Nat) (a r s d : Nat) (h : s + d ≤ r) :
    applyFactors cs a s + gapLower cs d ≤ applyFactors cs a r := by
  induction cs generalizing a r s d with
  | nil => exact h
  | cons c cs ih =>
    simp only [applyFactors, gapLower]
    split
    · exact ih _ _ _ _ (Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right ..) _) (mulShift_gap r s d c h))
    · exact ih _ _ _ _ (Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left ..) _) h)

/-- Check the gap when the carry stops at this bit, then check the case where it continues. -/
private def carryCertificate (gap : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | c :: cs, r, s =>
      (decide (mulShift s c ≤ r) && decide (gap ≤ gapLower cs (r - mulShift s c))) &&
        carryCertificate gap cs (mulShift r c) s

private theorem carry_step (cs : List Nat) (gap a r s : Nat)
    (hcert : carryCertificate gap cs r s = true) (hbound : a + 1 < 2^cs.length) :
    applyFactors cs (a + 1) s + gap ≤ applyFactors cs a r := by
  induction cs generalizing a r s with
  | nil => simp at hbound
  | cons c cs ih =>
    simp only [carryCertificate, Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨⟨hr, hd⟩, htail⟩
    by_cases heven : a % 2 = 0
    · have h0 : a.testBit 0 = false := Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
      have h1 : (a + 1).testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
      have hdiv : (a + 1) / 2 = a / 2 := by omega
      have hgap := applyFactors_gap cs (a / 2) r (mulShift s c) (r - mulShift s c) (by omega)
      simp only [applyFactors, h0, h1, ite_true, Bool.false_eq_true, ite_false, hdiv]
      exact Nat.le_trans (Nat.add_le_add_left hd _) hgap
    · have h0 : a.testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
      have h1 : (a + 1).testBit 0 = false := Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega)
      have hdiv : (a + 1) / 2 = a / 2 + 1 := by omega
      simp only [List.length_cons, Nat.pow_succ] at hbound
      simp only [applyFactors, h0, h1, ite_true, Bool.false_eq_true, ite_false, hdiv]
      exact ih _ _ _ htail (by omega)

private theorem carry_certificate : carryCertificate 3808 factors Q64 Q64 = true := by decide

private theorem ratio_gap (a : Nat) (ha : a + 1 < 2^19) :
    ratioAtAbsTick (a + 1) + 3808 ≤ ratioAtAbsTick a := by
  have hlen : factors.length = 19 := rfl
  have h := carry_step factors 3808 a Q64 Q64 carry_certificate (hlen ▸ ha)
  simpa only [ratio_eq] using h

private theorem ratio_step (a : Nat) (ha : a + 1 < 2^19) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have h := ratio_gap a ha
  omega

private theorem quotient_lt {x y : Nat} (hx : 0 < x) (hxy : x < y) (hy : y ≤ Q64) :
    U128_MAX / y < U128_MAX / x := by
  let q := U128_MAX / y
  have hq : Q64 - 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2
    (Nat.le_trans (Nat.mul_le_mul_left _ hy) (by decide))
  have hxq : x ≤ q := by omega
  have hn : (q + 1) * x ≤ U128_MAX := calc
    (q + 1) * x = q * x + x := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ q * x + q := Nat.add_le_add_left hxq _
    _ = q * (x + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ q * y := Nat.mul_le_mul_left q (by omega)
    _ ≤ U128_MAX := Nat.div_mul_le_self _ _
  exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hx).2 hn)

private theorem adjacent (t : Int) (hlo : MIN_TICK ≤ t) (hhi : t < MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t + 1) := by
  by_cases hneg : t < 0
  · have habs : t.natAbs = (t + 1).natAbs + 1 := by omega
    have hbound : (t + 1).natAbs + 1 < 2^19 := by
      unfold MIN_TICK at hlo
      omega
    simpa only [sqrtPriceAtTick, ite_eq_right (show ¬0 < t by omega),
      ite_eq_right (show ¬0 < t + 1 by omega), habs] using ratio_step _ hbound
  · by_cases hzero : t = 0
    · subst t
      decide
    · have hp : 0 < t := by omega
      have hp' : 0 < t + 1 := by omega
      have habs : (t + 1).natAbs = t.natAbs + 1 := by omega
      have hbound : t.natAbs + 1 < 2^19 := by
        unfold MAX_TICK at hhi
        omega
      simp only [sqrtPriceAtTick, ite_eq_left hp, ite_eq_left hp', habs]
      apply quotient_lt
      · simpa only [habs] using (sqrt_price_at_tick_well_defined (t + 1)).1
      · exact ratio_step _ hbound
      · exact (sqrt_price_at_tick_well_defined t).2.1

private theorem strict_from_adjacent (t : Int) (d : Nat)
    (hlo : MIN_TICK ≤ t) (hhi : t + (d : Int) + 1 ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t + (d : Int) + 1) := by
  induction d with
  | zero => simpa using adjacent t hlo (by omega)
  | succ d ih =>
    have heq : t + ((d + 1 : Nat) : Int) + 1 = t + (d : Int) + 1 + 1 := by omega
    rw [heq]
    exact Nat.lt_trans (ih (by omega)) (adjacent _ (by omega) (by omega))

end TickCarry

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have heq : t + (((t' - t - 1).toNat : Nat) : Int) + 1 = t' := by omega
  simpa only [heq] using TickCarry.strict_from_adjacent t (t' - t - 1).toNat hlo (by omega)
