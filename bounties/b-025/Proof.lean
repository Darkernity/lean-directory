import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    have e1 : addLiq p a0 a1 = ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := Nat.sqrt (a0 * a1) }, Nat.sqrt (a0 * a1)) := by
      simp only [addLiq, if_pos hs]
    rw [e1]
    by_cases hm : Nat.sqrt (a0 * a1) = 0
    · show (removeLiq { p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := Nat.sqrt (a0 * a1) } (Nat.sqrt (a0 * a1))).2.1 ≤ a0 ∧ (removeLiq { p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := Nat.sqrt (a0 * a1) } (Nat.sqrt (a0 * a1))).2.2 ≤ a1
      simp only [removeLiq, hm]
      simp
    · have hmpos : 0 < Nat.sqrt (a0 * a1) := Nat.pos_of_ne_zero hm
      have key0 : Nat.sqrt (a0 * a1) * (p.r0 + a0) / Nat.sqrt (a0 * a1) = a0 := by
        rw [hr0, Nat.zero_add]; exact Nat.mul_div_cancel_left a0 hmpos
      have key1 : Nat.sqrt (a0 * a1) * (p.r1 + a1) / Nat.sqrt (a0 * a1) = a1 := by
        rw [hr1, Nat.zero_add]; exact Nat.mul_div_cancel_left a1 hmpos
      have hmin : min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) = Nat.sqrt (a0 * a1) := by omega
      show (removeLiq { p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := Nat.sqrt (a0 * a1) } (Nat.sqrt (a0 * a1))).2.1 ≤ a0 ∧ (removeLiq { p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := Nat.sqrt (a0 * a1) } (Nat.sqrt (a0 * a1))).2.2 ≤ a1
      simp only [removeLiq, hmin]
      show Nat.sqrt (a0 * a1) * (p.r0 + a0) / Nat.sqrt (a0 * a1) ≤ a0 ∧ Nat.sqrt (a0 * a1) * (p.r1 + a1) / Nat.sqrt (a0 * a1) ≤ a1
      exact ⟨by omega, by omega⟩
  · have e1 : addLiq p a0 a1 = ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) }, min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) := by
      simp only [addLiq, if_neg hs]
    rw [e1]
    generalize hgen : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hmin : min m (p.shares + m) = m := by omega
    have hgoal : (removeLiq { p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m } m).2.1 = m * (p.r0 + a0) / (p.shares + m) ∧ (removeLiq { p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m } m).2.2 = m * (p.r1 + a1) / (p.shares + m) := by
      simp only [removeLiq, hmin]
      exact ⟨trivial, trivial⟩
    rw [hgoal.1, hgoal.2]
    have hmi0 : m ≤ a0 * p.shares / p.r0 := by omega
    have hmi1 : m ≤ a1 * p.shares / p.r1 := by omega
    have hmul0 : m * p.r0 ≤ a0 * p.shares := by
      by_cases hr0 : p.r0 = 0
      · have hz : a0 * p.shares / p.r0 = 0 := by simp [hr0]
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero (hz ▸ hmi0)
        rw [hm0]; omega
      · have h2 : m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 := Nat.mul_le_mul hmi0 (by omega)
        have h3 : (a0 * p.shares / p.r0) * p.r0 ≤ a0 * p.shares := by have hdm := Nat.div_add_mod (a0 * p.shares) p.r0; have hc : (a0 * p.shares / p.r0) * p.r0 = p.r0 * (a0 * p.shares / p.r0) := Nat.mul_comm _ _; omega
        omega
    have hmul1 : m * p.r1 ≤ a1 * p.shares := by
      by_cases hr1 : p.r1 = 0
      · have hz : a1 * p.shares / p.r1 = 0 := by simp [hr1]
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero (hz ▸ hmi1)
        rw [hm0]; omega
      · have h2 : m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 := Nat.mul_le_mul hmi1 (by omega)
        have h3 : (a1 * p.shares / p.r1) * p.r1 ≤ a1 * p.shares := by have hdm := Nat.div_add_mod (a1 * p.shares) p.r1; have hc : (a1 * p.shares / p.r1) * p.r1 = p.r1 * (a1 * p.shares / p.r1) := Nat.mul_comm _ _; omega
        omega
    have hineq0 : m * (p.r0 + a0) ≤ (p.shares + m) * a0 := by
      have e1 : m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add _ _ _
      have e2 : (p.shares + m) * a0 = p.shares * a0 + m * a0 := Nat.add_mul _ _ _
      have hc : p.shares * a0 = a0 * p.shares := Nat.mul_comm _ _
      omega
    have hineq1 : m * (p.r1 + a1) ≤ (p.shares + m) * a1 := by
      have e1 : m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add _ _ _
      have e2 : (p.shares + m) * a1 = p.shares * a1 + m * a1 := Nat.add_mul _ _ _
      have hc : p.shares * a1 = a1 * p.shares := Nat.mul_comm _ _
      omega
    exact ⟨Nat.div_le_of_le_mul hineq0, Nat.div_le_of_le_mul hineq1⟩
