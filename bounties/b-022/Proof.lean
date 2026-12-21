import Geppetto

open LeanSVM

theorem u64_add_cancel_beq (a k c : UInt64) : (a + k == a + c) = (k == c) := by
  by_cases h : k = c
  · subst h; simp
  · have hne : a + k ≠ a + c := by
      intro heq
      apply h
      have h2 := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, UInt64.toNat_add] at h2
      have hk : k.toNat < 2 ^ 64 := k.toNat_lt
      have hc : c.toNat < 2 ^ 64 := c.toNat_lt
      have ha : a.toNat < 2 ^ 64 := a.toNat_lt
      have hkk : k.toNat = c.toNat := by omega
      exact UInt64.toNat_inj.mp hkk
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

theorem mem_writeU64_zero (s : SvmState) (a t : UInt64) (ht : t < 8) :
    (s.writeU64 a 0).mem (a + t) = 0 := by
  have e7 : (a + t == a + 4 + 2 + 1) = (t == 7) := by
    have h1 : a + 4 + 2 + 1 = a + 7 := by
      apply UInt64.toNat_inj.mp
      have ha : a.toNat < 2 ^ 64 := a.toNat_lt
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have h2 : (2 : UInt64).toNat = 2 := rfl
      have h1' : (1 : UInt64).toNat = 1 := rfl
      have h7 : (7 : UInt64).toNat = 7 := rfl
      simp only [UInt64.toNat_add, h4, h2, h1', h7]
      omega
    rw [h1]; exact u64_add_cancel_beq a t 7
  have e6 : (a + t == a + 4 + 2) = (t == 6) := by
    have h1 : a + 4 + 2 = a + 6 := by
      apply UInt64.toNat_inj.mp
      have ha : a.toNat < 2 ^ 64 := a.toNat_lt
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have h2 : (2 : UInt64).toNat = 2 := rfl
      have h6 : (6 : UInt64).toNat = 6 := rfl
      simp only [UInt64.toNat_add, h4, h2, h6]
      omega
    rw [h1]; exact u64_add_cancel_beq a t 6
  have e5 : (a + t == a + 4 + 1) = (t == 5) := by
    have h1 : a + 4 + 1 = a + 5 := by
      apply UInt64.toNat_inj.mp
      have ha : a.toNat < 2 ^ 64 := a.toNat_lt
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have h1' : (1 : UInt64).toNat = 1 := rfl
      have h5 : (5 : UInt64).toNat = 5 := rfl
      simp only [UInt64.toNat_add, h4, h1', h5]
      omega
    rw [h1]; exact u64_add_cancel_beq a t 5
  have e4 : (a + t == a + 4) = (t == 4) := u64_add_cancel_beq a t 4
  have e3 : (a + t == a + 2 + 1) = (t == 3) := by
    have h1 : a + 2 + 1 = a + 3 := by
      apply UInt64.toNat_inj.mp
      have ha : a.toNat < 2 ^ 64 := a.toNat_lt
      have h2 : (2 : UInt64).toNat = 2 := rfl
      have h1' : (1 : UInt64).toNat = 1 := rfl
      have h3 : (3 : UInt64).toNat = 3 := rfl
      simp only [UInt64.toNat_add, h2, h1', h3]
      omega
    rw [h1]; exact u64_add_cancel_beq a t 3
  have e2 : (a + t == a + 2) = (t == 2) := u64_add_cancel_beq a t 2
  have e1 : (a + t == a + 1) = (t == 1) := u64_add_cancel_beq a t 1
  have e0 : (a + t == a) = (t == 0) := by
    have h := u64_add_cancel_beq a t 0
    rwa [UInt64.add_zero] at h
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [e7, e6, e5, e4, e3, e2, e1, e0]
  by_cases h7 : t = 7
  · subst h7; rfl
  by_cases h6 : t = 6
  · subst h6; rfl
  by_cases h5 : t = 5
  · subst h5; rfl
  by_cases h4 : t = 4
  · subst h4; rfl
  by_cases h3 : t = 3
  · subst h3; rfl
  by_cases h2 : t = 2
  · subst h2; rfl
  by_cases h1 : t = 1
  · subst h1; rfl
  by_cases h0 : t = 0
  · subst h0; rfl
  exfalso
  have ht' : t.toNat < 8 := UInt64.lt_iff_toNat_lt.mp ht
  have h0' : t.toNat ≠ 0 := by
    intro hh; apply h0; exact UInt64.toNat_inj.mp (by simpa using hh)
  have h1' : t.toNat ≠ 1 := by
    intro hh; apply h1; exact UInt64.toNat_inj.mp (by simpa using hh)
  have h2' : t.toNat ≠ 2 := by
    intro hh; apply h2; exact UInt64.toNat_inj.mp (by simpa using hh)
  have h3' : t.toNat ≠ 3 := by
    intro hh; apply h3; exact UInt64.toNat_inj.mp (by simpa using hh)
  have h4' : t.toNat ≠ 4 := by
    intro hh; apply h4; exact UInt64.toNat_inj.mp (by simpa using hh)
  have h5' : t.toNat ≠ 5 := by
    intro hh; apply h5; exact UInt64.toNat_inj.mp (by simpa using hh)
  have h6' : t.toNat ≠ 6 := by
    intro hh; apply h6; exact UInt64.toNat_inj.mp (by simpa using hh)
  have h7' : t.toNat ≠ 7 := by
    intro hh; apply h7; exact UInt64.toNat_inj.mp (by simpa using hh)
  omega

theorem mem_writeU64_zero' (s : SvmState) (a x : UInt64)
    (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat < a.toNat + 8) (h3 : a.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 a 0).mem x = 0 := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hsub : (x - a).toNat = x.toNat - a.toNat := by rw [UInt64.toNat_sub]; omega
  have ht8 : x - a < 8 := by
    rw [UInt64.lt_iff_toNat_lt]; omega
  have hxa : a + (x - a) = x := by
    apply UInt64.toNat_inj.mp
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := a) (b := x - a) (by omega)
    omega
  rw [← hxa]
  exact mem_writeU64_zero s a (x - a) ht8

open LeanSVM in
theorem Geppetto.Verify.close_exact_chain (target : AccountView) (sA s' : SvmState)
    (htail : (SolanaM.bind (LeanSVM.rawStoreU64 (target + ABI.accDataLenOffset) 0) (fun _ =>
      SolanaM.bind (LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target) 0) (fun _ =>
        SolanaM.bind (LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 8) 0) (fun _ =>
          SolanaM.bind (LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 16) 0) (fun _ =>
            LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 24) 0))))) sA = .ok () s') :
    s' = ((((sA.writeU64 (target + ABI.accDataLenOffset) 0).writeU64 (target + ABI.accOwnerOffset) 0).writeU64
      (target + ABI.accOwnerOffset + 8) 0).writeU64 (target + ABI.accOwnerOffset + 16) 0).writeU64
      (target + ABI.accOwnerOffset + 24) 0 := by
  obtain ⟨_, st4, hm4, htail⟩ := (LeanSVM.Verify.bind_ok_iff _ _ () sA s').mp htail
  have hst4' : st4 = sA.writeU64 (target + ABI.accDataLenOffset) 0 :=
    (LeanSVM.Verify.rawStoreU64_ok_iff _ _ () sA st4).mp hm4
  obtain ⟨_, st5, hm5, htail⟩ := (LeanSVM.Verify.bind_ok_iff _ _ () st4 s').mp htail
  have hst5' : st5 = st4.writeU64 (target + ABI.accOwnerOffset) 0 := by
    have h2 : LeanSVM.rawStoreU64 (target + ABI.accOwnerOffset) 0 st4 = .ok () st5 := hm5
    exact (LeanSVM.Verify.rawStoreU64_ok_iff _ _ () st4 st5).mp h2
  obtain ⟨_, st6, hm6, htail⟩ := (LeanSVM.Verify.bind_ok_iff _ _ () st5 s').mp htail
  have hst6' : st6 = st5.writeU64 (target + ABI.accOwnerOffset + 8) 0 := by
    have h2 : LeanSVM.rawStoreU64 (target + ABI.accOwnerOffset + 8) 0 st5 = .ok () st6 := hm6
    exact (LeanSVM.Verify.rawStoreU64_ok_iff _ _ () st5 st6).mp h2
  obtain ⟨_, st7, hm7, htail⟩ := (LeanSVM.Verify.bind_ok_iff _ _ () st6 s').mp htail
  have hst7' : st7 = st6.writeU64 (target + ABI.accOwnerOffset + 16) 0 := by
    have h2 : LeanSVM.rawStoreU64 (target + ABI.accOwnerOffset + 16) 0 st6 = .ok () st7 := hm7
    exact (LeanSVM.Verify.rawStoreU64_ok_iff _ _ () st6 st7).mp h2
  have hs' : s' = st7.writeU64 (target + ABI.accOwnerOffset + 24) 0 := by
    have h2 : LeanSVM.rawStoreU64 (target + ABI.accOwnerOffset + 24) 0 st7 = .ok () s' := htail
    exact (LeanSVM.Verify.rawStoreU64_ok_iff _ _ () st7 s').mp h2
  rw [hs', hst7', hst6', hst5', hst4']



open LeanSVM in
theorem Geppetto.Verify.close_exact_arith (target recipient : AccountView)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset) :
    target.toNat ≤ 2 ^ 64 - 256 ∧
    (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 ∧
    (target + ABI.accLamportsOffset).toNat = target.toNat + 72 ∧
    (target + ABI.accLamportsOffset + 8).toNat = target.toNat + 80 ∧
    (target + ABI.accDataLenOffset).toNat = target.toNat + 80 ∧
    (target + ABI.accDataLenOffset + 8).toNat = target.toNat + 88 ∧
    (target + ABI.accDataOffset).toNat = target.toNat + 88 ∧
    (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 ∧
    (target + ABI.accOwnerOffset).toNat = target.toNat + 40 ∧
    (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48 ∧
    (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56 ∧
    (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64 ∧
    (target + ABI.accOwnerOffset + 8 + 8).toNat = target.toNat + 56 ∧
    (target + ABI.accOwnerOffset + 16 + 8).toNat = target.toNat + 64 ∧
    (target + ABI.accOwnerOffset + 24 + 8).toNat = target.toNat + 72 ∧
    (recipient + ABI.accLamportsOffset + 8).toNat = (recipient + ABI.accLamportsOffset).toNat + 8 ∧
    target + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7 ∧
    target + ABI.accDataOffset ≤ 0xFFFFFFFFFFFFFFF7 ∧
    target + ABI.accDataLenOffset ≤ 0xFFFFFFFFFFFFFFF7 ∧
    target + ABI.accOwnerOffset ≤ 0xFFFFFFFFFFFFFFF7 ∧
    target + ABI.accOwnerOffset + 8 ≤ 0xFFFFFFFFFFFFFFF7 ∧
    target + ABI.accOwnerOffset + 16 ≤ 0xFFFFFFFFFFFFFFF7 ∧
    target + ABI.accOwnerOffset + 24 ≤ 0xFFFFFFFFFFFFFFF7 ∧
    ((target + ABI.accOwnerOffset + 24) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 24) ∧
    ((target + ABI.accOwnerOffset + 16) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 16) ∧
    ((target + ABI.accOwnerOffset + 8) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 8) ∧
    ((target + ABI.accOwnerOffset) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset) ∧
    ((target + ABI.accDataLenOffset) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accDataLenOffset) ∧
    ((recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ recipient + ABI.accLamportsOffset) ∧
    ((target + ABI.accOwnerOffset + 24) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 24) ∧
    ((target + ABI.accOwnerOffset + 16) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 16) ∧
    ((target + ABI.accOwnerOffset + 8) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 8) ∧
    ((target + ABI.accOwnerOffset) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset) ∧
    ((target + ABI.accDataLenOffset) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accDataLenOffset) ∧
    ((target + ABI.accOwnerOffset + 24) + 8 ≤ target + ABI.accDataLenOffset ∨ (target + ABI.accDataLenOffset) + 8 ≤ target + ABI.accOwnerOffset + 24) ∧
    ((target + ABI.accOwnerOffset + 16) + 8 ≤ target + ABI.accDataLenOffset ∨ (target + ABI.accDataLenOffset) + 8 ≤ target + ABI.accOwnerOffset + 16) ∧
    ((target + ABI.accOwnerOffset + 8) + 8 ≤ target + ABI.accDataLenOffset ∨ (target + ABI.accDataLenOffset) + 8 ≤ target + ABI.accOwnerOffset + 8) ∧
    ((target + ABI.accOwnerOffset) + 8 ≤ target + ABI.accDataLenOffset ∨ (target + ABI.accDataLenOffset) + 8 ≤ target + ABI.accOwnerOffset) ∧
    ((target + ABI.accDataOffset) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accDataOffset) ∧
    ((target + ABI.accDataOffset) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accDataOffset) := by
  have hOff40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hOff72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hOff80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hOff88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hl00 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
  have hlF7 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
  have hT : target.toNat ≤ 2 ^ 64 - 256 := by
    have hh := UInt64.le_iff_toNat_le.mp htgt; rwa [hl00] at hh
  have hR72 : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have hh := UInt64.le_iff_toNat_le.mp hrec; rwa [hlF7] at hh
  have hA1 : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := ABI.accLamportsOffset) (by
      rw [hOff72]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hT 72) (by decide))
    rw [hh, hOff72]
  have hA1p8 : (target + ABI.accLamportsOffset + 8).toNat = target.toNat + 80 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target + ABI.accLamportsOffset) (b := 8) (by
      rw [hA1, h8]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hT 72) 8) (by decide))
    rw [hh, hA1, h8]
  have hA4 : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := ABI.accDataLenOffset) (by
      rw [hOff80]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hT 80) (by decide))
    rw [hh, hOff80]
  have hA4p8 : (target + ABI.accDataLenOffset + 8).toNat = target.toNat + 88 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target + ABI.accDataLenOffset) (b := 8) (by
      rw [hA4, h8]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hT 80) 8) (by decide))
    rw [hh, hA4, h8]
  have hA3 : (target + ABI.accDataOffset).toNat = target.toNat + 88 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := ABI.accDataOffset) (by
      rw [hOff88]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hT 88) (by decide))
    rw [hh, hOff88]
  have hA3p8 : (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target + ABI.accDataOffset) (b := 8) (by
      rw [hA3, h8]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hT 88) 8) (by decide))
    rw [hh, hA3, h8]
  have hO0 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target) (b := ABI.accOwnerOffset) (by
      rw [hOff40]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hT 40) (by decide))
    rw [hh, hOff40]
  have hO1 : (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target + ABI.accOwnerOffset) (b := 8) (by
      rw [hO0, h8]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hT 40) 8) (by decide))
    rw [hh, hO0, h8]
  have hO2 : (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target + ABI.accOwnerOffset) (b := 16) (by
      rw [hO0, h16]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hT 40) 16) (by decide))
    rw [hh, hO0, h16]
  have hO3 : (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target + ABI.accOwnerOffset) (b := 24) (by
      rw [hO0, h24]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hT 40) 24) (by decide))
    rw [hh, hO0, h24]
  have hO1p8 : (target + ABI.accOwnerOffset + 8 + 8).toNat = target.toNat + 56 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target + ABI.accOwnerOffset + 8) (b := 8) (by
      rw [hO1, h8]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hT 48) 8) (by decide))
    rw [hh, hO1, h8]
  have hO2p8 : (target + ABI.accOwnerOffset + 16 + 8).toNat = target.toNat + 64 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target + ABI.accOwnerOffset + 16) (b := 8) (by
      rw [hO2, h8]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hT 56) 8) (by decide))
    rw [hh, hO2, h8]
  have hO3p8 : (target + ABI.accOwnerOffset + 24 + 8).toNat = target.toNat + 72 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target + ABI.accOwnerOffset + 24) (b := 8) (by
      rw [hO3, h8]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hT 64) 8) (by decide))
    rw [hh, hO3, h8]
  have hA2p8 : (recipient + ABI.accLamportsOffset + 8).toNat = (recipient + ABI.accLamportsOffset).toNat + 8 := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := recipient + ABI.accLamportsOffset) (b := 8) (by
      rw [h8]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hR72 8) (by decide))
    rw [hh, h8]
  have hdisjN : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
    cases hdisj with
    | inl hd =>
      have hh := UInt64.le_iff_toNat_le.mp hd; rw [hA2p8, hO0] at hh; exact Or.inl hh
    | inr hd =>
      have hh := UInt64.le_iff_toNat_le.mp hd; rw [hA3p8] at hh; exact Or.inr hh
  have hbA1 : target + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7 :=
    UInt64.le_iff_toNat_le.mpr (by rw [hlF7, hA1]; exact Nat.le_trans (Nat.add_le_add_right hT _) (by decide))
  have hbA3 : target + ABI.accDataOffset ≤ 0xFFFFFFFFFFFFFFF7 :=
    UInt64.le_iff_toNat_le.mpr (by rw [hlF7, hA3]; exact Nat.le_trans (Nat.add_le_add_right hT _) (by decide))
  have hbA4 : target + ABI.accDataLenOffset ≤ 0xFFFFFFFFFFFFFFF7 :=
    UInt64.le_iff_toNat_le.mpr (by rw [hlF7, hA4]; exact Nat.le_trans (Nat.add_le_add_right hT _) (by decide))
  have hbO0 : target + ABI.accOwnerOffset ≤ 0xFFFFFFFFFFFFFFF7 :=
    UInt64.le_iff_toNat_le.mpr (by rw [hlF7, hO0]; exact Nat.le_trans (Nat.add_le_add_right hT _) (by decide))
  have hbO1 : target + ABI.accOwnerOffset + 8 ≤ 0xFFFFFFFFFFFFFFF7 :=
    UInt64.le_iff_toNat_le.mpr (by rw [hlF7, hO1]; exact Nat.le_trans (Nat.add_le_add_right hT _) (by decide))
  have hbO2 : target + ABI.accOwnerOffset + 16 ≤ 0xFFFFFFFFFFFFFFF7 :=
    UInt64.le_iff_toNat_le.mpr (by rw [hlF7, hO2]; exact Nat.le_trans (Nat.add_le_add_right hT _) (by decide))
  have hbO3 : target + ABI.accOwnerOffset + 24 ≤ 0xFFFFFFFFFFFFFFF7 :=
    UInt64.le_iff_toNat_le.mpr (by rw [hlF7, hO3]; exact Nat.le_trans (Nat.add_le_add_right hT _) (by decide))
  have vO3A1 : (target + ABI.accOwnerOffset + 24) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 24 :=
    Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO3p8, hA1]; exact Nat.add_le_add_left (by decide) _))
  have vO2A1 : (target + ABI.accOwnerOffset + 16) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 16 :=
    Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO2p8, hA1]; exact Nat.add_le_add_left (by decide) _))
  have vO1A1 : (target + ABI.accOwnerOffset + 8) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 8 :=
    Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO1p8, hA1]; exact Nat.add_le_add_left (by decide) _))
  have vO0A1 : (target + ABI.accOwnerOffset) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset :=
    Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO1, hA1]; exact Nat.add_le_add_left (by decide) _))
  have vA4A1 : (target + ABI.accDataLenOffset) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accDataLenOffset :=
    Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hA1p8, hA4]; exact Nat.add_le_add_left (by decide) _))
  have vO3A4 : (target + ABI.accOwnerOffset + 24) + 8 ≤ target + ABI.accDataLenOffset ∨ (target + ABI.accDataLenOffset) + 8 ≤ target + ABI.accOwnerOffset + 24 :=
    Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO3p8, hA4]; exact Nat.add_le_add_left (by decide) _))
  have vO2A4 : (target + ABI.accOwnerOffset + 16) + 8 ≤ target + ABI.accDataLenOffset ∨ (target + ABI.accDataLenOffset) + 8 ≤ target + ABI.accOwnerOffset + 16 :=
    Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO2p8, hA4]; exact Nat.add_le_add_left (by decide) _))
  have vO1A4 : (target + ABI.accOwnerOffset + 8) + 8 ≤ target + ABI.accDataLenOffset ∨ (target + ABI.accDataLenOffset) + 8 ≤ target + ABI.accOwnerOffset + 8 :=
    Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO1p8, hA4]; exact Nat.add_le_add_left (by decide) _))
  have vO0A4 : (target + ABI.accOwnerOffset) + 8 ≤ target + ABI.accDataLenOffset ∨ (target + ABI.accDataLenOffset) + 8 ≤ target + ABI.accOwnerOffset :=
    Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO1, hA4]; exact Nat.add_le_add_left (by decide) _))
  have vA3A1 : (target + ABI.accDataOffset) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ target + ABI.accDataOffset :=
    Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hA1p8, hA3]; exact Nat.add_le_add_left (by decide) _))
  have vA2A1 : (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accLamportsOffset ∨ (target + ABI.accLamportsOffset) + 8 ≤ recipient + ABI.accLamportsOffset := by
    cases hdisjN with
    | inl hd => exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hA2p8, hA1]; exact Nat.le_trans hd (Nat.add_le_add_left (by decide) _)))
    | inr hd => exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hA1p8]; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) hd))
  have vO3A2 : (target + ABI.accOwnerOffset + 24) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 24 := by
    cases hdisjN with
    | inl hd => exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hA2p8, hO3]; exact Nat.le_trans hd (Nat.add_le_add_left (by decide) _)))
    | inr hd => exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO3p8]; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) hd))
  have vO2A2 : (target + ABI.accOwnerOffset + 16) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 16 := by
    cases hdisjN with
    | inl hd => exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hA2p8, hO2]; exact Nat.le_trans hd (Nat.add_le_add_left (by decide) _)))
    | inr hd => exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO2p8]; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) hd))
  have vO1A2 : (target + ABI.accOwnerOffset + 8) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset + 8 := by
    cases hdisjN with
    | inl hd => exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hA2p8, hO1]; exact Nat.le_trans hd (Nat.add_le_add_left (by decide) _)))
    | inr hd => exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO1p8]; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) hd))
  have vO0A2 : (target + ABI.accOwnerOffset) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accOwnerOffset := by
    cases hdisjN with
    | inl hd => exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hA2p8, hO0]; exact Nat.le_trans hd (Nat.add_le_add_left (by decide) _)))
    | inr hd => exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hO1]; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) hd))
  have vA4A2 : (target + ABI.accDataLenOffset) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accDataLenOffset := by
    cases hdisjN with
    | inl hd => exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hA2p8, hA4]; exact Nat.le_trans hd (Nat.add_le_add_left (by decide) _)))
    | inr hd => exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hA4p8]; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) hd))
  have vA3A2 : (target + ABI.accDataOffset) + 8 ≤ recipient + ABI.accLamportsOffset ∨ (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accDataOffset := by
    cases hdisjN with
    | inl hd => exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hA2p8, hA3]; exact Nat.le_trans hd (Nat.add_le_add_left (by decide) _)))
    | inr hd => exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [hA3p8]; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) hd))
  exact ⟨hT, hR72, hA1, hA1p8, hA4, hA4p8, hA3, hA3p8, hO0, hO1, hO2, hO3, hO1p8, hO2p8, hO3p8, hA2p8, hbA1, hbA3, hbA4, hbO0, hbO1, hbO2, hbO3, vO3A1, vO2A1, vO1A1, vO0A1, vA4A1, vA2A1, vO3A2, vO2A2, vO1A2, vO0A2, vA4A2, vO3A4, vO2A4, vO1A4, vO0A4, vA3A1, vA3A2⟩

open LeanSVM in
theorem Geppetto.Verify.close_exact_bytes (target : AccountView) (s' st4 st5 st6 st7 : SvmState)
    (hTle : target.toNat ≤ 2 ^ 64 - 256)
    (hO0 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40)
    (hO1 : (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48)
    (hO2 : (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56)
    (hO3 : (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64)
    (hs' : s' = st7.writeU64 (target + ABI.accOwnerOffset + 24) 0)
    (hst7' : st7 = st6.writeU64 (target + ABI.accOwnerOffset + 16) 0)
    (hst6' : st6 = st5.writeU64 (target + ABI.accOwnerOffset + 8) 0)
    (hst5' : st5 = st4.writeU64 (target + ABI.accOwnerOffset) 0) :
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  intro k hk
  have hkN : k.toNat < 32 := by
    have hh := UInt64.lt_iff_toNat_lt.mp hk; omega
  have hx : (target + ABI.accOwnerOffset + k).toNat = target.toNat + 40 + k.toNat := by
    have hh := LeanSVM.Verify.u64_add_toNat_noWrap (a := target + ABI.accOwnerOffset) (b := k) (by omega); omega
  by_cases hb1 : k.toNat < 8
  · have mp3 : (st7.writeU64 (target + ABI.accOwnerOffset + 24) 0).mem (target + ABI.accOwnerOffset + k) = st7.mem (target + ABI.accOwnerOffset + k) :=
      LeanSVM.Verify.mem_writeU64_outside_span st7 (target + ABI.accOwnerOffset + 24) (target + ABI.accOwnerOffset + k) 0 (by omega) (by intro hxx; unfold LeanSVM.Verify.inSpan at hxx; omega)
    have mp2 : (st6.writeU64 (target + ABI.accOwnerOffset + 16) 0).mem (target + ABI.accOwnerOffset + k) = st6.mem (target + ABI.accOwnerOffset + k) :=
      LeanSVM.Verify.mem_writeU64_outside_span st6 (target + ABI.accOwnerOffset + 16) (target + ABI.accOwnerOffset + k) 0 (by omega) (by intro hxx; unfold LeanSVM.Verify.inSpan at hxx; omega)
    have mp1 : (st5.writeU64 (target + ABI.accOwnerOffset + 8) 0).mem (target + ABI.accOwnerOffset + k) = st5.mem (target + ABI.accOwnerOffset + k) :=
      LeanSVM.Verify.mem_writeU64_outside_span st5 (target + ABI.accOwnerOffset + 8) (target + ABI.accOwnerOffset + k) 0 (by omega) (by intro hxx; unfold LeanSVM.Verify.inSpan at hxx; omega)
    rw [hs', mp3, hst7', mp2, hst6', mp1, hst5']
    exact mem_writeU64_zero' st4 _ _ (by omega) (by omega) (by omega)
  by_cases hb2 : k.toNat < 16
  · have mp3 : (st7.writeU64 (target + ABI.accOwnerOffset + 24) 0).mem (target + ABI.accOwnerOffset + k) = st7.mem (target + ABI.accOwnerOffset + k) :=
      LeanSVM.Verify.mem_writeU64_outside_span st7 (target + ABI.accOwnerOffset + 24) (target + ABI.accOwnerOffset + k) 0 (by omega) (by intro hxx; unfold LeanSVM.Verify.inSpan at hxx; omega)
    have mp2 : (st6.writeU64 (target + ABI.accOwnerOffset + 16) 0).mem (target + ABI.accOwnerOffset + k) = st6.mem (target + ABI.accOwnerOffset + k) :=
      LeanSVM.Verify.mem_writeU64_outside_span st6 (target + ABI.accOwnerOffset + 16) (target + ABI.accOwnerOffset + k) 0 (by omega) (by intro hxx; unfold LeanSVM.Verify.inSpan at hxx; omega)
    rw [hs', mp3, hst7', mp2, hst6']
    exact mem_writeU64_zero' st5 _ _ (by omega) (by omega) (by omega)
  by_cases hb3 : k.toNat < 24
  · have mp3 : (st7.writeU64 (target + ABI.accOwnerOffset + 24) 0).mem (target + ABI.accOwnerOffset + k) = st7.mem (target + ABI.accOwnerOffset + k) :=
      LeanSVM.Verify.mem_writeU64_outside_span st7 (target + ABI.accOwnerOffset + 24) (target + ABI.accOwnerOffset + k) 0 (by omega) (by intro hxx; unfold LeanSVM.Verify.inSpan at hxx; omega)
    rw [hs', mp3, hst7']
    exact mem_writeU64_zero' st6 _ _ (by omega) (by omega) (by omega)
  · rw [hs']
    exact mem_writeU64_zero' st7 _ _ (by omega) (by omega) (by omega)

open LeanSVM in
theorem Geppetto.Verify.close_exact_tail (target recipient : AccountView) (s s' st1 st2 st3 : SvmState)
    (lam recLam newRec : UInt64)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (hst1' : st1 = s.writeU64 (target + ABI.accLamportsOffset) 0)
    (hst2' : st2 = st1.writeU64 (recipient + ABI.accLamportsOffset) newRec)
    (hst3 : st3 = st2 ∨ st3 = st2.writeU64 (target + ABI.accDataOffset) 0)
    (hlamv : lam = s.readU64 (target + ABI.accLamportsOffset))
    (hrecLv : recLam = s.readU64 (recipient + ABI.accLamportsOffset))
    (hnew : newRec = recLam + lam)
    (htail : (SolanaM.bind (LeanSVM.rawStoreU64 (target + ABI.accDataLenOffset) 0) (fun _ =>
      SolanaM.bind (LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target) 0) (fun _ =>
        SolanaM.bind (LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 8) 0) (fun _ =>
          SolanaM.bind (LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 16) 0) (fun _ =>
            LeanSVM.rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 24) 0))))) st3 = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  obtain ⟨hTle, hR72le, hA1, hA1p8, hA4, hA4p8, hA3, hA3p8, hO0, hO1, hO2, hO3, hO1p8, hO2p8, hO3p8, hA2p8, hbA1, hbA3, hbA4, hbO0, hbO1, hbO2, hbO3, vO3A1, vO2A1, vO1A1, vO0A1, vA4A1, vA2A1, vO3A2, vO2A2, vO1A2, vO0A2, vA4A2, vO3A4, vO2A4, vO1A4, vO0A4, vA3A1, vA3A2⟩ :=
    Geppetto.Verify.close_exact_arith target recipient htgt hrec hdisj
  have hs' := Geppetto.Verify.close_exact_chain target st3 s' htail
  obtain ⟨st4, hst4'⟩ : ∃ st4, st4 = st3.writeU64 (target + ABI.accDataLenOffset) 0 := ⟨_, rfl⟩
  obtain ⟨st5, hst5'⟩ : ∃ st5, st5 = st4.writeU64 (target + ABI.accOwnerOffset) 0 := ⟨_, rfl⟩
  obtain ⟨st6, hst6'⟩ : ∃ st6, st6 = st5.writeU64 (target + ABI.accOwnerOffset + 8) 0 := ⟨_, rfl⟩
  obtain ⟨st7, hst7'⟩ : ∃ st7, st7 = st6.writeU64 (target + ABI.accOwnerOffset + 16) 0 := ⟨_, rfl⟩
  rw [← hst4', ← hst5', ← hst6', ← hst7'] at hs'
  have hfr : ∀ X : UInt64, X = target + ABI.accLamportsOffset ∨ X = recipient + ABI.accLamportsOffset →
      st3.readU64 X = st2.readU64 X := by
    intro X hX
    cases hst3 with
    | inl he => rw [he]
    | inr he =>
      rw [he]
      exact SvmState.readU64_writeU64_disjoint st2 (target + ABI.accDataOffset) X 0
        (by cases hX with
          | inl hx => subst hx; exact vA3A1
          | inr hx => subst hx; exact vA3A2)
        hbA3
        (by cases hX with
          | inl hx => subst hx; exact hbA1
          | inr hx => subst hx; exact hrec)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have p1 : (st7.writeU64 (target + ABI.accOwnerOffset + 24) 0).readU64 (target + ABI.accLamportsOffset) = st7.readU64 (target + ABI.accLamportsOffset) :=
      SvmState.readU64_writeU64_disjoint st7 (target + ABI.accOwnerOffset + 24) (target + ABI.accLamportsOffset) 0 vO3A1 hbO3 hbA1
    have p2 : (st6.writeU64 (target + ABI.accOwnerOffset + 16) 0).readU64 (target + ABI.accLamportsOffset) = st6.readU64 (target + ABI.accLamportsOffset) :=
      SvmState.readU64_writeU64_disjoint st6 (target + ABI.accOwnerOffset + 16) (target + ABI.accLamportsOffset) 0 vO2A1 hbO2 hbA1
    have p3 : (st5.writeU64 (target + ABI.accOwnerOffset + 8) 0).readU64 (target + ABI.accLamportsOffset) = st5.readU64 (target + ABI.accLamportsOffset) :=
      SvmState.readU64_writeU64_disjoint st5 (target + ABI.accOwnerOffset + 8) (target + ABI.accLamportsOffset) 0 vO1A1 hbO1 hbA1
    have p4 : (st4.writeU64 (target + ABI.accOwnerOffset) 0).readU64 (target + ABI.accLamportsOffset) = st4.readU64 (target + ABI.accLamportsOffset) :=
      SvmState.readU64_writeU64_disjoint st4 (target + ABI.accOwnerOffset) (target + ABI.accLamportsOffset) 0 vO0A1 hbO0 hbA1
    have p5 : (st3.writeU64 (target + ABI.accDataLenOffset) 0).readU64 (target + ABI.accLamportsOffset) = st3.readU64 (target + ABI.accLamportsOffset) :=
      SvmState.readU64_writeU64_disjoint st3 (target + ABI.accDataLenOffset) (target + ABI.accLamportsOffset) 0 vA4A1 hbA4 hbA1
    have p6 : (st1.writeU64 (recipient + ABI.accLamportsOffset) newRec).readU64 (target + ABI.accLamportsOffset) = st1.readU64 (target + ABI.accLamportsOffset) :=
      SvmState.readU64_writeU64_disjoint st1 (recipient + ABI.accLamportsOffset) (target + ABI.accLamportsOffset) newRec vA2A1 hrec hbA1
    have e1 : s'.readU64 (target + ABI.accLamportsOffset) = st1.readU64 (target + ABI.accLamportsOffset) := by
      rw [hs', p1, hst7', p2, hst6', p3, hst5', p4, hst4', p5, hfr _ (Or.inl rfl), hst2', p6]
    rw [e1, hst1']
    exact SvmState.readU64_writeU64_same s _ 0
  · have q1 : (st7.writeU64 (target + ABI.accOwnerOffset + 24) 0).readU64 (recipient + ABI.accLamportsOffset) = st7.readU64 (recipient + ABI.accLamportsOffset) :=
      SvmState.readU64_writeU64_disjoint st7 (target + ABI.accOwnerOffset + 24) (recipient + ABI.accLamportsOffset) 0 vO3A2 hbO3 hrec
    have q2 : (st6.writeU64 (target + ABI.accOwnerOffset + 16) 0).readU64 (recipient + ABI.accLamportsOffset) = st6.readU64 (recipient + ABI.accLamportsOffset) :=
      SvmState.readU64_writeU64_disjoint st6 (target + ABI.accOwnerOffset + 16) (recipient + ABI.accLamportsOffset) 0 vO2A2 hbO2 hrec
    have q3 : (st5.writeU64 (target + ABI.accOwnerOffset + 8) 0).readU64 (recipient + ABI.accLamportsOffset) = st5.readU64 (recipient + ABI.accLamportsOffset) :=
      SvmState.readU64_writeU64_disjoint st5 (target + ABI.accOwnerOffset + 8) (recipient + ABI.accLamportsOffset) 0 vO1A2 hbO1 hrec
    have q4 : (st4.writeU64 (target + ABI.accOwnerOffset) 0).readU64 (recipient + ABI.accLamportsOffset) = st4.readU64 (recipient + ABI.accLamportsOffset) :=
      SvmState.readU64_writeU64_disjoint st4 (target + ABI.accOwnerOffset) (recipient + ABI.accLamportsOffset) 0 vO0A2 hbO0 hrec
    have q5 : (st3.writeU64 (target + ABI.accDataLenOffset) 0).readU64 (recipient + ABI.accLamportsOffset) = st3.readU64 (recipient + ABI.accLamportsOffset) :=
      SvmState.readU64_writeU64_disjoint st3 (target + ABI.accDataLenOffset) (recipient + ABI.accLamportsOffset) 0 vA4A2 hbA4 hrec
    have e2 : s'.readU64 (recipient + ABI.accLamportsOffset) = newRec := by
      rw [hs', q1, hst7', q2, hst6', q3, hst5', q4, hst4', q5, hfr _ (Or.inr rfl), hst2']
      exact SvmState.readU64_writeU64_same st1 _ newRec
    rw [e2, hnew, hrecLv, hlamv]
  · have r1 : (st7.writeU64 (target + ABI.accOwnerOffset + 24) 0).readU64 (target + ABI.accDataLenOffset) = st7.readU64 (target + ABI.accDataLenOffset) :=
      SvmState.readU64_writeU64_disjoint st7 (target + ABI.accOwnerOffset + 24) (target + ABI.accDataLenOffset) 0 vO3A4 hbO3 hbA4
    have r2 : (st6.writeU64 (target + ABI.accOwnerOffset + 16) 0).readU64 (target + ABI.accDataLenOffset) = st6.readU64 (target + ABI.accDataLenOffset) :=
      SvmState.readU64_writeU64_disjoint st6 (target + ABI.accOwnerOffset + 16) (target + ABI.accDataLenOffset) 0 vO2A4 hbO2 hbA4
    have r3 : (st5.writeU64 (target + ABI.accOwnerOffset + 8) 0).readU64 (target + ABI.accDataLenOffset) = st5.readU64 (target + ABI.accDataLenOffset) :=
      SvmState.readU64_writeU64_disjoint st5 (target + ABI.accOwnerOffset + 8) (target + ABI.accDataLenOffset) 0 vO1A4 hbO1 hbA4
    have r4 : (st4.writeU64 (target + ABI.accOwnerOffset) 0).readU64 (target + ABI.accDataLenOffset) = st4.readU64 (target + ABI.accDataLenOffset) :=
      SvmState.readU64_writeU64_disjoint st4 (target + ABI.accOwnerOffset) (target + ABI.accDataLenOffset) 0 vO0A4 hbO0 hbA4
    have e3 : s'.readU64 (target + ABI.accDataLenOffset) = 0 := by
      rw [hs', r1, hst7', r2, hst6', r3, hst5', r4, hst4']
      exact SvmState.readU64_writeU64_same st3 _ 0
    exact e3
  · exact Geppetto.Verify.close_exact_bytes target s' st4 st5 st6 st7 hTle hO0 hO1 hO2 hO3 hs' hst7' hst6' hst5'

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- ===== peeling =====
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    have hsw1 : sw1 = s := ((LeanSVM.Verify.requireWritable_ok_iff target _ s sw1).mp hw1).2
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      have hsw2 : sw2 = s := ((LeanSVM.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2).2
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hss : ss = s := ((LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame).2
        rw [hss] at h
        cases isSame with
        | true =>
          unfold SolanaM.require at h; simp [SolanaM.fail] at h
        | false =>
          cases hreq : SolanaM.require (!false) Geppetto.ProgramError.invalidAccountData s with
          | err _ _ => rw [hreq] at h; cases h
          | ok _ sr =>
            rw [hreq] at h; dsimp only at h
            have hsr : sr = s := ((LeanSVM.Verify.require_ok_iff (!false) _ () s sr).mp hreq).2
            rw [hsr] at h
            cases hlam : LeanSVM.AccountView.lamports target s with
            | err _ _ => rw [hlam] at h; cases h
            | ok lam sl =>
              rw [hlam] at h; dsimp only at h
              have hlam' : lam = s.readU64 (target + ABI.accLamportsOffset) ∧ sl = s := by
                have h2 : LeanSVM.rawLoadU64 (target + ABI.accLamportsOffset) s = .ok lam sl := hlam
                exact (LeanSVM.Verify.rawLoadU64_ok_iff _ lam s sl).mp h2
              rw [hlam'.2] at h
              cases hrecL : LeanSVM.AccountView.lamports recipient s with
              | err _ _ => rw [hrecL] at h; cases h
              | ok recLam sl2 =>
                rw [hrecL] at h; dsimp only at h
                have hrecL' : recLam = s.readU64 (recipient + ABI.accLamportsOffset) ∧ sl2 = s := by
                  have h2 : LeanSVM.rawLoadU64 (recipient + ABI.accLamportsOffset) s = .ok recLam sl2 := hrecL
                  exact (LeanSVM.Verify.rawLoadU64_ok_iff _ recLam s sl2).mp h2
                rw [hrecL'.2] at h
                cases hadd : checkedAdd64 recLam lam s with
                | err _ _ => rw [hadd] at h; cases h
                | ok newRec sadd =>
                  rw [hadd] at h; dsimp only at h
                  have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
                  rw [hspec.2.2.2] at h
                  cases hst1 : LeanSVM.AccountView.setLamports target 0 s with
                  | err _ _ => rw [hst1] at h; cases h
                  | ok _ st1 =>
                    rw [hst1] at h; dsimp only at h
                    have hst1' : st1 = s.writeU64 (target + ABI.accLamportsOffset) 0 := by
                      have h2 : LeanSVM.rawStoreU64 (target + ABI.accLamportsOffset) 0 s = .ok () st1 := hst1
                      exact (LeanSVM.Verify.rawStoreU64_ok_iff _ _ () s st1).mp h2
                    cases hst2 : LeanSVM.AccountView.setLamports recipient newRec st1 with
                    | err _ _ => rw [hst2] at h; cases h
                    | ok _ st2 =>
                      rw [hst2] at h; dsimp only at h
                      have hst2' : st2 = st1.writeU64 (recipient + ABI.accLamportsOffset) newRec := by
                        have h2 : LeanSVM.rawStoreU64 (recipient + ABI.accLamportsOffset) newRec st1 = .ok () st2 := hst2
                        exact (LeanSVM.Verify.rawStoreU64_ok_iff _ _ () st1 st2).mp h2
                      cases hdlen : LeanSVM.AccountView.dataLen target st2 with
                      | err _ _ => rw [hdlen] at h; cases h
                      | ok dlen sdl =>
                        rw [hdlen] at h; dsimp only at h
                        have hdl' : dlen = st2.readU64 (target + ABI.accDataLenOffset) ∧ sdl = st2 := by
                          have h2 : LeanSVM.rawLoadU64 (target + ABI.accDataLenOffset) st2 = .ok dlen sdl := hdlen
                          exact (LeanSVM.Verify.rawLoadU64_ok_iff _ dlen st2 sdl).mp h2
                        rw [hdl'.2] at h
                        by_cases hd : dlen ≥ 8
                        · rw [if_pos hd] at h
                          obtain ⟨_, st3, hst3eq, hrest⟩ := (LeanSVM.Verify.bind_ok_iff _ _ () st2 s').mp h
                          have hst3' : st3 = st2.writeU64 (target + ABI.accDataOffset) 0 := by
                            have h2 : LeanSVM.rawStoreU64 (target + ABI.accDataOffset) 0 st2 = .ok () st3 := hst3eq
                            exact (LeanSVM.Verify.rawStoreU64_ok_iff _ _ () st2 st3).mp h2
                          exact Geppetto.Verify.close_exact_tail target recipient s s' st1 st2 st3 lam recLam newRec htgt hrec hdisj hst1' hst2' (Or.inr hst3') hlam'.1 hrecL'.1 hspec.2.1 hrest
                        · rw [if_neg hd] at h
                          exact Geppetto.Verify.close_exact_tail target recipient s s' st1 st2 st2 lam recLam newRec htgt hrec hdisj hst1' hst2' (Or.inl rfl) hlam'.1 hrecL'.1 hspec.2.1 h


