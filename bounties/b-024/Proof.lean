import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hw : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold RegionTable.containsRange RegionTable.containsWritable at *
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, hrr⟩ := writable
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hrr ⊢
    exact ⟨hrr.1.1, hrr.2⟩
  cases w with
  | byte =>
    simp only [step, writable, hw, sameAddr, if_true]
    rw [RegFile.get_set_self _ _ _ notFp]
    simp only [readByWidth, writeByWidth]
    exact readU8_writeU8_same _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  | half =>
    simp only [step, writable, hw, sameAddr, if_true]
    rw [RegFile.get_set_self _ _ _ notFp]
    simp only [readByWidth, writeByWidth]
    have hV : s.regs.get src % 2 ^ (Width.half.bytes * 8) < 2 ^ 16 :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    unfold readU16
    rw [writeU16_read_at_0, writeU16_read_at_1]
    omega
  | word =>
    simp only [step, writable, hw, sameAddr, if_true]
    rw [RegFile.get_set_self _ _ _ notFp]
    simp only [readByWidth, writeByWidth]
    exact readU32_writeU32_same _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  | dword =>
    simp only [step, writable, hw, sameAddr, if_true]
    rw [RegFile.get_set_self _ _ _ notFp]
    simp only [readByWidth, writeByWidth]
    exact readU64_writeU64_same _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
