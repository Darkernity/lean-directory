import LeanBunker.Action

open LeanSVM

theorem happ_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (s : SvmState) :
    (m >>= f) s = match m s with
      | .ok a s1 => f a s1
      | .err c s1 => .err c s1 := rfl

theorem happ_map {α β : Type} (f : α → β) (m : SolanaM α) (s : SvmState) :
    (f <$> m) s = match m s with
      | .ok a s1 => .ok (f a) s1
      | .err c s1 => .err c s1 := rfl

theorem happ_pure {α : Type} (a : α) (s : SvmState) :
    (Pure.pure a : SolanaM α) s = .ok a s := rfl

theorem happ_spure {α : Type} (a : α) (s : SvmState) :
    SolanaM.pure a s = .ok a s := rfl

theorem happ_fail {α : Type} (c : UInt64) (s : SvmState) :
    (SolanaM.fail c : SolanaM α) s = .err c s := rfl

theorem happ_load8 (ptr : Ptr) (s : SvmState) :
    LeanSVM.rawLoadU8 ptr s = .ok (s.readU8 ptr) s := rfl

theorem happ_load64 (ptr : Ptr) (s : SvmState) :
    LeanSVM.rawLoadU64 ptr s = .ok (s.readU64 ptr) s := rfl

theorem happ_ite {α : Type} (c : Prop) [Decidable c] (f g : SolanaM α) (s : SvmState) :
    (if c then f else g) s = if c then f s else g s := by split <;> rfl

set_option maxHeartbeats 3200000 in
open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  by_cases h1 : 1 ≤ len
  · by_cases ht0 : s.readU8 p = 0
    · by_cases hl : len = 73
      · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
            SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
            LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
            LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
            LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
            LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
            LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
            LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
          first
            | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
            | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
      · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
            SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
            LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
            LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
            LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
            LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
            LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
            LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
          first
            | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
            | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
    · by_cases ht1 : s.readU8 p = 1
      · by_cases hl : len = 65
        · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
              SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
              LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
              LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
              LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
              LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
              LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
              LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
            first
              | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
              | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                  (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
              | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                  (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
              | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
        · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
              SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
              LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
              LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
              LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
              LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
              LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
              LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
            first
              | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
              | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                  (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
              | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                  (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
              | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
      · by_cases ht2 : s.readU8 p = 2
        · by_cases h33 : (33 : UInt64) < len
          · by_cases hf1z : s.readU8 (p + 33) = 0
            · by_cases h34 : (34 : UInt64) < len
              · by_cases hf2z : s.readU8 (p + 34) = 0
                · by_cases h35 : (35 : UInt64) < len
                  · by_cases hf3z : s.readU8 (p + 35) = 0
                    · by_cases hlf : (36 : UInt64) = len
                      · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                            SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                            LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                            LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                            LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                            LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                            LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                            LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                          first
                            | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                      · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                            SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                            LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                            LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                            LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                            LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                            LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                            LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                          first
                            | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                    · by_cases hf3o : s.readU8 (p + 35) = 1
                      · by_cases h68 : (68 : UInt64) ≤ len
                        · by_cases hlf : (68 : UInt64) = len
                          · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                              first
                                | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                          · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                              first
                                | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                        · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                              SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                              LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                              LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                              LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                              LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                              LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                              LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                            first
                              | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                              | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                  (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                              | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                  (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                              | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                      · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                            SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                            LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                            LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                            LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                            LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                            LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                            LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                          first
                            | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                  · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                        SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                        LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                        LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                        LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                        LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                        LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                        LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                      first
                        | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                        | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                · by_cases hf2o : s.readU8 (p + 34) = 1
                  · by_cases h43le : (43 : UInt64) ≤ len
                    · by_cases h43 : (43 : UInt64) < len
                      · by_cases hf3z : s.readU8 (p + 43) = 0
                        · by_cases hlf : (44 : UInt64) = len
                          · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                              first
                                | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                          · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                              first
                                | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                        · by_cases hf3o : s.readU8 (p + 43) = 1
                          · by_cases h76 : (76 : UInt64) ≤ len
                            · by_cases hlf : (76 : UInt64) = len
                              · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                    SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                    LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                    LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                    LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                    LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                  first
                                    | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                              · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                    SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                    LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                    LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                    LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                    LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                  first
                                    | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                            · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                  SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                  LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                  LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                  LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                  LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                  LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                  LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                first
                                  | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                  | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                      (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                  | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                      (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                  | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                          · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                              first
                                | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                      · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                            SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                            LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                            LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                            LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                            LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                            LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                            LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                          first
                            | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                    · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                          SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                          LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                          LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                          LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                          LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                          LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                          LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                        first
                          | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                              LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                              LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                          | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                              (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                              LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                              LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                          | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                              (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                              LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                              LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                          | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                              LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                              LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                  · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                        SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                        LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                        LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                        LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                        LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                        LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                        LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                      first
                        | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                        | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
              · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                    SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                    LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                    LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                    LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                    LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                  first
                    | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
            · by_cases hf1o : s.readU8 (p + 33) = 1
              · by_cases h42le : (42 : UInt64) ≤ len
                · by_cases h42 : (42 : UInt64) < len
                  · by_cases hf2z : s.readU8 (p + 42) = 0
                    · by_cases h43 : (43 : UInt64) < len
                      · by_cases hf3z : s.readU8 (p + 43) = 0
                        · by_cases hlf : (44 : UInt64) = len
                          · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                              first
                                | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                          · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                              first
                                | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                        · by_cases hf3o : s.readU8 (p + 43) = 1
                          · by_cases h76 : (76 : UInt64) ≤ len
                            · by_cases hlf : (76 : UInt64) = len
                              · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                    SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                    LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                    LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                    LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                    LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                  first
                                    | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                              · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                    SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                    LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                    LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                    LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                    LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                  first
                                    | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                            · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                  SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                  LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                  LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                  LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                  LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                  LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                  LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                first
                                  | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                  | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                      (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                  | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                      (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                  | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                          · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                              first
                                | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                      · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                            SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                            LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                            LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                            LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                            LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                            LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                            LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                          first
                            | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                    · by_cases hf2o : s.readU8 (p + 42) = 1
                      · by_cases h51le : (51 : UInt64) ≤ len
                        · by_cases h51 : (51 : UInt64) < len
                          · by_cases hf3z : s.readU8 (p + 51) = 0
                            · by_cases hlf : (52 : UInt64) = len
                              · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                    SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                    LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                    LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                    LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                    LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                  first
                                    | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                              · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                    SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                    LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                    LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                    LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                    LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                  first
                                    | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                            · by_cases hf3o : s.readU8 (p + 51) = 1
                              · by_cases h84 : (84 : UInt64) ≤ len
                                · by_cases hlf : (84 : UInt64) = len
                                  · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                        SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                        LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                        LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                        LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                        LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                        LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                        LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                      first
                                        | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                        | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                                  · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                        SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                        LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                        LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                        LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                        LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                        LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                        LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                      first
                                        | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                        | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                                · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                      SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                      LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                      LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                      LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                      LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                      LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                      LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                    first
                                      | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                          LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                          LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                      | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                          (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                          LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                          LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                      | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                          (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                          LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                          LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                      | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                          LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                          LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                              · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                    SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                    LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                    LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                    LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                    LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                                  first
                                    | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                    | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                          · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                                SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                                LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                                LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                                LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                                LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                                LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                                LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                              first
                                | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                                | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                        · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                              SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                              LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                              LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                              LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                              LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                              LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                              LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                            first
                              | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                              | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                  (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                              | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                  (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                              | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                  LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                  LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                      · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                            SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                            LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                            LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                            LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                            LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                            LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                            LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                          first
                            | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                                (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                            | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                                LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                                LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                  · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                        SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                        LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                        LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                        LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                        LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                        LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                        LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                      first
                        | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                        | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
                · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                      SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                      LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                      LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                      LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                      LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                      LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                      LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                    first
                      | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                          LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                          LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                      | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                          (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                          LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                          LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                      | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                          (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                          LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                          LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                      | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                          LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                          LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
              · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                    SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                    LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                    LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                    LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                    LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                  first
                    | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
          · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
              first
                | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                    (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                    LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                    LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
        · by_cases ht3 : s.readU8 p = 3
          · by_cases hl : len = 899
            · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                  SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                  LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                  LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                  LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                  LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                  LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                  LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                first
                  | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                  | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                      (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                  | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                      (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                  | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
            · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                  SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                  LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                  LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                  LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                  LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                  LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                  LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                first
                  | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                  | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                      (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                  | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                      (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                  | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
          · by_cases ht4 : s.readU8 p = 4
            · by_cases hl : len = 2
              · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                    SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                    LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                    LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                    LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                    LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                  first
                    | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
              · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                    SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                    LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                    LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                    LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                    LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                    LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                  first
                    | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                        (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                    | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                        LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
            · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
                  SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
                  LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
                  LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
                  LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
                  LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
                  LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
                  LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
                first
                  | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                  | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
                      (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                  | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
                      (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
                  | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
                      LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
                      LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
  · (simp_all (config := { maxSteps := 2000000 }) [LeanBunker.Action.decode, LeanBunker.Action.takeOpt, SolanaM.pure,
        SolanaM.require, SolanaM.fail, LeanSVM.loadU8, LeanSVM.loadU64, LeanSVM.rawLoadU8,
        LeanSVM.rawLoadU64, happ_bind, happ_map, happ_pure, happ_spure, happ_fail, happ_load8, happ_load64, happ_ite,
        LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
        LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
        LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
        LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
        LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] <;>
      first
        | (cases h <;> (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [← hrec] <;>
            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
        | (obtain ⟨hrec, hs⟩ := h <;> subst hs <;> rw [hrec] <;>
            (try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done)
        | ((try simp_all [UInt64.add_assoc, LeanBunker.Action.TAG_WITHDRAW,
            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP,
            LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD]) <;> done))
