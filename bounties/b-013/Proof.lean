import FoundraSpendQuota

open LeanSVM LeanSVM.Verify
namespace Foundra.SpendQuota


theorem bind_cases {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState} {r : SvmStep β}
    (h : (m >>= f) s = r) :
    (∃ a s1, m s = .ok a s1 ∧ f a s1 = r) ∨ (∃ c s1, m s = .err c s1 ∧ r = .err c s1) := by
  cases hm : m s with
  | ok a s1 => exact Or.inl ⟨a, s1, rfl, by simpa [Bind.bind, SolanaM.bind, hm] using h⟩
  | err c s1 => exact Or.inr ⟨c, s1, rfl, by simpa [Bind.bind, SolanaM.bind, hm] using h.symm⟩

theorem require_err {cond : Bool} {code c : UInt64} {s s' : SvmState}
    (h : SolanaM.require cond code s = .err c s') : c = code ∧ s' = s := by
  cases cond <;> simp [SolanaM.require, SolanaM.fail, SolanaM.pure] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem pubkeyCopy_ok_ex (dst src : Ptr) (s : SvmState) :
    ∃ s', pubkeyCopy dst src s = .ok () s' :=
  ⟨_, rfl⟩

theorem nextCursor_ok (acc : AccountView) (s : SvmState) :
    ∃ nxt, AccountView.nextCursor acc s = .ok nxt s := by
  unfold AccountView.nextCursor
  by_cases h : s.readU8 acc == ABI.nonDupMarker
  · simp [rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.pure, h]
  · simp [rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.pure, h]

theorem skipAccounts_ok (cursor : Ptr) (rem : UInt64) (s : SvmState) :
    ∃ p, Input.skipAccounts cursor rem s = .ok p s := by
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      ∃ p, Input.skipAccounts c r s = .ok p s from this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0]
    exact ⟨c, by unfold Input.skipAccounts; simp⟩
  | succ k ih =>
    intro r c hr
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    obtain ⟨nxt, hnc⟩ := nextCursor_ok c s
    obtain ⟨p, hp⟩ := ih (r - 1) nxt (by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega)
    refine ⟨p, ?_⟩
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind, hnc]
    exact hp

theorem parse2_cases (input : Ptr) (s : SvmState) :
    (∃ a1 ix pid, Input.parse2 input s = .ok (Input.firstAccount input, a1, ix, pid) s) ∨
    (∃ c, Input.parse2 input s = .err c s ∧ c ≠ 0) := by
  by_cases hn : s.readU64 input ≥ 2
  · obtain ⟨a1, hnc1⟩ := nextCursor_ok (Input.firstAccount input) s
    obtain ⟨a2, hnc2⟩ := nextCursor_ok a1 s
    obtain ⟨after, hskip⟩ := skipAccounts_ok a2 (s.readU64 input - 2) s
    refine Or.inl ⟨a1, { ptr := after + 8, len := s.readU64 after }, after + 8 + s.readU64 after, ?_⟩
    unfold Input.parse2 Input.numAccounts
    simp only [rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require, hn, decide_true,
      ↓reduceIte, SolanaM.pure, hnc1, hnc2, hskip, Pure.pure]
  · refine Or.inr ⟨Err.notEnoughAccountKeys, ?_, by decide⟩
    have hnb : decide (s.readU64 input ≥ 2) = false := decide_eq_false hn
    unfold Input.parse2 Input.numAccounts
    simp only [rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require, hnb,
      Bool.false_eq_true, ↓reduceIte, SolanaM.fail]

theorem reserve_err {budget cap reserved expected sequence amount code : UInt64}
    {state next : SvmState}
    (failed : reserve budget cap reserved expected sequence amount state = .err code next) :
    code ≠ 0 ∧ next = state := by
  unfold reserve at failed
  split at failed
  · cases failed; exact ⟨by decide, rfl⟩
  · split at failed
    · cases failed; exact ⟨by decide, rfl⟩
    · split at failed
      · cases failed; exact ⟨by decide, rfl⟩
      · split at failed
        · cases failed; exact ⟨by decide, rfl⟩
        · cases failed




theorem pubkeyEq_ok_ex (p1 p2 : Ptr) (s : SvmState) :
    ∃ b, pubkeyEq p1 p2 s = .ok b s :=
  ⟨_, (pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩⟩

theorem reqNonDup_err {acc : AccountView} {e c : UInt64} {s s' : SvmState}
    (h : AccountView.requireNonDup acc e s = .err c s') : c = e ∧ s' = s := by
  rcases bind_cases h with ⟨b, s1, h1, h2⟩ | ⟨c1, s1, h1, h2⟩
  · have hs1 : s1 = s := PureM.eq_state (PureM.rawLoadU8 _) h1
    subst hs1; exact require_err h2
  · cases h1

theorem reqWritable_err {acc : AccountView} {e c : UInt64} {s s' : SvmState}
    (h : AccountView.requireWritable acc e s = .err c s') : c = e ∧ s' = s := by
  rcases bind_cases h with ⟨b, s1, h1, h2⟩ | ⟨c1, s1, h1, h2⟩
  · have hs1 : s1 = s := PureM.eq_state (PureM.isWritable _) h1
    subst hs1; exact require_err h2
  · cases h1

theorem reqSigner_err {acc : AccountView} {e c : UInt64} {s s' : SvmState}
    (h : AccountView.requireSigner acc e s = .err c s') : c = e ∧ s' = s := by
  rcases bind_cases h with ⟨b, s1, h1, h2⟩ | ⟨c1, s1, h1, h2⟩
  · have hs1 : s1 = s := PureM.eq_state (PureM.isSigner _) h1
    subst hs1; exact require_err h2
  · cases h1

theorem reqKeyEq_err {p1 p2 : Ptr} {e c : UInt64} {s s' : SvmState}
    (h : requireKeyEq p1 p2 e s = .err c s') : c = e ∧ s' = s := by
  rcases bind_cases h with ⟨b, s1, h1, h2⟩ | ⟨c1, s1, h1, h2⟩
  · have hs1 : s1 = s := PureM.eq_state (PureM.pubkeyEq _ _) h1
    subst hs1; exact require_err h2
  · obtain ⟨b, hb⟩ := pubkeyEq_ok_ex p1 p2 s
    rw [hb] at h1; cases h1

theorem ww_writeDataU64 (q : AccountView) (off v : UInt64)
    (hfits : (AccountView.dataPtr q).toNat + 72 ≤ 2 ^ 64) (hoff : off.toNat + 8 ≤ 72) :
    WritesWithin (inSpan (AccountView.dataPtr q) 72) (AccountView.writeDataU64 q off v) := by
  have hptr : q + (ABI.accDataOffset + off) = AccountView.dataPtr q + off :=
    (u64_add_assoc q ABI.accDataOffset off).symm
  have hle : (q + (ABI.accDataOffset + off)).toNat + 8 ≤ 2 ^ 64 := by
    rw [hptr, u64_add_toNat_noWrap (by omega)]
    omega
  have h := WritesWithin.writeDataU64 q off v hle
  rw [hptr] at h
  refine WritesWithin.weaken ?_ h
  intro x hx
  exact inSpan_sub_offset (by omega) (by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    omega) hx

theorem ww_pubkeyCopy (q : AccountView) (src : Ptr)
    (hfits : (AccountView.dataPtr q).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr q) 72)
      (pubkeyCopy (AccountView.dataPtr q + authorityOffset) src) := by
  have hao : authorityOffset.toNat = 8 := rfl
  have h := WritesWithin.pubkeyCopy (AccountView.dataPtr q + authorityOffset) src (by
    rw [u64_add_toNat_noWrap (by omega)]
    omega)
  refine WritesWithin.weaken ?_ h
  intro x hx
  exact inSpan_sub_offset (by omega) (by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    omega) hx

theorem ww_initialize (q a : AccountView) (b p : UInt64)
    (hfits : (AccountView.dataPtr q).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr q) 72) (initializeQuota q a b p) := by
  unfold initializeQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireSigner q)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 q 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (ww_pubkeyCopy q (AccountView.keyPtr a) hfits) fun _ =>
    WritesWithin.bind (ww_writeDataU64 q budgetOffset b hfits (by decide)) fun _ =>
    WritesWithin.bind (ww_writeDataU64 q perRequestOffset p hfits (by decide)) fun _ =>
    WritesWithin.bind (ww_writeDataU64 q reservedOffset 0 hfits (by decide)) fun _ =>
    WritesWithin.bind (ww_writeDataU64 q sequenceOffset 1 hfits (by decide)) fun _ =>
    ww_writeDataU64 q 0 1 hfits (by decide)

theorem ww_reserve (q a : AccountView) (sq am : UInt64)
    (hfits : (AccountView.dataPtr q).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr q) 72) (reserveQuota q a sq am) := by
  have hres : ∀ bdg cap res exp : UInt64,
      WritesWithin (inSpan (AccountView.dataPtr q) 72) (reserve bdg cap res exp sq am) := by
    intro bdg cap res exp s v s' hok x _
    obtain ⟨t, f⟩ := v
    have hs : s' = s :=
      (successfulReservation bdg cap res exp sq am t f s s' hok).2.2.2.2.2.2.2
    rw [hs]
  unfold reserveQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 q 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireKeyEq _ _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 q budgetOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 q perRequestOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 q reservedOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 q sequenceOffset)) fun _ =>
    WritesWithin.bind (hres _ _ _ _) fun pr =>
    WritesWithin.bind (ww_writeDataU64 q reservedOffset pr.1 hfits (by decide)) fun _ =>
    ww_writeDataU64 q sequenceOffset pr.2 hfits (by decide)


theorem parse2_fst {input : Ptr} {s : SvmState}
    {r : AccountView × AccountView × ByteSlice × Ptr} {s' : SvmState}
    (h : Input.parse2 input s = .ok r s') :
    r.1 = Input.firstAccount input ∧ s' = s := by
  have hstate := PureM.eq_state (PureM.parse2 input) h
  refine ⟨?_, hstate⟩
  unfold Input.parse2 at h
  simp only [bind_ok_iff, Input.numAccounts, rawLoadU64_ok_iff, require_ok_iff,
    pure_ok_iff] at h
  rcases h with ⟨n, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩
  rw [hr]

theorem parse2_err {input : Ptr} {c : UInt64} {s s' : SvmState}
    (h : Input.parse2 input s = .err c s') : c ≠ 0 ∧ s' = s := by
  rcases parse2_cases input s with ⟨a1, ix, pid, hok⟩ | ⟨c', herr, hc'⟩
  · rw [hok] at h; cases h
  · rw [herr] at h
    simp only [SvmStep.err.injEq] at h
    exact ⟨by rw [← h.1]; exact hc', h.2.symm⟩

theorem init_err {q a : AccountView} {b p c : UInt64} {s s' : SvmState}
    (h : initializeQuota q a b p s = .err c s') : c ≠ 0 ∧ s' = s := by
  unfold initializeQuota at h
  rcases bind_cases h with ⟨u, s1, h1, hrest⟩ | ⟨c1, s1, h1, hrest⟩
  · have hs1 : s1 = s := PureM.eq_state (PureM.requireSigner q) h1
    rw [hs1] at hrest
    rcases bind_cases hrest with ⟨v, s2, h2, hrest⟩ | ⟨c2, s2, h2, hrest⟩
    · have hs2 : s2 = s := PureM.eq_state (PureM.readDataU64 q 0) h2
      rw [hs2] at hrest
      rcases bind_cases hrest with ⟨u, s3, h3, hrest⟩ | ⟨c3, s3, h3, hrest⟩
      · have hs3 : s3 = s := PureM.eq_state (PureM.require _ _) h3
        rw [hs3] at hrest
        rcases bind_cases hrest with ⟨u, s4, h4, hrest⟩ | ⟨c4, s4, h4, hrest⟩
        · have hs4 : s4 = s := PureM.eq_state (PureM.require _ _) h4
          rw [hs4] at hrest
          rcases bind_cases hrest with ⟨u, s5, h5, hrest⟩ | ⟨c5, s5, h5, hrest⟩
          · rcases bind_cases hrest with ⟨u, s6, h6, hrest⟩ | ⟨c6, s6, h6, hrest⟩
            · rcases bind_cases hrest with ⟨u, s7, h7, hrest⟩ | ⟨c7, s7, h7, hrest⟩
              · rcases bind_cases hrest with ⟨u, s8, h8, hrest⟩ | ⟨c8, s8, h8, hrest⟩
                · rcases bind_cases hrest with ⟨u, s9, h9, hrest⟩ | ⟨c9, s9, h9, hrest⟩
                  · unfold AccountView.writeDataU64 rawStoreU64 at hrest
                    cases hrest
                  · unfold AccountView.writeDataU64 rawStoreU64 at h9
                    cases h9
                · unfold AccountView.writeDataU64 rawStoreU64 at h8
                  cases h8
              · unfold AccountView.writeDataU64 rawStoreU64 at h7
                cases h7
            · unfold AccountView.writeDataU64 rawStoreU64 at h6
              cases h6
          · obtain ⟨sX, hX⟩ := pubkeyCopy_ok_ex _ _ s
            rw [hX] at h5
            cases h5
        · obtain ⟨hc, hs⟩ := require_err h4
          simp only [SvmStep.err.injEq] at hrest
          exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
      · obtain ⟨hc, hs⟩ := require_err h3
        simp only [SvmStep.err.injEq] at hrest
        exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
    · unfold AccountView.readDataU64 rawLoadU64 at h2
      cases h2
  · obtain ⟨hc, hs⟩ := reqSigner_err h1
    simp only [SvmStep.err.injEq] at hrest
    exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩

theorem reserveQ_err {q a : AccountView} {sq am c : UInt64} {s s' : SvmState}
    (h : reserveQuota q a sq am s = .err c s') : c ≠ 0 ∧ s' = s := by
  unfold reserveQuota at h
  rcases bind_cases h with ⟨v, s1, h1, hrest⟩ | ⟨c1, s1, h1, hrest⟩
  · have hs1 : s1 = s := PureM.eq_state (PureM.readDataU64 q 0) h1
    rw [hs1] at hrest
    rcases bind_cases hrest with ⟨u, s2, h2, hrest⟩ | ⟨c2, s2, h2, hrest⟩
    · have hs2 : s2 = s := PureM.eq_state (PureM.require _ _) h2
      rw [hs2] at hrest
      rcases bind_cases hrest with ⟨u, s3, h3, hrest⟩ | ⟨c3, s3, h3, hrest⟩
      · have hs3 : s3 = s := PureM.eq_state (PureM.requireKeyEq _ _ _) h3
        rw [hs3] at hrest
        rcases bind_cases hrest with ⟨v, s4, h4, hrest⟩ | ⟨c4, s4, h4, hrest⟩
        · have hs4 : s4 = s := PureM.eq_state (PureM.readDataU64 q budgetOffset) h4
          rw [hs4] at hrest
          rcases bind_cases hrest with ⟨v, s5, h5, hrest⟩ | ⟨c5, s5, h5, hrest⟩
          · have hs5 : s5 = s := PureM.eq_state (PureM.readDataU64 q perRequestOffset) h5
            rw [hs5] at hrest
            rcases bind_cases hrest with ⟨v, s6, h6, hrest⟩ | ⟨c6, s6, h6, hrest⟩
            · have hs6 : s6 = s := PureM.eq_state (PureM.readDataU64 q reservedOffset) h6
              rw [hs6] at hrest
              rcases bind_cases hrest with ⟨v, s7, h7, hrest⟩ | ⟨c7, s7, h7, hrest⟩
              · have hs7 : s7 = s := PureM.eq_state (PureM.readDataU64 q sequenceOffset) h7
                rw [hs7] at hrest
                rcases bind_cases hrest with ⟨pr, s8, h8, hrest⟩ | ⟨c8, s8, h8, hrest⟩
                · obtain ⟨t, f⟩ := pr
                  rcases bind_cases hrest with ⟨u, s9, h9, hrest⟩ | ⟨c9, s9, h9, hrest⟩
                  · unfold AccountView.writeDataU64 rawStoreU64 at hrest
                    cases hrest
                  · unfold AccountView.writeDataU64 rawStoreU64 at h9
                    cases h9
                · obtain ⟨hc, hs⟩ := reserve_err h8
                  simp only [SvmStep.err.injEq] at hrest
                  exact ⟨by rw [hrest.1]; exact hc, hrest.2.trans hs⟩
              · unfold AccountView.readDataU64 rawLoadU64 at h7
                cases h7
            · unfold AccountView.readDataU64 rawLoadU64 at h6
              cases h6
          · unfold AccountView.readDataU64 rawLoadU64 at h5
            cases h5
        · unfold AccountView.readDataU64 rawLoadU64 at h4
          cases h4
      · obtain ⟨hc, hs⟩ := reqKeyEq_err h3
        simp only [SvmStep.err.injEq] at hrest
        exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
    · obtain ⟨hc, hs⟩ := require_err h2
      simp only [SvmStep.err.injEq] at hrest
      exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
  · unfold AccountView.readDataU64 rawLoadU64 at h1
    cases h1

theorem entrypoint_err {input : Ptr} {c : UInt64} {s s' : SvmState}
    (h : entrypoint input s = .err c s') : c ≠ 0 ∧ s' = s := by
  unfold entrypoint at h
  rcases bind_cases h with ⟨count, s1, h1, hrest⟩ | ⟨c1, s1, h1, hrest⟩
  · have hs1 : s1 = s := PureM.eq_state (PureM.numAccounts input) h1
    rw [hs1] at hrest
    rcases bind_cases hrest with ⟨u, s2, h2, hrest⟩ | ⟨c2, s2, h2, hrest⟩
    · have hs2 : s2 = s := PureM.eq_state (PureM.require _ _) h2
      rw [hs2] at hrest
      rcases bind_cases hrest with ⟨tuple, s3, h3, hrest⟩ | ⟨c3, s3, h3, hrest⟩
      · have hs3 : s3 = s := PureM.eq_state (PureM.parse2 input) h3
        rw [hs3] at hrest
        obtain ⟨q, a, ix, pid⟩ := tuple
        rcases bind_cases hrest with ⟨u, s4, h4, hrest⟩ | ⟨c4, s4, h4, hrest⟩
        · have hs4 : s4 = s := PureM.eq_state (PureM.require _ _) h4
          rw [hs4] at hrest
          rcases bind_cases hrest with ⟨u, s5, h5, hrest⟩ | ⟨c5, s5, h5, hrest⟩
          · have hs5 : s5 = s := PureM.eq_state (PureM.requireNonDup q) h5
            rw [hs5] at hrest
            rcases bind_cases hrest with ⟨u, s6, h6, hrest⟩ | ⟨c6, s6, h6, hrest⟩
            · have hs6 : s6 = s := PureM.eq_state (PureM.requireNonDup a) h6
              rw [hs6] at hrest
              rcases bind_cases hrest with ⟨u, s7, h7, hrest⟩ | ⟨c7, s7, h7, hrest⟩
              · have hs7 : s7 = s := PureM.eq_state (PureM.requireWritable q) h7
                rw [hs7] at hrest
                rcases bind_cases hrest with ⟨u, s8, h8, hrest⟩ | ⟨c8, s8, h8, hrest⟩
                · have hs8 : s8 = s := PureM.eq_state (PureM.requireSigner a) h8
                  rw [hs8] at hrest
                  rcases bind_cases hrest with ⟨u, s9, h9, hrest⟩ | ⟨c9, s9, h9, hrest⟩
                  · have hs9 : s9 = s := PureM.eq_state (PureM.requireKeyEq _ _ _) h9
                    rw [hs9] at hrest
                    rcases bind_cases hrest with ⟨size, s10, h10, hrest⟩ | ⟨c10, s10, h10, hrest⟩
                    · have hs10 : s10 = s := PureM.eq_state (PureM.dataLen q) h10
                      rw [hs10] at hrest
                      rcases bind_cases hrest with ⟨u, s11, h11, hrest⟩ | ⟨c11, s11, h11, hrest⟩
                      · have hs11 : s11 = s := PureM.eq_state (PureM.require _ _) h11
                        rw [hs11] at hrest
                        rcases bind_cases hrest with ⟨op, s12, h12, hrest⟩ | ⟨c12, s12, h12, hrest⟩
                        · have hs12 : s12 = s := PureM.eq_state (PureM.loadU64 _ _) h12
                          rw [hs12] at hrest
                          rcases bind_cases hrest with ⟨fst, s13, h13, hrest⟩ | ⟨c13, s13, h13, hrest⟩
                          · have hs13 : s13 = s := PureM.eq_state (PureM.loadU64 _ _) h13
                            rw [hs13] at hrest
                            rcases bind_cases hrest with ⟨snd, s14, h14, hrest⟩ | ⟨c14, s14, h14, hrest⟩
                            · have hs14 : s14 = s := PureM.eq_state (PureM.loadU64 _ _) h14
                              rw [hs14] at hrest
                              by_cases h1 : op == 1
                              · simp only [h1, ↓reduceIte] at hrest
                                exact init_err hrest
                              · by_cases h2 : op == 2
                                · simp only [h1, h2, ↓reduceIte] at hrest
                                  exact reserveQ_err hrest
                                · have hop1 : (op == 1) = false := by
                                    cases hb : (op == 1) with
                                    | false => rfl
                                    | true => exact absurd hb h1
                                  have hop2 : (op == 2) = false := by
                                    cases hb : (op == 2) with
                                    | false => rfl
                                    | true => exact absurd hb h2
                                  rw [hop1, hop2] at hrest
                                  have hfail : (SolanaM.fail Err.invalidInstructionData :
                                      SolanaM Unit) s = .err c s' := hrest
                                  simp only [SolanaM.fail, SvmStep.err.injEq] at hfail
                                  exact ⟨by rw [← hfail.1]; decide, hfail.2.symm⟩
                            · unfold loadU64 rawLoadU64 at h14
                              cases h14
                          · unfold loadU64 rawLoadU64 at h13
                            cases h13
                        · unfold loadU64 rawLoadU64 at h12
                          cases h12
                      · obtain ⟨hc, hs⟩ := require_err h11
                        simp only [SvmStep.err.injEq] at hrest
                        exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
                    · unfold AccountView.dataLen rawLoadU64 at h10
                      cases h10
                  · obtain ⟨hc, hs⟩ := reqKeyEq_err h9
                    simp only [SvmStep.err.injEq] at hrest
                    exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
                · obtain ⟨hc, hs⟩ := reqSigner_err h8
                  simp only [SvmStep.err.injEq] at hrest
                  exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
              · obtain ⟨hc, hs⟩ := reqWritable_err h7
                simp only [SvmStep.err.injEq] at hrest
                exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
            · obtain ⟨hc, hs⟩ := reqNonDup_err h6
              simp only [SvmStep.err.injEq] at hrest
              exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
          · obtain ⟨hc, hs⟩ := reqNonDup_err h5
            simp only [SvmStep.err.injEq] at hrest
            exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
        · obtain ⟨hc, hs⟩ := require_err h4
          simp only [SvmStep.err.injEq] at hrest
          exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
      · obtain ⟨hc, hs⟩ := parse2_err h3
        simp only [SvmStep.err.injEq] at hrest
        exact ⟨by rw [hrest.1]; exact hc, hrest.2.trans hs⟩
    · obtain ⟨hc, hs⟩ := require_err h2
      simp only [SvmStep.err.injEq] at hrest
      exact ⟨by rw [hrest.1, hc]; decide, hrest.2.trans hs⟩
  · unfold Input.numAccounts rawLoadU64 at h1
    cases h1

theorem entrypoint_ok_frame {input : Ptr} {s result : SvmState}
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (hok : entrypoint input s = .ok () result) {addr : UInt64}
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = s.readU8 addr := by
  have hout : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    intro hspan
    unfold inSpan at hspan
    have h72 : (72 : UInt64).toNat = 72 := rfl
    omega
  unfold entrypoint at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨count, s1, h1, hrest⟩
  have hs1 : s1 = s := PureM.eq_state (PureM.numAccounts input) h1
  rw [hs1] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨u, s2, h2, hrest⟩
  have hs2 : s2 = s := PureM.eq_state (PureM.require _ _) h2
  rw [hs2] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨tuple, s3, h3, hrest⟩
  have hfst := parse2_fst h3
  obtain ⟨q, a, ix, pid⟩ := tuple
  have hq : q = Input.firstAccount input := hfst.1
  rw [hq] at hrest
  have hs3 : s3 = s := hfst.2
  rw [hs3] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨u, s4, h4, hrest⟩
  have hs4 : s4 = s := PureM.eq_state (PureM.require _ _) h4
  rw [hs4] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨u, s5, h5, hrest⟩
  have hs5 : s5 = s := PureM.eq_state (PureM.requireNonDup _) h5
  rw [hs5] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨u, s6, h6, hrest⟩
  have hs6 : s6 = s := PureM.eq_state (PureM.requireNonDup _) h6
  rw [hs6] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨u, s7, h7, hrest⟩
  have hs7 : s7 = s := PureM.eq_state (PureM.requireWritable _) h7
  rw [hs7] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨u, s8, h8, hrest⟩
  have hs8 : s8 = s := PureM.eq_state (PureM.requireSigner _) h8
  rw [hs8] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨u, s9, h9, hrest⟩
  have hs9 : s9 = s := PureM.eq_state (PureM.requireKeyEq _ _ _) h9
  rw [hs9] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨size, s10, h10, hrest⟩
  have hs10 : s10 = s := PureM.eq_state (PureM.dataLen _) h10
  rw [hs10] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨u, s11, h11, hrest⟩
  have hs11 : s11 = s := PureM.eq_state (PureM.require _ _) h11
  rw [hs11] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨op, s12, h12, hrest⟩
  have hs12 : s12 = s := PureM.eq_state (PureM.loadU64 _ _) h12
  rw [hs12] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨fst, s13, h13, hrest⟩
  have hs13 : s13 = s := PureM.eq_state (PureM.loadU64 _ _) h13
  rw [hs13] at hrest
  rcases (bind_ok_iff _ _ _ _ _).mp hrest with ⟨snd, s14, h14, hrest⟩
  have hs14 : s14 = s := PureM.eq_state (PureM.loadU64 _ _) h14
  rw [hs14] at hrest
  by_cases h1 : op == 1
  · simp only [h1, ↓reduceIte] at hrest
    exact WritesWithin.readU8_outside (ww_initialize _ _ _ _ fits) hrest hout
  · by_cases h2 : op == 2
    · simp only [h1, h2, ↓reduceIte] at hrest
      exact WritesWithin.readU8_outside (ww_reserve _ _ _ _ fits) hrest hout
    · simp only [h1, h2, ↓reduceIte, SolanaM.fail] at hrest
      cases hrest

end Foundra.SpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  cases hE : entrypoint input state with
  | ok u result' =>
    cases u
    have hr : result' = result := by
      simpa [SolanaM.runEntry, hE] using accepted
    subst hr
    exact entrypoint_ok_frame fits hE outside
  | err code result' =>
    have hc : code = 0 ∧ result' = result := by
      simpa [SolanaM.runEntry, hE] using accepted
    exact ((entrypoint_err hE).1 hc.1).elim
