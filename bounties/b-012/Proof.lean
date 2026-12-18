import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have nextCursor_exists : ∀ (acc : Ptr) (s : SvmState),
      ∃ a : Ptr, AccountView.nextCursor acc s = .ok a s := by
    intro acc s
    refine ⟨if s.readU8 acc == ABI.nonDupMarker then
        acc + ((s.readU64 (acc + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
      else acc + 8, ?_⟩
    exact (nextCursor_ok_iff acc _ s s).mpr ⟨rfl, rfl⟩
  have parse2_eq : ∀ (authority : Ptr),
      state.readU64 input = 2 →
      AccountView.nextCursor (Input.firstAccount input) state = .ok authority state →
      ∃ after1 : Ptr, Input.parse2 input state =
        .ok (Input.firstAccount input, authority,
          { ptr := after1 + 8, len := state.readU64 after1 }, after1 + 8 + state.readU64 after1) state ∧
        AccountView.nextCursor authority state = .ok after1 state := by
    intro authority hcount hnext
    obtain ⟨after1, hnc⟩ := nextCursor_exists authority state
    refine ⟨after1, ?_, hnc⟩
    have hnum : Input.numAccounts input state = .ok 2 state := by
      simp [Input.numAccounts, rawLoadU64, hcount]
    have hreq : SolanaM.require ((2 : UInt64) ≥ 2) Err.notEnoughAccountKeys state = .ok () state :=
      require_succeeds _ _ _ (by decide)
    have hskip : Input.skipAccounts after1 ((2 : UInt64) - 2) state = .ok after1 state := by
      unfold Input.skipAccounts
      rfl
    unfold Input.parse2
    simp only [Bind.bind, SolanaM.bind, SolanaM.pure, Pure.pure, rawLoadU64, hnum, hreq, hnext, hnc, hskip]
  -- contra helper: an entrypoint error equation contradicts acceptance
  have contra : ∀ (code : UInt64) (s : SvmState),
      entrypoint input state = .err code s → code ≠ 0 → False := by
    intro code s hfail hne
    have h2 : SolanaM.runEntry (entrypoint input) state = (code, s) := by
      unfold SolanaM.runEntry
      rw [hfail]
    rw [h2] at accepted
    exact hne (congrArg Prod.fst accepted)
  have hnum : Input.numAccounts input state = .ok (state.readU64 input) state := rfl
  have hcount : state.readU64 input = 2 := by
    by_cases h : state.readU64 input = 2
    · exact h
    · exfalso
      have hreqF : SolanaM.require (state.readU64 input == 2) Err.invalidArgument state
          = .err Err.invalidArgument state := by
        simp [SolanaM.require, SolanaM.fail, h]
      have hfail : entrypoint input state = .err Err.invalidArgument state := by
        simp only [entrypoint, Bind.bind, SolanaM.bind, hnum, hreqF]
      exact contra _ _ hfail (by decide)
  have hreqCnt : SolanaM.require (state.readU64 input == 2) Err.invalidArgument state
      = .ok () state :=
    require_succeeds _ _ _ (by simp [hcount])
  obtain ⟨after1, hparse, hnc⟩ := parse2_eq authority hcount second
  have hix : state.readU64 after1 = 24 := by
    by_cases h : state.readU64 after1 = 24
    · exact h
    · exfalso
      have hreqF : SolanaM.require (state.readU64 after1 == 24) Err.invalidInstructionData state
          = .err Err.invalidInstructionData state := by
        simp [SolanaM.require, SolanaM.fail, h]
      have hfail : entrypoint input state = .err Err.invalidInstructionData state := by
        simp only [entrypoint, Bind.bind, SolanaM.bind, hnum, hreqCnt, hparse, hreqF]
      exact contra _ _ hfail (by decide)
  have hixReq : SolanaM.require (state.readU64 after1 == 24) Err.invalidInstructionData state
      = .ok () state :=
    require_succeeds _ _ _ (by simp [hix])
  have hndq : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker := by
    by_cases h : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
    · exact h
    · exfalso
      have hndF : AccountView.requireNonDup (Input.firstAccount input) Err.invalidAccountData state
          = .err Err.invalidAccountData state := by
        simp [AccountView.requireNonDup, rawLoadU8, SolanaM.require, SolanaM.fail, SolanaM.bind, Bind.bind, h]
      have hfail : entrypoint input state = .err Err.invalidAccountData state := by
        simp only [entrypoint, Bind.bind, SolanaM.bind, hnum, hreqCnt, hparse, hixReq, hndF]
      exact contra _ _ hfail (by decide)
  have hndqEq : AccountView.requireNonDup (Input.firstAccount input) Err.invalidAccountData state
      = .ok () state := by
    simp [AccountView.requireNonDup, rawLoadU8, SolanaM.require, SolanaM.bind, Bind.bind, SolanaM.pure, Pure.pure, hndq]
  have hnda : state.readU8 authority = ABI.nonDupMarker := by
    by_cases h : state.readU8 authority = ABI.nonDupMarker
    · exact h
    · exfalso
      have hndF : AccountView.requireNonDup authority Err.invalidAccountData state
          = .err Err.invalidAccountData state := by
        simp [AccountView.requireNonDup, rawLoadU8, SolanaM.require, SolanaM.fail, SolanaM.bind, Bind.bind, h]
      have hfail : entrypoint input state = .err Err.invalidAccountData state := by
        simp only [entrypoint, Bind.bind, SolanaM.bind, hnum, hreqCnt, hparse, hixReq, hndqEq, hndF]
      exact contra _ _ hfail (by decide)
  have hndaEq : AccountView.requireNonDup authority Err.invalidAccountData state
      = .ok () state := by
    simp [AccountView.requireNonDup, rawLoadU8, SolanaM.require, SolanaM.bind, Bind.bind, SolanaM.pure, Pure.pure, hnda]
  have hwrit : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) ≠ 0 := by
    by_cases h : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) = 0
    · exfalso
      have hwF : AccountView.requireWritable (Input.firstAccount input) Err.invalidAccountData state
          = .err Err.invalidAccountData state := by
        simp [AccountView.requireWritable, AccountView.isWritable, rawLoadU8, SolanaM.require, SolanaM.fail, SolanaM.bind, Bind.bind, SolanaM.pure, Pure.pure, h]
      have hfail : entrypoint input state = .err Err.invalidAccountData state := by
        simp only [entrypoint, Bind.bind, SolanaM.bind, hnum, hreqCnt, hparse, hixReq, hndqEq, hndaEq, hwF]
      exact contra _ _ hfail (by decide)
    · exact h
  have hwritEq : AccountView.requireWritable (Input.firstAccount input) Err.invalidAccountData state
      = .ok () state := by
    simp [AccountView.requireWritable, AccountView.isWritable, rawLoadU8, SolanaM.require, SolanaM.bind, Bind.bind, SolanaM.pure, Pure.pure, hwrit]
  have hsign : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 := by
    by_cases h : state.readU8 (authority + ABI.accIsSignerOffset) = 0
    · exfalso
      have hsF : AccountView.requireSigner authority Err.missingRequiredSignature state
          = .err Err.missingRequiredSignature state := by
        simp only [AccountView.requireSigner, AccountView.isSigner, Bind.bind, SolanaM.bind, Pure.pure,
          SolanaM.pure, rawLoadU8, h, bne_self_eq_false, SolanaM.require, Bool.false_eq_true, ↓reduceIte,
          SolanaM.fail]
      have hfail : entrypoint input state = .err Err.missingRequiredSignature state := by
        simp only [entrypoint, Bind.bind, SolanaM.bind, hnum, hreqCnt, hparse, hixReq, hndqEq, hndaEq, hwritEq, hsF]
      exact contra _ _ hfail (by decide)
    · exact h
  have hsignEq : AccountView.requireSigner authority Err.missingRequiredSignature state
      = .ok () state :=
    (requireSigner_ok_iff authority Err.missingRequiredSignature state state).mpr ⟨hsign, rfl⟩
  have hown : readPubkey state (AccountView.ownerPtr (Input.firstAccount input))
      = readPubkey state (after1 + 8 + state.readU64 after1) := by
    by_cases h : readPubkey state (AccountView.ownerPtr (Input.firstAccount input))
        = readPubkey state (after1 + 8 + state.readU64 after1)
    · exact h
    · exfalso
      have hpk : pubkeyEq (AccountView.ownerPtr (Input.firstAccount input))
            (after1 + 8 + state.readU64 after1) state = .ok false state :=
        (pubkeyEq_ok_iff _ _ false state state).mpr ⟨by simp [h], rfl⟩
      have hownF : requireKeyEq (AccountView.ownerPtr (Input.firstAccount input))
            (after1 + 8 + state.readU64 after1) Err.illegalOwner state
          = .err Err.illegalOwner state := by
        simp [requireKeyEq, SolanaM.require, SolanaM.fail, SolanaM.bind, Bind.bind, hpk]
      have hfail : entrypoint input state = .err Err.illegalOwner state := by
        simp only [entrypoint, Bind.bind, SolanaM.bind, hnum, hreqCnt, hparse, hixReq, hndqEq, hndaEq, hwritEq, hsignEq, hownF]
      exact contra _ _ hfail (by decide)
  have hownEq : requireKeyEq (AccountView.ownerPtr (Input.firstAccount input))
        (after1 + 8 + state.readU64 after1) Err.illegalOwner state = .ok () state :=
    (requireKeyEq_ok_iff _ _ _ state state).mpr ⟨hown, rfl⟩
  have hlenEq : AccountView.dataLen (Input.firstAccount input) state
      = .ok (state.readU64 (Input.firstAccount input + ABI.accDataLenOffset)) state := rfl
  have hlen : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = 72 := by
    by_cases h : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = 72
    · exact h
    · exfalso
      have hreqF : SolanaM.require
            (state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) == quotaSize)
            Err.invalidAccountData state
          = .err Err.invalidAccountData state := by
        simp [SolanaM.require, SolanaM.fail, quotaSize, h]
      have hfail : entrypoint input state = .err Err.invalidAccountData state := by
        simp only [entrypoint, Bind.bind, SolanaM.bind, hnum, hreqCnt, hparse, hixReq, hndqEq, hndaEq, hwritEq, hsignEq, hownEq, hlenEq, hreqF]
      exact contra _ _ hfail (by decide)
  have hlenReq : SolanaM.require
        (state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) == quotaSize)
        Err.invalidAccountData state = .ok () state :=
    require_succeeds _ _ _ (by simp [hlen, quotaSize])
  have hload0 : loadU64 (after1 + 8) 0 state
      = .ok (state.readU64 (after1 + 8 + 0)) state := rfl
  have hload8 : loadU64 (after1 + 8) 8 state
      = .ok (state.readU64 (after1 + 8 + 8)) state := rfl
  have hload16 : loadU64 (after1 + 8) 16 state
      = .ok (state.readU64 (after1 + 8 + 16)) state := rfl
  have htail : entrypoint input state =
      (if state.readU64 (after1 + 8 + 0) == 1 then
        initializeQuota (Input.firstAccount input) authority (state.readU64 (after1 + 8 + 8))
          (state.readU64 (after1 + 8 + 16))
       else if state.readU64 (after1 + 8 + 0) == 2 then
        reserveQuota (Input.firstAccount input) authority (state.readU64 (after1 + 8 + 8))
          (state.readU64 (after1 + 8 + 16))
       else SolanaM.fail Err.invalidInstructionData) state := by
    simp only [entrypoint, Bind.bind, SolanaM.bind, hnum, hreqCnt, hparse, hixReq, hndqEq, hndaEq,
      hwritEq, hsignEq, hownEq, hlenEq, hlenReq, hload0, hload8, hload16]
  have hreadEq : AccountView.readDataU64 (Input.firstAccount input) 0 state
      = .ok (state.readU64 (Input.firstAccount input + (ABI.accDataOffset + 0))) state := rfl
  have hversion : state.readU64 (Input.firstAccount input + (ABI.accDataOffset + 0)) = 1 :=
    initialized
  have hopNe1 : state.readU64 (after1 + 8 + 0) ≠ 1 := by
    by_cases h : state.readU64 (after1 + 8 + 0) = 1
    · exfalso
      by_cases hsq : state.readU8 (Input.firstAccount input + ABI.accIsSignerOffset) = 0
      · have hsQF : AccountView.requireSigner (Input.firstAccount input)
            Err.missingRequiredSignature state
            = .err Err.missingRequiredSignature state := by
          simp only [AccountView.requireSigner, AccountView.isSigner, Bind.bind, SolanaM.bind, Pure.pure,
            SolanaM.pure, rawLoadU8, hsq, bne_self_eq_false, SolanaM.require, Bool.false_eq_true, ↓reduceIte,
            SolanaM.fail]
        have hinitF : initializeQuota (Input.firstAccount input) authority
              (state.readU64 (after1 + 8 + 8)) (state.readU64 (after1 + 8 + 16)) state
            = .err Err.missingRequiredSignature state := by
          simp only [initializeQuota, Bind.bind, SolanaM.bind, hsQF]
        have hfail : entrypoint input state = .err Err.missingRequiredSignature state := by
          rw [htail]
          simp only [h, beq_self_eq_true, ↓reduceIte, hinitF]
        exact contra _ _ hfail (by decide)
      · have hsQEq : AccountView.requireSigner (Input.firstAccount input)
            Err.missingRequiredSignature state = .ok () state :=
          (requireSigner_ok_iff (Input.firstAccount input) Err.missingRequiredSignature state state).mpr
            ⟨hsq, rfl⟩
        have h10 : ((1 : UInt64) == 0) = false := by decide
        have hreqVerF : SolanaM.require
              (state.readU64 (Input.firstAccount input + (ABI.accDataOffset + 0)) == 0)
              Err.accountAlreadyInitialized state
            = .err Err.accountAlreadyInitialized state := by
          simp only [hversion, h10, SolanaM.require, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
        have hinitF : initializeQuota (Input.firstAccount input) authority
              (state.readU64 (after1 + 8 + 8)) (state.readU64 (after1 + 8 + 16)) state
            = .err Err.accountAlreadyInitialized state := by
          simp only [initializeQuota, Bind.bind, SolanaM.bind, hsQEq, hreadEq, hreqVerF]
        have hfail : entrypoint input state = .err Err.accountAlreadyInitialized state := by
          rw [htail]
          simp only [h, beq_self_eq_true, ↓reduceIte, hinitF]
        exact contra _ _ hfail (by decide)
    · exact h
  have hop2 : state.readU64 (after1 + 8 + 0) = 2 := by
    by_cases h : state.readU64 (after1 + 8 + 0) = 2
    · exact h
    · exfalso
      have h1f : (state.readU64 (after1 + 8 + 0) == 1) = false := by
        cases h2 : (state.readU64 (after1 + 8 + 0) == 1) with
        | false => rfl
        | true => exact absurd (eq_of_beq h2) hopNe1
      have h2f : (state.readU64 (after1 + 8 + 0) == 2) = false := by
        cases h2 : (state.readU64 (after1 + 8 + 0) == 2) with
        | false => rfl
        | true => exact absurd (eq_of_beq h2) h
      have hfail : entrypoint input state = .err Err.invalidInstructionData state := by
        rw [htail]
        simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
      exact contra _ _ hfail (by decide)
  have hkey : readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset)
      = readPubkey state (AccountView.keyPtr authority) := by
    by_cases h : readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset)
        = readPubkey state (AccountView.keyPtr authority)
    · exact h
    · exfalso
      have hreqVerOk : SolanaM.require
            (state.readU64 (Input.firstAccount input + (ABI.accDataOffset + 0)) == 1)
            Err.uninitializedAccount state = .ok () state :=
        require_succeeds _ _ _ (by simp only [hversion, beq_self_eq_true])
      have hpkF : pubkeyEq (AccountView.dataPtr (Input.firstAccount input) + authorityOffset)
            (AccountView.keyPtr authority) state = .ok false state :=
        (pubkeyEq_ok_iff _ _ false state state).mpr ⟨by simp [h], rfl⟩
      have hkeyF : requireKeyEq (AccountView.dataPtr (Input.firstAccount input) + authorityOffset)
            (AccountView.keyPtr authority) Err.incorrectProgramId state
          = .err Err.incorrectProgramId state := by
        simp only [requireKeyEq, SolanaM.bind, Bind.bind, hpkF, SolanaM.require, Bool.false_eq_true,
          ↓reduceIte, SolanaM.fail]
      have hresF : reserveQuota (Input.firstAccount input) authority
            (state.readU64 (after1 + 8 + 8)) (state.readU64 (after1 + 8 + 16)) state
          = .err Err.incorrectProgramId state := by
        simp only [reserveQuota, Bind.bind, SolanaM.bind, hreadEq, hreqVerOk, hkeyF]
      have h1f : (state.readU64 (after1 + 8 + 0) == 1) = false := by
        cases h2 : (state.readU64 (after1 + 8 + 0) == 1) with
        | false => rfl
        | true => exact absurd (eq_of_beq h2) hopNe1
      have h21 : ((2 : UInt64) == 1) = false := by decide
      have hfail : entrypoint input state = .err Err.incorrectProgramId state := by
        rw [htail]
        simp only [hop2, h1f, h21, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hresF]
      exact contra _ _ hfail (by decide)
  exact ⟨hsign, hkey⟩
