import LeanGuard

open LeanGuard

theorem decLE_lt : ∀ (k : Bytes), decLE k < 256 ^ k.length
  | [] => by simp [decLE]
  | b :: bs => by
    have ih := decLE_lt bs
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    simp only [decLE, List.length_cons]
    rw [Nat.pow_succ]
    have h1 : 256 * decLE bs < 256 * 256 ^ bs.length := by omega
    omega

theorem decLE_inj : ∀ {k k' : Bytes}, k.length = k'.length → decLE k = decLE k' → k = k'
  | [], [], _, _ => rfl
  | b :: bs, b' :: bs', hlen, h => by
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hb' : b'.toNat < 256 := UInt8.toNat_lt b'
    have ih : decLE bs < 256 ^ bs.length := decLE_lt bs
    have ih' : decLE bs' < 256 ^ bs'.length := decLE_lt bs'
    have hlen' : bs.length = bs'.length := by simpa using hlen
    have hbb : b.toNat = b'.toNat := by
      have h2 : decLE (b :: bs) = decLE (b' :: bs') := h
      simp only [decLE] at h2
      omega
    have hbs : decLE bs = decLE bs' := by
      have h2 : decLE (b :: bs) = decLE (b' :: bs') := h
      simp only [decLE] at h2
      omega
    have hbb2 : b = b' := UInt8.toNat_inj.mp hbb
    rw [hbb2, decLE_inj hlen' hbs]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem readLE_spec {w : Nat} {bs : Bytes} {n : Nat} {r : Bytes}
    (h : readLE w bs = some (n, r)) :
    ∃ k : Bytes, bs = k ++ r ∧ k.length = w ∧ decLE k = n := by
  unfold readLE takeN at h
  by_cases hw : w ≤ bs.length
  · simp only [hw, if_true, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨bs.take w, by rw [← h2]; exact (List.take_append_drop w bs).symm,
      by rw [List.length_take]; omega, h1⟩
  · simp only [hw, if_false, Option.map_none] at h
    cases h

theorem takeN_spec {w : Nat} {bs k r : Bytes}
    (h : takeN w bs = some (k, r)) : bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  by_cases hw : w ≤ bs.length
  · simp only [hw, if_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    constructor
    · rw [← h2, ← h1]; exact (List.take_append_drop w bs).symm
    · rw [← h1, List.length_take]; omega
  · simp only [hw, if_false] at h; cases h

theorem readLE_canonical {w : Nat} {bs : Bytes} {n : Nat} {r : Bytes}
    (h : readLE w bs = some (n, r)) : bs = encLE w n ++ r ∧ n < 256 ^ w := by
  obtain ⟨k, hk_eq, hk_len, hk_dec⟩ := readLE_spec h
  have hlt : decLE k < 256 ^ w := by rw [← hk_len]; exact decLE_lt k
  have hn : n < 256 ^ w := by rw [← hk_dec]; exact hlt
  have hkk : k = encLE w n := by
    apply decLE_inj (k := k) (k' := encLE w n)
    · rw [encLE_length]; exact hk_len
    · rw [hk_dec, decLE_encLE, Nat.mod_eq_of_lt hn]
  exact ⟨by rw [hk_eq, hkk], hn⟩

theorem u8_ge_128 {b0 : UInt8} (h : ¬ b0 < 0x80) : 128 ≤ b0.toNat := by
  by_cases h2 : b0.toNat < 128
  · exfalso; apply h; exact_mod_cast h2
  · omega

theorem u8_pos {b0 : UInt8} (h : b0 ≠ 0) : 1 ≤ b0.toNat := by
  by_cases h0 : b0.toNat = 0
  · exfalso; apply h; exact UInt8.toNat_inj.mp (by simpa using h0)
  · omega

theorem decCompact_canonical {b : Bytes} {n : Nat} {r : Bytes}
    (h : decCompact b = some (n, r)) : b = encCompact n ++ r := by
  cases b with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    by_cases h0 : b0 < 0x80
    · have hd : decCompact (b0 :: r0) = some (b0.toNat, r0) := by simp [decCompact, h0]
      rw [hd] at h
      cases h
      have hb0 : b0.toNat < 128 := by exact_mod_cast h0
      have henc : encCompact b0.toNat = [b0] := by
        simp [encCompact, hb0, UInt8.ofNat_toNat]
      rw [henc]
      rfl
    · cases r0 with
      | nil => simp [decCompact, h0] at h
      | cons b1 r1 =>
        by_cases h1 : b1 < 0x80
        · by_cases h1ne : b1 = 0
          · simp [decCompact, h0, h1, h1ne] at h
          · have hd : decCompact (b0 :: b1 :: r1) =
                some (b0.toNat - 0x80 + 128 * b1.toNat, r1) := by
              simp [decCompact, h0, h1, h1ne]
            rw [hd] at h
            cases h
            have hb0a : 128 ≤ b0.toNat := u8_ge_128 h0
            have hb0b : b0.toNat < 256 := UInt8.toNat_lt b0
            have hb1a : 1 ≤ b1.toNat := u8_pos h1ne
            have hb1b : b1.toNat < 128 := by exact_mod_cast h1
            have hmod : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 = b0.toNat - 128 := by omega
            have hdiv : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by omega
            have henc : encCompact (b0.toNat - 0x80 + 128 * b1.toNat) = [b0, b1] := by
              simp only [encCompact,
                if_neg (show ¬ (b0.toNat - 0x80 + 128 * b1.toNat) < 0x80 by omega),
                if_pos (show (b0.toNat - 0x80 + 128 * b1.toNat) < 0x4000 by omega)]
              rw [hmod, hdiv]
              have e1 : b0.toNat - 128 + 128 = b0.toNat := by omega
              rw [e1, UInt8.ofNat_toNat, UInt8.ofNat_toNat]
            rw [henc]
            rfl
        · cases r1 with
          | nil => simp [decCompact, h0, h1] at h
          | cons b2 r2 =>
            by_cases h2 : (b2 = 0 ∨ b2 > 3)
            · simp [decCompact, h0, h1, h2] at h
            · have hd : decCompact (b0 :: b1 :: b2 :: r2) =
                  some (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat, r2) := by
                simp [decCompact, h0, h1, h2]
              rw [hd] at h
              cases h
              have hb0a : 128 ≤ b0.toNat := u8_ge_128 h0
              have hb0b : b0.toNat < 256 := UInt8.toNat_lt b0
              have hb1a : 128 ≤ b1.toNat := u8_ge_128 h1
              have hb1b : b1.toNat < 256 := UInt8.toNat_lt b1
              obtain ⟨h20, h23⟩ := not_or.mp h2
              have hb2a : 1 ≤ b2.toNat := u8_pos h20
              have hb2b : b2.toNat ≤ 3 := by
                by_cases h3 : b2.toNat ≤ 3
                · exact h3
                · exfalso; apply h23
                  exact_mod_cast (show 3 < b2.toNat by omega)
              have hmod : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128
                  = b0.toNat - 128 := by omega
              have hdiv1 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128
                  = b1.toNat - 128 := by omega
              have hdiv2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384
                  = b2.toNat := by omega
              have henc : encCompact (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat)
                  = [b0, b1, b2] := by
                simp only [encCompact,
                  if_neg (show ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) < 0x80 by omega),
                  if_neg (show ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) < 0x4000 by omega)]
                rw [hmod, hdiv1, hdiv2]
                have e1 : b0.toNat - 128 + 128 = b0.toNat := by omega
                have e2 : b1.toNat - 128 + 128 = b1.toNat := by omega
                rw [e1, e2, UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat]
              rw [henc]
              rfl

theorem opt_step {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : (o >>= f) = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

theorem readKeys_spec : ∀ (n : Nat) (r r' : Bytes) (keys : List Pubkey),
    readKeys n r = some (keys, r') →
    r = keys.flatten ++ r' ∧ keys.length = n ∧ ∀ k ∈ keys, k.length = 32 := by
  intro n
  induction n with
  | zero =>
    intro r r' keys h
    cases h
    exact ⟨rfl, rfl, fun k hk => by cases hk⟩
  | succ n ih =>
    intro r r' keys h
    unfold readKeys at h
    obtain ⟨⟨k, r1⟩, h1, h2⟩ := opt_step h
    obtain ⟨⟨ks, r2⟩, h3, h4⟩ := opt_step h2
    cases h4
    obtain ⟨e1, e2⟩ := takeN_spec h1
    obtain ⟨e3, e4, e5⟩ := ih r1 r' ks h3
    refine ⟨?_, by simp [e4], ?_⟩
    · rw [e1, e3]; simp [List.flatten_cons, List.append_assoc]
    · intro k hk
      cases hk with
      | head => exact e2
      | tail _ hkm => exact e5 k hkm

def encIx (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

theorem map_ofNat_toNat : ∀ (l : List UInt8), (l.map UInt8.toNat).map UInt8.ofNat = l
  | [] => rfl
  | a :: t => by
    simp only [List.map_cons, map_ofNat_toNat t]
    rw [UInt8.ofNat_toNat]

theorem readIx_spec {r r' : Bytes} {ix : CIx}
    (h : readIx r = some (ix, r')) : r = encIx ix ++ r' := by
  unfold readIx at h
  obtain ⟨⟨p, r1⟩, h1, h⟩ := opt_step h
  obtain ⟨⟨na, r2⟩, h2, h⟩ := opt_step h
  obtain ⟨⟨as, r3⟩, h3, h⟩ := opt_step h
  obtain ⟨⟨nd, r4⟩, h4, h⟩ := opt_step h
  obtain ⟨⟨d, r5⟩, h5, h6⟩ := opt_step h
  cases h6
  obtain ⟨e1, -⟩ := readLE_canonical h1
  have e2 := decCompact_canonical h2
  obtain ⟨e3, e3l⟩ := takeN_spec h3
  have e4 := decCompact_canonical h4
  obtain ⟨e5, e5l⟩ := takeN_spec h5
  show r = encIx { progIdx := p, accts := as.map UInt8.toNat, data := d } ++ r'
  unfold encIx
  dsimp only
  rw [e1, e2, e3, e4, e5]
  have hlen1 : (as.map UInt8.toNat).length = na := by rw [List.length_map]; exact e3l
  rw [hlen1, map_ofNat_toNat, e5l]
  simp only [List.append_assoc]

theorem readIxs_spec : ∀ (n : Nat) (r r' : Bytes) (ixs : List CIx),
    readIxs n r = some (ixs, r') →
    r = (ixs.map encIx).flatten ++ r' ∧ ixs.length = n := by
  intro n
  induction n with
  | zero =>
    intro r r' ixs h
    cases h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro r r' ixs h
    unfold readIxs at h
    obtain ⟨⟨ix, r1⟩, h1, h2⟩ := opt_step h
    obtain ⟨⟨ixs, r2⟩, h3, h4⟩ := opt_step h2
    cases h4
    have e1 := readIx_spec h1
    obtain ⟨e3, e4⟩ := ih r1 r' ixs h3
    refine ⟨?_, by simp [e4]⟩
    rw [e1, e3]
    simp [List.map_cons, List.flatten_cons, List.append_assoc]

theorem decodeBody_spec {r : Bytes} {hdr : Header} {keys : List Pubkey} {bh : Bytes}
    {ixs : List CIx} {r' : Bytes}
    (h : decodeBody r = some (hdr, keys, bh, ixs, r')) :
    r = encLE 1 hdr.numSig ++ encLE 1 hdr.numROSigned ++ encLE 1 hdr.numROUnsigned ++
        encCompact keys.length ++ keys.flatten ++ bh ++
        encCompact ixs.length ++ (ixs.map encIx).flatten ++ r' ∧ bh.length = 32 := by
  unfold decodeBody at h
  obtain ⟨⟨s, r1⟩, h1, h⟩ := opt_step h
  obtain ⟨⟨ros, r2⟩, h2, h⟩ := opt_step h
  obtain ⟨⟨rou, r3⟩, h3, h⟩ := opt_step h
  obtain ⟨⟨nk, r4⟩, h4, h⟩ := opt_step h
  obtain ⟨⟨keys5, r5⟩, h5, h⟩ := opt_step h
  obtain ⟨⟨bh6, r6⟩, h6, h⟩ := opt_step h
  obtain ⟨⟨ni, r7⟩, h7, h⟩ := opt_step h
  obtain ⟨⟨ixs8, r8⟩, h8, h9⟩ := opt_step h
  cases h9
  obtain ⟨e1, -⟩ := readLE_canonical h1
  obtain ⟨e2, -⟩ := readLE_canonical h2
  obtain ⟨e3, -⟩ := readLE_canonical h3
  have e4 := decCompact_canonical h4
  obtain ⟨e5, e5l, -⟩ := readKeys_spec nk r4 r5 keys h5
  obtain ⟨e6, e6l⟩ := takeN_spec h6
  have e7 := decCompact_canonical h7
  obtain ⟨e8, e8l⟩ := readIxs_spec ni r7 r' ixs h8
  refine ⟨?_, e6l⟩
  dsimp only
  rw [e1, e2, e3, e4, e5, e6, e7, e8, ← e5l, ← e8l]
  simp only [List.append_assoc]

theorem lookupsTail_spec {r : Bytes} (h : lookupsTail r = .ok ()) :
    decCompact r = some (0, []) := by
  unfold lookupsTail at h
  cases hdc : decCompact r with
  | none => rw [hdc] at h; cases h
  | some p =>
    obtain ⟨k, rest⟩ := p
    cases k with
    | zero =>
      cases rest with
      | nil => rfl
      | cons a t => rw [hdc] at h; cases h
    | succ k => rw [hdc] at h; cases h

def bodyBytes (m : Msg) : Bytes :=
  encLE 1 m.header.numSig ++ encLE 1 m.header.numROSigned ++ encLE 1 m.header.numROUnsigned ++
    encCompact m.keys.length ++ m.keys.flatten ++ m.blockhash ++
    encCompact m.ixs.length ++ (m.ixs.map encIx).flatten

theorem decodeMessage_spec {r : Bytes} {m : Msg} (h : decodeMessage r = .ok m) :
    r = (if m.versioned then [0x80] ++ bodyBytes m ++ [0] else bodyBytes m) ∧
    m.blockhash.length = 32 := by
  cases r with
  | nil =>
    have hv : decodeMessage [] = .error Reason.malformed := rfl
    rw [hv] at h; cases h
  | cons b0 r0 =>
    by_cases hb0 : b0 < 0x80
    · cases hdb : decodeBody (b0 :: r0) with
      | none =>
        have hv : decodeMessage (b0 :: r0) = .error Reason.malformed := by
          simp [decodeMessage, hb0, hdb, need]
          rfl
        rw [hv] at h; cases h
      | some p =>
        obtain ⟨hdr, keys, bh, ixs, rt⟩ := p
        by_cases hrt : rt = []
        · have hv : decodeMessage (b0 :: r0) =
              .ok { versioned := false, header := hdr, keys := keys, blockhash := bh, ixs := ixs } := by
            simp [decodeMessage, hb0, hdb, need, hrt]
            rfl
          rw [hv] at h; cases h
          obtain ⟨eb, ebh⟩ := decodeBody_spec hdb
          refine ⟨?_, ebh⟩
          show b0 :: r0 = bodyBytes { versioned := false, header := hdr, keys := keys, blockhash := bh, ixs := ixs }
          unfold bodyBytes
          dsimp only
          rw [hrt, List.append_nil] at eb
          exact eb
        · have hv : decodeMessage (b0 :: r0) = .error Reason.malformed := by
            simp [decodeMessage, hb0, hdb, need, hrt]
            show (if rt = [] then Except.ok ({ versioned := false, header := hdr, keys := keys, blockhash := bh, ixs := ixs } : Msg) else Except.error Reason.malformed) = Except.error Reason.malformed
            rw [if_neg hrt]
          rw [hv] at h; cases h
    · by_cases hb0e : b0 = 0x80
      · cases hdb : decodeBody r0 with
        | none =>
          have hv : decodeMessage (b0 :: r0) = .error Reason.malformed := by
            simp [decodeMessage, hb0, hb0e, hdb, need]
            rfl
          rw [hv] at h; cases h
        | some p =>
          obtain ⟨hdr, keys, bh, ixs, rt⟩ := p
          cases hlt : lookupsTail rt with
          | error e =>
            have hv : decodeMessage (b0 :: r0) = .error e := by
              simp [decodeMessage, hb0, hb0e, hdb, need]
              show (fun a => ({ versioned := true, header := hdr, keys := keys, blockhash := bh, ixs := ixs } : Msg)) <$> lookupsTail rt = .error e
              simp [hlt]
              rfl
            rw [hv] at h; cases h
          | ok u =>
            have hv : decodeMessage (b0 :: r0) =
                .ok { versioned := true, header := hdr, keys := keys, blockhash := bh, ixs := ixs } := by
              simp [decodeMessage, hb0, hb0e, hdb, need]
              show (fun a => ({ versioned := true, header := hdr, keys := keys, blockhash := bh, ixs := ixs } : Msg)) <$> lookupsTail rt =
                .ok { versioned := true, header := hdr, keys := keys, blockhash := bh, ixs := ixs }
              simp [hlt]
              rfl
            rw [hv] at h; cases h
            obtain ⟨eb, ebh⟩ := decodeBody_spec hdb
            have hrt : rt = [0] := by
              have hdc := lookupsTail_spec hlt
              have hcan := decCompact_canonical hdc
              simpa [encCompact] using hcan
            refine ⟨?_, ebh⟩
            show b0 :: r0 = [0x80] ++ bodyBytes { versioned := true, header := hdr, keys := keys, blockhash := bh, ixs := ixs } ++ [0]
            rw [hb0e]
            unfold bodyBytes
            dsimp only
            rw [hrt] at eb
            rw [eb]
            simp only [List.append_assoc]
            rfl
      · have hv : decodeMessage (b0 :: r0) = .error Reason.unsupportedVersion := by
          simp [decodeMessage, hb0, hb0e]
          rfl
        rw [hv] at h; cases h

theorem need_spec {α : Type} {o : Option α} {x : α} (h : need o = .ok x) : o = some x := by
  cases o with
  | none => cases h
  | some a => cases h; rfl

theorem exc_step {α β : Type} {e : Except Reason α} {f : α → Except Reason β} {y : β}
    (h : (e >>= f) = .ok y) : ∃ x, e = .ok x ∧ f x = .ok y := by
  cases e with
  | error r => cases h
  | ok x => exact ⟨x, rfl, h⟩

theorem decodeTx_spec {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ (ns : Nat) (sigs body : Bytes),
      decCompact b = some (ns, sigs ++ body) ∧ sigs.length = 64 * ns ∧
      decodeMessage body = .ok m ∧ ns = m.header.numSig := by
  unfold decodeTx at h
  cases hdc : decCompact b with
  | none =>
    rw [hdc] at h
    cases h
  | some p =>
    obtain ⟨ns, r1⟩ := p
    rw [hdc] at h
    change (Except.ok (ns, r1)) >>= (fun (q : Nat × Bytes) =>
      (need (takeN (64 * q.1) q.2)) >>= (fun (p : Bytes × Bytes) =>
        decodeMessage p.2 >>= (fun (m : Msg) =>
          if q.1 ≠ m.header.numSig then Except.error Reason.signatureCount else Except.ok m))) =
      Except.ok m at h
    obtain ⟨q, hq, h2⟩ := exc_step h
    cases hq
    dsimp only at h2
    obtain ⟨p, hp, h3⟩ := exc_step h2
    have htk : takeN (64 * ns) r1 = some p := need_spec hp
    obtain ⟨sigs, body⟩ := p
    dsimp only at h3
    obtain ⟨m0, hdm, h4⟩ := exc_step h3
    by_cases hns : ns = m0.header.numSig
    · rw [if_neg (fun hne => hne hns)] at h4
      cases h4
      obtain ⟨e1, e2⟩ := takeN_spec htk
      exact ⟨ns, sigs, body, by rw [e1], e2, hdm, hns⟩
    · rw [if_pos hns] at h4
      cases h4

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨ns, sigs, body1, hdc, hlen, hdm, hns⟩ := decodeTx_spec h
  obtain ⟨ns', sigs', body2, hdc', hlen', hdm', hns'⟩ := decodeTx_spec h'
  obtain ⟨eb, -⟩ := decodeMessage_spec hdm
  obtain ⟨eb', -⟩ := decodeMessage_spec hdm'
  have hb : b = encCompact ns ++ sigs ++ body1 := by
    have hcan := decCompact_canonical hdc
    rwa [← List.append_assoc] at hcan
  have hb' : b' = encCompact ns' ++ sigs' ++ body2 := by
    have hcan := decCompact_canonical hdc'
    rwa [← List.append_assoc] at hcan
  have hbody : body2 = body1 := eb'.trans eb.symm
  refine ⟨sigs, sigs', body1, ?_, ?_, ?_, ?_⟩
  · rw [← hns]; exact hlen
  · rw [← hns']; exact hlen'
  · rw [hb, hns]
  · rw [hb', hns', hbody]
