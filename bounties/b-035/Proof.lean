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

theorem done_spec {α : Type} {a b : α} {r : Bytes} (h : done a r = some b) :
    r = [] ∧ a = b := by
  unfold done at h
  by_cases hr : r = []
  · simp only [hr, if_true, Option.some.injEq] at h
    exact ⟨hr, h⟩
  · simp only [hr, if_false] at h
    cases h

/-- From a successful `readLE w` + `done`, extract the canonical byte block. -/
theorem readLE_done {w : Nat} {r r' : Bytes} {n : Nat} {op : Op} {f : Nat → Op}
    (hread : readLE w r = some (n, r')) (hdone : done (f n) r' = some op) :
    ∃ k : Bytes, r = k ∧ k.length = w ∧ decLE k = n ∧ op = f n ∧ n < 256 ^ w := by
  obtain ⟨hr', hop⟩ := done_spec hdone
  obtain ⟨k, hk_eq, hk_len, hk_dec⟩ := readLE_spec hread
  refine ⟨k, ?_, hk_len, hk_dec, hop.symm, ?_⟩
  · rw [hr'] at hk_eq; simpa using hk_eq
  · rw [← hk_dec, ← hk_len]; exact decLE_lt k

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  have h256_8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  have h256_4 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  have h256_1 : (256 : Nat) ^ 1 = 2 ^ 8 := by decide
  cases k with
  | system =>
    have h2 : decodeSystem d = some op := h
    cases d with
    | nil => simp [decodeSystem] at h2
    | cons b0 r0 =>
      by_cases hb0 : b0 = 2
      · rw [hb0] at h2
        cases r0 with
        | nil => simp [decodeSystem] at h2
        | cons b1 r1 =>
          by_cases hb1 : b1 = 0
          · rw [hb1] at h2
            cases r1 with
            | nil => simp [decodeSystem] at h2
            | cons b2 r2 =>
              by_cases hb2 : b2 = 0
              · rw [hb2] at h2
                cases r2 with
                | nil => simp [decodeSystem] at h2
                | cons b3 r3 =>
                  by_cases hb3 : b3 = 0
                  · rw [hb3] at h2
                    cases hread : readLE 8 r3 with
                    | none => simp [decodeSystem, hread] at h2
                    | some nr =>
                      obtain ⟨n, r'⟩ := nr
                      simp [decodeSystem, hread] at h2
                      obtain ⟨k, hr3, hk_len, hk_dec, hop, hn⟩ := readLE_done hread h2
                      have hk : k = encLE 8 n := decLE_inj (by rw [hk_len, encLE_length]) (by rw [hk_dec, decLE_encLE, Nat.mod_eq_of_lt hn])
                      subst hop
                      refine ⟨rfl, ?_, ?_⟩
                      · show n < 2 ^ 64; omega
                      · rw [hb0, hb1, hb2, hb3]
                        show ([2, 0, 0, 0] ++ encLE 8 n) = 2 :: 0 :: 0 :: 0 :: r3
                        rw [← hk, hr3]
                        rfl
                  · simp [decodeSystem, hb3] at h2
              · simp [decodeSystem, hb2] at h2
          · simp [decodeSystem, hb1] at h2
      · simp [decodeSystem, hb0] at h2
  | memo =>
    have h3 : decodeOp .memo d = some op := h
    simp only [decodeOp, Option.some.injEq] at h3
    have h2 : op = .memo d := h3.symm
    subst h2
    exact ⟨rfl, trivial, rfl⟩
  | ata =>
    have h2 : decodeAta d = some op := h
    cases d with
    | nil => simp [decodeAta] at h2
    | cons b r =>
      by_cases hb : b = 1
      · rw [hb] at h2
        cases r with
        | nil =>
          have hop : op = .ataCreateIdempotent := (Option.some.inj h2).symm
          subst hop
          rw [hb]
          exact ⟨rfl, trivial, rfl⟩
        | cons b2 r2 => simp [decodeAta] at h2
      · simp [decodeAta, hb] at h2
  | token =>
    have h2 : decodeToken d = some op := h
    cases d with
    | nil => simp [decodeToken] at h2
    | cons b r =>
      by_cases hb3 : b = 3
      · rw [hb3] at h2
        cases hread : readLE 8 r with
        | none => simp [decodeToken, hread] at h2
        | some nr =>
          obtain ⟨a, r1⟩ := nr
          simp [decodeToken, hread] at h2
          obtain ⟨k, hr, hk_len, hk_dec, hop, ha⟩ := readLE_done hread h2
          have hk : k = encLE 8 a := decLE_inj (by rw [hk_len, encLE_length]) (by rw [hk_dec, decLE_encLE, Nat.mod_eq_of_lt ha])
          subst hop
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64; omega
          · rw [hb3]; show (3 :: encLE 8 a) = 3 :: r; rw [← hk, ← hr]
      · by_cases hb12 : b = 12
        · rw [hb12] at h2
          cases hread : readLE 8 r with
          | none => simp [decodeToken, hread] at h2
          | some nr =>
            obtain ⟨a, r1⟩ := nr
            cases hread2 : readLE 1 r1 with
            | none => simp [decodeToken, hread, hread2] at h2
            | some nr2 =>
              obtain ⟨dd, r2⟩ := nr2
              simp [decodeToken, hread, hread2] at h2
              obtain ⟨hr2, hop⟩ := done_spec h2
              obtain ⟨k8, hr_eq, hk8_len, hk8_dec⟩ := readLE_spec hread
              obtain ⟨k1, hr1_eq, hk1_len, hk1_dec⟩ := readLE_spec hread2
              have ha : a < 256 ^ 8 := hk8_dec ▸ (hk8_len ▸ decLE_lt k8)
              have hd : dd < 256 ^ 1 := hk1_dec ▸ (hk1_len ▸ decLE_lt k1)
              have hk8 : k8 = encLE 8 a := decLE_inj (by rw [hk8_len, encLE_length]) (by rw [hk8_dec, decLE_encLE, Nat.mod_eq_of_lt ha])
              have hk1 : k1 = encLE 1 dd := decLE_inj (by rw [hk1_len, encLE_length]) (by rw [hk1_dec, decLE_encLE, Nat.mod_eq_of_lt hd])
              have hr : r = encLE 8 a ++ encLE 1 dd := by
                rw [hr_eq, hr1_eq, hr2, List.append_nil, hk8, hk1]
              subst hop
              refine ⟨rfl, ?_, ?_⟩
              · show a < 2 ^ 64 ∧ dd < 2 ^ 8; constructor <;> omega
              · rw [hb12]; show (12 :: (encLE 8 a ++ encLE 1 dd)) = 12 :: r; rw [hr]
        · by_cases hb4 : b = 4
          · rw [hb4] at h2
            cases hread : readLE 8 r with
            | none => simp [decodeToken, hread] at h2
            | some nr =>
              obtain ⟨a, r1⟩ := nr
              simp [decodeToken, hread] at h2
              obtain ⟨k, hr, hk_len, hk_dec, hop, ha⟩ := readLE_done hread h2
              have hk : k = encLE 8 a := decLE_inj (by rw [hk_len, encLE_length]) (by rw [hk_dec, decLE_encLE, Nat.mod_eq_of_lt ha])
              subst hop
              refine ⟨rfl, ?_, ?_⟩
              · show a < 2 ^ 64; omega
              · rw [hb4]; show (4 :: encLE 8 a) = 4 :: r; rw [← hk, ← hr]
          · by_cases hb13 : b = 13
            · rw [hb13] at h2
              cases hread : readLE 8 r with
              | none => simp [decodeToken, hread] at h2
              | some nr =>
                obtain ⟨a, r1⟩ := nr
                cases hread2 : readLE 1 r1 with
                | none => simp [decodeToken, hread, hread2] at h2
                | some nr2 =>
                  obtain ⟨dd, r2⟩ := nr2
                  simp [decodeToken, hread, hread2] at h2
                  obtain ⟨hr2, hop⟩ := done_spec h2
                  obtain ⟨k8, hr_eq, hk8_len, hk8_dec⟩ := readLE_spec hread
                  obtain ⟨k1, hr1_eq, hk1_len, hk1_dec⟩ := readLE_spec hread2
                  have ha : a < 256 ^ 8 := hk8_dec ▸ (hk8_len ▸ decLE_lt k8)
                  have hd : dd < 256 ^ 1 := hk1_dec ▸ (hk1_len ▸ decLE_lt k1)
                  have hk8 : k8 = encLE 8 a := decLE_inj (by rw [hk8_len, encLE_length]) (by rw [hk8_dec, decLE_encLE, Nat.mod_eq_of_lt ha])
                  have hk1 : k1 = encLE 1 dd := decLE_inj (by rw [hk1_len, encLE_length]) (by rw [hk1_dec, decLE_encLE, Nat.mod_eq_of_lt hd])
                  have hr : r = encLE 8 a ++ encLE 1 dd := by
                    rw [hr_eq, hr1_eq, hr2, List.append_nil, hk8, hk1]
                  subst hop
                  refine ⟨rfl, ?_, ?_⟩
                  · show a < 2 ^ 64 ∧ dd < 2 ^ 8; constructor <;> omega
                  · rw [hb13]; show (13 :: (encLE 8 a ++ encLE 1 dd)) = 13 :: r; rw [hr]
            · by_cases hb6 : b = 6
              · rw [hb6] at h2
                cases hread : readLE 1 r with
                | none => simp [decodeToken, hread] at h2
                | some nr =>
                  obtain ⟨t, r1⟩ := nr
                  cases hkey : decodeOptKey r1 with
                  | none => simp [decodeToken, hread, hkey] at h2
                  | some nr2 =>
                    obtain ⟨kopt, r2⟩ := nr2
                    simp [decodeToken, hread, hkey] at h2
                    obtain ⟨hr2, hop⟩ := done_spec h2
                    obtain ⟨k1, hr_eq, hk1_len, hk1_dec⟩ := readLE_spec hread
                    have ht : t < 256 ^ 1 := hk1_dec ▸ (hk1_len ▸ decLE_lt k1)
                    have hk1 : k1 = encLE 1 t := decLE_inj (by rw [hk1_len, encLE_length]) (by rw [hk1_dec, decLE_encLE, Nat.mod_eq_of_lt ht])
                    cases r1 with
                    | nil => simp [decodeOptKey] at hkey
                    | cons b1 r1x =>
                      by_cases hb1 : b1 = 0
                      · rw [hb1] at hkey
                        simp only [decodeOptKey, Option.some.injEq, Prod.mk.injEq] at hkey
                        obtain ⟨hkopt, hr2x⟩ := hkey
                        have hr1x : r1x = [] := by rw [hr2x, hr2]
                        subst hop
                        rw [hkopt.symm]
                        refine ⟨rfl, ?_, ?_⟩
                        · show t < 2 ^ 8 ∧ ∀ key, (none : Option Pubkey) = some key → key.length = 32
                          refine ⟨by omega, fun key hk => by cases hk⟩
                        · rw [hb6]
                          show (6 :: (encLE 1 t ++ [0])) = 6 :: r
                          have hr : r = encLE 1 t ++ [0] := by rw [hr_eq, hb1, hr1x, ← hk1]
                          rw [hr]
                      · by_cases hb1b : b1 = 1
                        · rw [hb1b] at hkey
                          cases htake : takeN 32 r1x with
                          | none => simp [decodeOptKey, htake] at hkey
                          | some nr3 =>
                            obtain ⟨key, r2x⟩ := nr3
                            simp only [decodeOptKey, htake, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
                            obtain ⟨hkopt, hr2x⟩ := hkey
                            have hr2x2 : r2x = [] := by rw [hr2x, hr2]
                            obtain ⟨hr1x_eq, hkey_len⟩ := takeN_spec htake
                            subst hop
                            rw [hkopt.symm]
                            refine ⟨rfl, ?_, ?_⟩
                            · show t < 2 ^ 8 ∧ ∀ key2, (some key) = some key2 → key2.length = 32
                              refine ⟨by omega, fun key2 hk => by
                                have hkk : key2 = key := (Option.some.inj hk).symm
                                rw [hkk]; exact hkey_len⟩
                            · rw [hb6]
                              show (6 :: (encLE 1 t ++ (1 :: key))) = 6 :: r
                              have hr : r = encLE 1 t ++ (1 :: key) := by
                                rw [hr_eq, hb1b, hr1x_eq, hr2x2, List.append_nil, ← hk1]
                              rw [hr]
                        · simp [decodeOptKey, hb1, hb1b] at hkey
              · by_cases hb9 : b = 9
                · rw [hb9] at h2
                  simp [decodeToken] at h2
                  obtain ⟨hr, hop⟩ := done_spec h2
                  subst hop
                  refine ⟨rfl, trivial, ?_⟩
                  · show ([9] : Bytes) = b :: r; rw [hb9, hr]
                · by_cases hb8 : b = 8
                  · rw [hb8] at h2
                    cases hread : readLE 8 r with
                    | none => simp [decodeToken, hread] at h2
                    | some nr =>
                      obtain ⟨a, r1⟩ := nr
                      simp [decodeToken, hread] at h2
                      obtain ⟨k, hr, hk_len, hk_dec, hop, ha⟩ := readLE_done hread h2
                      have hk : k = encLE 8 a := decLE_inj (by rw [hk_len, encLE_length]) (by rw [hk_dec, decLE_encLE, Nat.mod_eq_of_lt ha])
                      subst hop
                      refine ⟨rfl, ?_, ?_⟩
                      · show a < 2 ^ 64; omega
                      · rw [hb8]; show (8 :: encLE 8 a) = 8 :: r; rw [← hk, ← hr]
                  · by_cases hb15 : b = 15
                    · rw [hb15] at h2
                      cases hread : readLE 8 r with
                      | none => simp [decodeToken, hread] at h2
                      | some nr =>
                        obtain ⟨a, r1⟩ := nr
                        cases hread2 : readLE 1 r1 with
                        | none => simp [decodeToken, hread, hread2] at h2
                        | some nr2 =>
                          obtain ⟨dd, r2⟩ := nr2
                          simp [decodeToken, hread, hread2] at h2
                          obtain ⟨hr2, hop⟩ := done_spec h2
                          obtain ⟨k8, hr_eq, hk8_len, hk8_dec⟩ := readLE_spec hread
                          obtain ⟨k1, hr1_eq, hk1_len, hk1_dec⟩ := readLE_spec hread2
                          have ha : a < 256 ^ 8 := hk8_dec ▸ (hk8_len ▸ decLE_lt k8)
                          have hd : dd < 256 ^ 1 := hk1_dec ▸ (hk1_len ▸ decLE_lt k1)
                          have hk8 : k8 = encLE 8 a := decLE_inj (by rw [hk8_len, encLE_length]) (by rw [hk8_dec, decLE_encLE, Nat.mod_eq_of_lt ha])
                          have hk1 : k1 = encLE 1 dd := decLE_inj (by rw [hk1_len, encLE_length]) (by rw [hk1_dec, decLE_encLE, Nat.mod_eq_of_lt hd])
                          have hr : r = encLE 8 a ++ encLE 1 dd := by
                            rw [hr_eq, hr1_eq, hr2, List.append_nil, hk8, hk1]
                          subst hop
                          refine ⟨rfl, ?_, ?_⟩
                          · show a < 2 ^ 64 ∧ dd < 2 ^ 8; constructor <;> omega
                          · rw [hb15]; show (15 :: (encLE 8 a ++ encLE 1 dd)) = 15 :: r; rw [hr]
                    · simp [decodeToken, hb3, hb12, hb4, hb13, hb6, hb9, hb8, hb15] at h2
  | computeBudget =>
    have h2 : decodeComputeBudget d = some op := h
    cases d with
    | nil => simp [decodeComputeBudget] at h2
    | cons b r =>
      by_cases hb : b = 2
      · rw [hb] at h2
        cases hread : readLE 4 r with
        | none => simp [decodeComputeBudget, hread] at h2
        | some nr =>
          obtain ⟨u, r1⟩ := nr
          simp [decodeComputeBudget, hread] at h2
          obtain ⟨k, hr, hk_len, hk_dec, hop, hu⟩ := readLE_done hread h2
          have hk : k = encLE 4 u := decLE_inj (by rw [hk_len, encLE_length]) (by rw [hk_dec, decLE_encLE, Nat.mod_eq_of_lt hu])
          subst hop
          refine ⟨rfl, ?_, ?_⟩
          · show u < 2 ^ 32; omega
          · rw [hb]; show (2 :: encLE 4 u) = 2 :: r; rw [← hk, ← hr]
      · by_cases hb3 : b = 3
        · rw [hb3] at h2
          cases hread : readLE 8 r with
          | none => simp [decodeComputeBudget, hread] at h2
          | some nr =>
            obtain ⟨a, r1⟩ := nr
            simp [decodeComputeBudget, hread] at h2
            obtain ⟨k, hr, hk_len, hk_dec, hop, ha⟩ := readLE_done hread h2
            have hk : k = encLE 8 a := decLE_inj (by rw [hk_len, encLE_length]) (by rw [hk_dec, decLE_encLE, Nat.mod_eq_of_lt ha])
            subst hop
            refine ⟨rfl, ?_, ?_⟩
            · show a < 2 ^ 64; omega
            · rw [hb3]; show (3 :: encLE 8 a) = 3 :: r; rw [← hk, ← hr]
        · simp [decodeComputeBudget, hb, hb3] at h2
  | escrow =>
    cases hesc : decodeEsc d with
    | none => simp only [decodeOp, hesc, Option.map_none] at h; cases h
    | some e =>
      simp only [decodeOp, hesc, Option.map_some, Option.some.injEq] at h
      subst h
      cases d with
      | nil => simp [decodeEsc] at hesc
      | cons b r =>
        by_cases hb0 : b = 0
        · rw [hb0] at hesc
          cases htake : takeN 284 r with
          | none => simp [decodeEsc, htake] at hesc
          | some nr =>
            obtain ⟨a, r1⟩ := nr
            simp [decodeEsc, htake] at hesc
            obtain ⟨hr1, he⟩ := done_spec hesc
            obtain ⟨hr_eq, ha_len⟩ := takeN_spec htake
            rw [← he]
            refine ⟨rfl, ?_, ?_⟩
            · show a.length = 284; exact ha_len
            · rw [hb0]; show (0 :: a) = 0 :: r; rw [hr_eq, hr1, List.append_nil]
        · by_cases hb1 : b = 1
          · rw [hb1] at hesc
            cases htake : takeN 32 r with
            | none => simp [decodeEsc, htake] at hesc
            | some nr =>
              obtain ⟨a, r1⟩ := nr
              simp [decodeEsc, htake] at hesc
              obtain ⟨hr1, he⟩ := done_spec hesc
              obtain ⟨hr_eq, ha_len⟩ := takeN_spec htake
              rw [← he]
              refine ⟨rfl, ?_, ?_⟩
              · show a.length = 32; exact ha_len
              · rw [hb1]; show (1 :: a) = 1 :: r; rw [hr_eq, hr1, List.append_nil]
          · by_cases hb2 : b = 2
            · rw [hb2] at hesc
              cases htake1 : takeN 32 r with
              | none => simp [decodeEsc, htake1] at hesc
              | some nr1 =>
                obtain ⟨ph, r1⟩ := nr1
                cases htake2 : takeN 32 r1 with
                | none => simp [decodeEsc, htake1, htake2] at hesc
                | some nr2 =>
                  obtain ⟨pay, r2⟩ := nr2
                  cases htake3 : takeN 32 r2 with
                  | none => simp [decodeEsc, htake1, htake2, htake3] at hesc
                  | some nr3 =>
                    obtain ⟨salt, r3⟩ := nr3
                    cases hread : readLE 4 r3 with
                    | none => simp [decodeEsc, htake1, htake2, htake3, hread] at hesc
                    | some nr4 =>
                      obtain ⟨n, r4⟩ := nr4
                      cases htake4 : takeN n r4 with
                      | none => simp [decodeEsc, htake1, htake2, htake3, hread, htake4] at hesc
                      | some nr5 =>
                        obtain ⟨proof, r5⟩ := nr5
                        cases htake5 : takeN 105 r5 with
                        | none => simp [decodeEsc, htake1, htake2, htake3, hread, htake4, htake5] at hesc
                        | some nr6 =>
                          obtain ⟨pv, r6⟩ := nr6
                          simp [decodeEsc, htake1, htake2, htake3, hread, htake4, htake5] at hesc
                          obtain ⟨hr6, he⟩ := done_spec hesc
                          obtain ⟨hph_eq, hph_len⟩ := takeN_spec htake1
                          obtain ⟨hpay_eq, hpay_len⟩ := takeN_spec htake2
                          obtain ⟨hsalt_eq, hsalt_len⟩ := takeN_spec htake3
                          obtain ⟨k4, hr3_eq, hk4_len, hk4_dec⟩ := readLE_spec hread
                          obtain ⟨hproof_eq, hproof_len⟩ := takeN_spec htake4
                          obtain ⟨hpv_eq, hpv_len⟩ := takeN_spec htake5
                          have hn : n < 256 ^ 4 := hk4_dec ▸ (hk4_len ▸ decLE_lt k4)
                          have hk4 : k4 = encLE 4 n := decLE_inj (by rw [hk4_len, encLE_length]) (by rw [hk4_dec, decLE_encLE, Nat.mod_eq_of_lt hn])
                          have hr : r = ph ++ (pay ++ (salt ++ (encLE 4 proof.length ++ (proof ++ pv)))) := by
                            rw [hph_eq, hpay_eq, hsalt_eq, hr3_eq, hproof_eq, hpv_eq, hr6, List.append_nil, hk4, hproof_len]
                          rw [← he]
                          refine ⟨rfl, ?_, ?_⟩
                          · show ph.length = 32 ∧ pay.length = 32 ∧ salt.length = 32 ∧ proof.length < 2 ^ 32 ∧ pv.length = 105
                            exact ⟨hph_len, hpay_len, hsalt_len, by omega, hpv_len⟩
                          · rw [hb2]
                            show (2 :: (ph ++ (pay ++ (salt ++ (encLE 4 proof.length ++ (proof ++ pv)))))) = 2 :: r
                            rw [hr]
            · by_cases hb5 : b = 5
              · rw [hb5] at hesc
                cases htake : takeN 32 r with
                | none => simp [decodeEsc, htake] at hesc
                | some nr =>
                  obtain ⟨a, r1⟩ := nr
                  simp [decodeEsc, htake] at hesc
                  obtain ⟨hr1, he⟩ := done_spec hesc
                  obtain ⟨hr_eq, ha_len⟩ := takeN_spec htake
                  rw [← he]
                  refine ⟨rfl, ?_, ?_⟩
                  · show a.length = 32; exact ha_len
                  · rw [hb5]; show (5 :: a) = 5 :: r; rw [hr_eq, hr1, List.append_nil]
              · by_cases hb3 : b = 3
                · rw [hb3] at hesc
                  cases r with
                  | nil =>
                    have he : EscOp.withdraw = e := by
                      have h3 : decodeEsc [3] = some e := hesc
                      simp only [decodeEsc] at h3
                      exact Option.some.inj h3
                    rw [← he]
                    refine ⟨rfl, trivial, ?_⟩
                    · rw [hb3]; rfl
                  | cons b2 r2 => simp [decodeEsc] at hesc
                · by_cases hb4 : b = 4
                  · rw [hb4] at hesc
                    cases r with
                    | nil =>
                      have he : EscOp.closeCommitment = e := by
                        have h4 : decodeEsc [4] = some e := hesc
                        simp only [decodeEsc] at h4
                        exact Option.some.inj h4
                      rw [← he]
                      refine ⟨rfl, trivial, ?_⟩
                      · rw [hb4]; rfl
                    | cons b2 r2 => simp [decodeEsc] at hesc
                  · simp [decodeEsc, hb0, hb1, hb2, hb5, hb3, hb4] at hesc
