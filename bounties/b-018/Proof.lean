import LeanMultisig.Model.Proofs

open LeanMultisig.Model
open LeanMultisig.Model.Proofs

def foldInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧ (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

theorem approve_step_inv (ms : Multisig) (q q1 : Proposal) (member : Pubkey) (now : Int)
    (hInv : foldInv ms q) (hstep : proposalApprove ms q member now = .ok q1) :
    foldInv ms q1 := by
  obtain ⟨hndA, hndR, hdisj, hperm, hthr⟩ := hInv
  have happ_eq : q1.approved = insertKeySorted member q.approved := by
    unfold proposalApprove at hstep
    split at hstep; · cases hstep
    split at hstep; · cases hstep
    cases hst : q.status with
    | active _ =>
      rw [hst] at hstep
      simp only [Except.bind] at hstep
      split at hstep; · cases hstep
      split at hstep; · cases hstep
      cases hstep
      rfl
    | _ => rw [hst] at hstep; cases hstep
  have hpres := proposalApprove_preserves_disjoint_and_nodup ms q q1 member now hndA hndR hdisj hstep
  refine ⟨hpres.1, hpres.2.1, hpres.2.2, ?_, ?_⟩
  · intro k hk
    rw [happ_eq, mem_insertKeySorted] at hk
    cases hk with
    | inl hkm => rw [hkm]; exact (proposalApprove_requires_vote ms q q1 member now hstep).2
    | inr hka => exact hperm k hka
  · intro ts hts
    exact proposalApprove_approved_implies_threshold ms q q1 member now ts hstep hts

theorem reject_status_ne_approved (ms : Multisig) (q q1 : Proposal) (member : Pubkey) (now : Int)
    (hstep : proposalReject ms q member now = .ok q1) (ts : Int) :
    q1.status ≠ .approved ts := by
  unfold proposalReject at hstep
  split at hstep; · cases hstep
  split at hstep; · cases hstep
  cases hst : q.status with
  | active _ =>
    rw [hst] at hstep
    dsimp only at hstep
    split at hstep; · cases hstep
    split at hstep; · cases hstep
    cases hstep
    intro hcon
    split at hcon
    · cases hcon
    · cases hcon
  | _ => rw [hst] at hstep; cases hstep

theorem reject_step_inv (ms : Multisig) (q q1 : Proposal) (member : Pubkey) (now : Int)
    (hInv : foldInv ms q) (hstep : proposalReject ms q member now = .ok q1) :
    foldInv ms q1 := by
  obtain ⟨hndA, hndR, hdisj, hperm, hthr⟩ := hInv
  have happ_eq : q1.approved = removeKey member q.approved := by
    unfold proposalReject at hstep
    split at hstep; · cases hstep
    split at hstep; · cases hstep
    cases hst : q.status with
    | active _ =>
      rw [hst] at hstep
      simp only [Except.bind] at hstep
      split at hstep; · cases hstep
      split at hstep; · cases hstep
      cases hstep
      rfl
    | _ => rw [hst] at hstep; cases hstep
  have hpres := proposalReject_preserves_disjoint_and_nodup ms q q1 member now hndA hndR hdisj hstep
  refine ⟨hpres.1, hpres.2.1, hpres.2.2, ?_, ?_⟩
  · intro k hk
    rw [happ_eq] at hk
    exact hperm k (mem_removeKey_imp member k q.approved hk)
  · intro ts hts
    exact absurd hts (reject_status_ne_approved ms q q1 member now hstep ts)

theorem fold_inv_preserves (ms : Multisig) (votes : List (Bool × Pubkey × Int)) :
    ∀ (q0 q : Proposal), foldInv ms q0 →
      (votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        q0 = .ok q) →
      foldInv ms q := by
  induction votes with
  | nil =>
    intro q0 q hInv h
    simp only [List.foldlM_nil] at h
    cases h
    exact hInv
  | cons v vs ih =>
    intro q0 q hInv h
    rw [List.foldlM_cons] at h
    revert h
    cases hstep : (if v.1 then proposalApprove ms q0 v.2.1 v.2.2 else proposalReject ms q0 v.2.1 v.2.2) with
    | error e =>
      intro h
      cases h
    | ok q1 =>
      intro h
      change List.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2) q1 vs = Except.ok q at h
      have hInv1 : foldInv ms q1 := by
        split at hstep
        · exact approve_step_inv ms q0 q1 v.2.1 v.2.2 hInv hstep
        · exact reject_step_inv ms q0 q1 v.2.1 v.2.2 hInv hstep
      exact ih q1 q hInv1 h

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hInv0 : foldInv ms p0 := by
    have hp0 : p0.approved = [] ∧ p0.rejected = [] ∧ (∀ ts2, p0.status ≠ .approved ts2) := by
      unfold proposalCreate at hcreate
      split at hcreate; · cases hcreate
      split at hcreate; · cases hcreate
      split at hcreate; · cases hcreate
      split at hcreate; · cases hcreate
      cases hcreate
      refine ⟨rfl, rfl, ?_⟩
      intro ts2 hts
      cases hts
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hp0.1]
    · simp [hp0.2.1]
    · intro k hk; rw [hp0.1] at hk; cases hk
    · intro k hk; rw [hp0.1] at hk; cases hk
    · intro ts2 hts; exact absurd hts (hp0.2.2 ts2)
  have hInv := fold_inv_preserves ms votes p0 p hInv0 hrun
  exact ⟨hInv.1, hInv.2.2.2.1, hInv.2.2.2.2 ts happ⟩