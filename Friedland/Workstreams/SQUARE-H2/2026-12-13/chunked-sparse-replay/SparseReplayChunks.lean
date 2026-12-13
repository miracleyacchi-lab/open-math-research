import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionSparseArithmetic

/-! Exact checkpoints for the existing sparse checker. Every chunk
checks the actual row operations and the actual remaining column labels.
No digest, equality oracle, or trusted external reduction is used. -/
namespace ResearchVerification.Friedland.SquareH2.SparseReplayChunks

open SparseReplay1009

def runPrefix {n : ℕ} :
    List (Row n) → List (Pivot n) → List (Pivot n) → Option (List (Row n))
  | rs,[],_ => some rs
  | rs,p::ps,tail =>
    match pick rs p.row with
    | none => none
    | some r =>
      if (decide ((coeff p.col r : F) ≠ 0) && allowed p (ps++tail) r)=true
      then runPrefix (rs.map (clear p r)) ps tail
      else none

/-- Checked checkpoints can be concatenated into the original
already verified replay. The tail is the original trace, not an
arbitrarily chosen allowance for nonzero columns. -/
theorem replay_join {n : ℕ} (rs B : List (Row n))
    (pre tail : List (Pivot n))
    (h : runPrefix rs pre tail=some B)
    (ht : replay B tail=true) :
    replay rs (pre++tail)=true := by
  induction pre generalizing rs with
  | nil =>
    have he : rs=B := Option.some.inj h
    subst B
    exact ht
  | cons p ps ih =>
    cases hr : pick rs p.row with
    | none => simp [runPrefix,hr] at h
    | some r =>
      by_cases hg : (decide ((coeff p.col r : F) ≠ 0) &&
          allowed p (ps++tail) r)=true
      · obtain ⟨hn,ha⟩ := Bool.and_eq_true_iff.mp hg
        have hs : runPrefix (rs.map (clear p r)) ps tail=some B := by
          simpa only [runPrefix,hr,if_pos hg] using h
        have H := ih (rs.map (clear p r)) hs
        simp only [List.cons_append,replay,hr,hn,ha,H,Bool.true_and]
      · simp only [runPrefix,hr,if_neg hg] at h
        cases h

theorem replay_drop {n : ℕ} (rs B : List (Row n))
    (tr : List (Pivot n)) (start len : ℕ)
    (h : runPrefix rs ((tr.drop start).take len)
      (tr.drop (start+len))=some B)
    (ht : replay B (tr.drop (start+len))=true) :
    replay rs (tr.drop start)=true := by
  have H := replay_join rs B ((tr.drop start).take len)
    ((tr.drop start).drop len)
    (by simpa only [List.drop_drop] using h)
    (by simpa only [List.drop_drop] using ht)
  simpa only [List.take_append_drop] using H

/-- Compact literal sparse row. The base is n*1009, and a digit is
column*1009+coefficient. Explicit length makes the decoder total.
No assumptions about uniqueness or nonzero coefficients are needed:
the exact output list is compared with the actual row transformation. -/
def decodeRow (n : ℕ) (hn : 0 < n) : ℕ → ℕ → Row n
  | 0,_ => []
  | len+1,code =>
    (⟨(code/1009)%n,Nat.mod_lt _ hn⟩,(code%1009 : ℕ)) ::
      decodeRow n hn len (code/(n*1009))

def decodeTable (n : ℕ) (hn : 0 < n)
    (codes : Array (ℕ × ℕ)) : List (Row n) :=
  codes.toList.map (fun p => decodeRow n hn p.1 p.2)

#print axioms replay_join
#print axioms replay_drop
end ResearchVerification.Friedland.SquareH2.SparseReplayChunks
