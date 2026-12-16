import PacketDonor

/-!
# Reverse conditioning through the entire exterior list of one receiver

A Route records only local coefficient tests, actual slot increments and
the order of placing donors. Its terminal index requires every slot to
have exactly k rows. Each realization uses one raw middle list for each
donor, as successor in the following step and in every slot of this step.
-/
namespace RectangularH3.Packet

open Matrix

noncomputable section

variable {b k s : ℕ} {ι : Type*} {p : ι → ℕ}

def appendRows {p n : ℕ} (B : Matrix (Fin p) (Fin k) ℂ)
    (D : Matrix (Fin n) (Fin k) ℂ) : Matrix (Fin (p+n)) (Fin k) ℂ :=
  (stackRows B D).submatrix finSumFinEquiv.symm id

theorem append_surj {p n : ℕ} (B : Matrix (Fin p) (Fin k) ℂ)
    (D : Matrix (Fin n) (Fin k) ℂ) (h : Function.Surjective (stackRows B D).mulVec) :
    Function.Surjective (appendRows B D).mulVec := by
  intro v
  obtain ⟨w,hw⟩ := h (v ∘ finSumFinEquiv)
  refine ⟨w,?_⟩
  funext i
  exact (congrFun hw (finSumFinEquiv.symm i)).trans
    (congrArg v (finSumFinEquiv.apply_symm_apply i))

inductive Route (b k : ℕ) (ι : Type*) : ℕ → (ι → ℕ) → Type _ where
  | done (s : ℕ) : Route b k ι s (fun _ => k)
  | step {s : ℕ} {p : ι → ℕ} (d : Donor b k s p)
      (ds : Route b k ι d.m (fun i => p i + d.n i)) : Route b k ι s p

/-- At termination, the rows span arbitrary simultaneous targets in all slots.
The incoming rows at every previous stage are calculated, not re-chosen. -/
def Route.realized (Q : Matrix (Fin b) (Fin k) ℂ) :
    {s : ℕ} → {p : ι → ℕ} → Route b k ι s p → Matrix (Fin s) (Fin b) ℂ →
      (∀ i, Matrix (Fin (p i)) (Fin k) ℂ) → Prop
  | _, _, .done _, _, B =>
      ∀ v : ι → Fin k → ℂ, ∃ w : ι → Fin k → ℂ, ∀ i, vecMul (w i) (B i) = v i
  | s, _, .step d ds, U, B =>
      ∃ F : Matrix (Fin b) (Fin (b-s)) ℂ, ∃ Y : Matrix (Fin d.m) (Fin b) ℂ,
        QuotientSplit U F ∧ Spark (Y * F) ∧ Function.Surjective Y.mulVec ∧
        farRank (Y * Q) ∧
        Route.realized Q ds Y (fun i => appendRows (B i) (d.A (Y * F) i * (Y * Q)))

theorem Route.fill [Fintype ι] (r : Route b k ι s p)
    (Q : Matrix (Fin b) (Fin k) ℂ)
    (hq : ∃ L : Matrix (Fin k) (Fin b) ℂ, L * Q = 1)
    (U : Matrix (Fin s) (Fin b) ℂ)
    (B : ∀ i, Matrix (Fin (p i)) (Fin k) ℂ)
    (hu : Function.Surjective U.mulVec) (hs : farRank (U * Q))
    (hb : ∀ i, Function.Surjective (B i).mulVec) :
    Route.realized Q r U B := by
  induction r with
  | done s =>
    rw [Route.realized]
    intro v
    have hw (i : ι) : ∃ w, vecMul w (B i) = v i :=
      Matrix.vecMul_surjective_iff_isUnit.mpr
        (Matrix.mulVec_surjective_iff_isUnit.mp (hb i)) (v i)
    exact Classical.skolem.mp hw
  | step d ds ih =>
    rw [Route.realized]
    obtain ⟨F,Y,hf,hy,hr,hs',hw⟩ := donor_step d B hb U Q hu hs hq
    exact ⟨F,Y,hf,hy,hr,hs',ih Y _ hr hs' (fun i => append_surj _ _ (hw i))⟩

/-- Starting with no assigned rows, build the receiver's own quotient,
predecessor and all subsequent raw donors. No placement of one slot
is allowed to change the earlier assignments in another. -/
theorem receiver_route [Fintype ι] {g : ℕ} (hg : g ≤ b) (hs : s ≤ b)
    (r : Route b (b-g) ι s (fun _ => 0)) :
    ∃ G : Matrix (Fin g) (Fin b) ℂ, ∃ Q : Matrix (Fin b) (Fin (b-g)) ℂ,
    ∃ U : Matrix (Fin s) (Fin b) ℂ, Function.Surjective G.mulVec ∧
      QuotientSplit G Q ∧ Function.Surjective U.mulVec ∧ farRank (U * Q) ∧
      Route.realized Q r U (fun _ => 0) := by
  obtain ⟨y,hy⟩ := (raw_rank_chart hg).ex
  obtain ⟨Q,hq⟩ := quotient_split (middleMatrix y) hy
  obtain ⟨U,hu,hU⟩ := free_raw Q hq.lifted hs
  refine ⟨_,Q,U,hy,hq,hu,hU,r.fill Q hq.lifted U _ hu hU ?_⟩
  intro i v
  exact ⟨0,Subsingleton.elim _ _⟩

end

#print axioms append_surj
#print axioms Route.fill
#print axioms receiver_route

end RectangularH3.Packet
