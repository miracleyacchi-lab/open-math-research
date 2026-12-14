import ChosenEndpoints
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments CanonicalMatrix
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {s : I → ℕ} {l : K → ℕ}

def endpointSet (l : K → ℕ) (t : ℕ) : Finset (Output l) :=
  (Finset.univ.filter (fun a => l a=t)).image (fun a => ⟨a,Fin.last (l a)⟩)

def signedColumns (l : K → ℕ) (t : ℕ) (C : K → K → ℕ → ℂ) :
    Matrix (Input l) (Output l) ℂ :=
  fun g a => if l a.1=t ∧ a.2.val=t then
    (-1:ℂ)^(g.2.val+t)*C a.1 g.1 g.2.val else 0

theorem signed_supported (l : K → ℕ) (t : ℕ) (C : K → K → ℕ → ℂ)
    (g : Input l) (a : Output l) (ha : a ∉ endpointSet l t) :
    signedColumns l t C g a=0 := by
  rcases a with ⟨a,j⟩
  apply if_neg
  rintro ⟨h,hj⟩
  apply ha
  apply Finset.mem_image.mpr
  refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
  have eq : Fin.last (l a)=j := Fin.ext (h.trans hj.symm)
  rw [eq]

theorem endpoint_count (l : K → ℕ) (t : ℕ) :
    (endpointSet l t).card ≤ Fintype.card K :=
  Finset.card_image_le.trans (Finset.card_le_univ _)

omit [Fintype K] [DecidableEq K] in
/-- The restriction of the actual extra term to any donor and any output
block agrees on the donor kernel with the abstract deltaBlock used in §4. -/
theorem donor_action (t : ℕ) (a : K) (i : I) (ha : l a=t) (hi : s i=t+1)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) (b : K) (j : I) (x : ℂ)
    (q : Out (l b) (s j)) :
    let v : I → Positions s := fun m n r => V m n r.val
    let p : In t (t+1) → Output l × Input s := fun u =>
      (⟨a,⟨u.1.val,by omega⟩⟩,⟨i,⟨u.2.val,by omega⟩⟩)
    let out : Input l × Output s := (⟨b,q.1⟩,⟨j,q.2⟩)
    (∑ u : In t (t+1), endpointCorrection (signedColumns l t C) v t out (p u) *
        (gapOne t x).val u) =
      deltaBlock (l b) (s j) t (C a b) (V i j) (gapOne t x).val q := by
  intro v p out
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (Fin.last t)]
  · rw [Finset.sum_eq_single (0 : Fin (t+1))]
    · change (((if l a=t ∧ t=t then (-1:ℂ)^(q.1.val+t)*C a b q.1.val else 0) *
        (matShift v ^ (t+2) * ActualPathBlocks.selector (low s))
          ⟨j,q.2⟩ ⟨i,⟨0,by omega⟩⟩) * (gapOne t x).val (Fin.last t,0)) =
        endpointRepair t (C a b) (V i j) ((gapOne t x).val (Fin.last t,0)) q.1.val q.2.val
      rw [if_pos ⟨ha,rfl⟩,matrix_terminal v t i hi]
      dsimp only [v,endpointRepair]
      ring
    · intro y _ hy
      rw [endpoint_values,if_neg (show y.val≠0 from fun h => hy (Fin.ext h)),mul_zero]
    · simp
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro z _
    have h : y.val≠t := fun h => hy (Fin.ext h)
    simp [endpointCorrection,signedColumns,p,h]
  · simp
#print axioms signed_supported
#print axioms donor_action
end
end ResearchVerification.Friedland.RectH2.Chain
