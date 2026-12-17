import SmallWidePrivateMiddle93

namespace RectangularH3.SmallWide
open Matrix
open scoped Matrix BigOperators
variable {K S L V H : Type*} [Field K] [Fintype S]

/-- Put the private test matrices on a single original source roster:
unselected source labels are sent to zero, and each selected label uses
only the middle coordinates reserved for its group. -/
noncomputable def physicalPrivateSource93 (J D : S → Type*)
    (src : (Σ s, J s) ↪ L) (mid : (Σ s, D s) ↪ V)
    (Y : ∀ s, Matrix (J s) (D s) K) : Matrix L V K := by
  classical
  exact Function.extend src
    (fun p : (Σ s, J s) => Function.extend (fun d => mid ⟨p.1,d⟩)
      (Y p.1 p.2) (fun _ => 0)) (fun _ _ => 0)

omit [Fintype S] in
theorem physical_private_apply93 (J D : S → Type*) [∀ s, Fintype (J s)]
    (src : (Σ s, J s) ↪ L) (mid : (Σ s, D s) ↪ V)
    (Y : ∀ s, Matrix (J s) (D s) K) (s : S) (C : Matrix (D s) (J s) K)
    (r : D s) (v : V) :
    (C * (physicalPrivateSource93 J D src mid Y).submatrix
      (fun j : J s => src ⟨s,j⟩) id) r v =
      Function.extend (fun d => mid ⟨s,d⟩) ((C * Y s) r) (fun _ => 0) v := by
  classical
  have hs : Function.Injective (fun d : D s => mid ⟨s,d⟩) := by
    intro d k h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (mid.injective h)).2
  have hx (j : J s) :
      physicalPrivateSource93 J D src mid Y (src ⟨s,j⟩) =
        Function.extend (fun d : D s => mid ⟨s,d⟩) (Y s j) (fun _ => 0) := by
    unfold physicalPrivateSource93
    exact src.injective.extend_apply _ _ _
  by_cases hv : ∃ d : D s, mid ⟨s,d⟩ = v
  · obtain ⟨d,rfl⟩ := hv
    simp only [hs.extend_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hx]
  · simp [Matrix.mul_apply, Matrix.submatrix_apply, hx, Function.extend_apply' _ _ _ hv]

/-- A single set of original middle columns gives all the short groups
their private middle witness, with third slots reused between groups. -/
theorem common_actual_private_pool93 [Infinite K] [DecidableEq H]
    (J D A : S → Type*) [∀ s, Fintype (J s)] [∀ s, Fintype (D s)]
    [∀ s, Fintype (A s)] [∀ s, DecidableEq (J s)] [∀ s, DecidableEq (D s)]
    (t : ∀ s, J s → K) (ht : ∀ s, Function.Injective (t s))
    (w : ∀ s, D s → J s → K) (hw : ∀ s, LinearIndependent K (w s))
    (hz : ∀ s k, ∑ j, w s k j = 0) (lab : ∀ s, A s ↪ J s)
    (src : (Σ s, J s) ↪ L) (mid : (Σ s, Option (D s)) ↪ V)
    (third : ∀ s, A s ↪ H) :
    ∃ Y : Matrix L V K, LinearIndependent K
      (fun (p : Σ s, A s × Option (D s)) (vh : V × H) =>
        if third p.1 p.2.1 = vh.2 then
          (Matrix.of (linearVelocityRows91 (t p.1) (w p.1) (lab p.1 p.2.1)) *
            Y.submatrix (fun j : J p.1 => src ⟨p.1,j⟩) id) p.2.2 vh.1 else 0) := by
  classical
  obtain ⟨Y,hY⟩ := actual_private_short_pool93 J D A t ht w hw hz lab mid third
  refine ⟨physicalPrivateSource93 J (fun s => Option (D s)) src mid Y, ?_⟩
  convert hY using 1
  funext p vh
  simp only [privateMiddleRows93]
  by_cases h : third p.1 p.2.1 = vh.2
  · simp only [if_pos h]
    exact physical_private_apply93 J (fun s => Option (D s)) src mid Y p.1 _ p.2.2 vh.1
  · simp only [if_neg h]

#print axioms common_actual_private_pool93
end RectangularH3.SmallWide
