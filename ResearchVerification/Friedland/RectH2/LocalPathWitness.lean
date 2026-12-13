import ResearchVerification.Friedland.RectH2.ConormalFiniteLift

/-! Original 206ad431 §3 (actual partial tangent theorem).
Choose the common weighted evaluation chart; select actual factors
and their inverses, derive its stacked residual criterion from the
four single moments, then perform the actual finite deformation.
The path and dimension hypotheses are the original paper's bounds.
This does not assert the subsequent unbalanced repair theorem. -/
namespace ResearchVerification.Friedland.RectH2.LocalPathWitness

open Matrix Module WeightedMoments PartialTangent ChartFactorBases
  ConormalElimination ConormalFiniteLift
open scoped BigOperators

section Chart
variable {G H J : Type} [Fintype G] [Fintype H] [Fintype J]
  [DecidableEq G] [DecidableEq H]

/-- The original shared labels are injected into the left chart.
The unowned third factors can be zero, as their other arms are absent. -/
theorem spans_of_joint_path_chart (s : G → ℕ) (t : H → ℕ)
    (e : PolynomialRightChart.Nodes t ⊕ J ≃ Index s 1)
    (own : Index s 1 → Bool)
    (hown : ∀ o : PolynomialRightChart.Nodes t,own (e (.inl o))=true)
    (hcap : ∀ g h,s g-t h≤3*t h+1)
    (hdim : finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t)) :
    Spans (I:=Fin 3) (J:=Output s ⊕ Input s) (K:=Output t ⊕ Input t) own := by
  classical
  obtain ⟨p,hp,z,hzi,hzn,hze,a,W,hW,_,hsep⟩ :=
    ResidualFactorization.exists_residual_elimination_chart s t e hcap hdim
  let x : Index s 1 → ℂ := z ∘ e.symm
  let beta := PolynomialRightChart.weight t p
  let y := PolynomialRightChart.node t p
  let d : PolynomialRightChart.Nodes t → Index s 1 := fun o => e (.inl o)
  let P := projection s 1 W
  let Q := columns t 0 y beta
  have hx : Function.Injective x := hzi.comp e.symm.injective
  have hn : ∀ n,x n≠0 := fun n => hzn (e.symm n)
  have hxy : x ∘ d=y := by
    funext o
    simpa only [x,d,Function.comp_apply,Equiv.symm_apply_apply,y] using hze o
  obtain ⟨Y,L,hPY,hLY⟩ :=
    left_factors s x (LeftRankOpen.leftAlpha s e a) W hW
  obtain ⟨Z,R,hZQ,hZR⟩ := right_factors t y beta
    (RegularRightChart.canonicalInverse t p)
    (RegularRightChart.canonical_left_inverse t p hp)
  let zfull : Index s 1 → (Output t ⊕ Input t) → ℂ :=
    fun n k => (e.symm n).elim (fun o => Z k o) (fun _ => 0)
  have hZ : rightFactors d zfull=Z := by
    ext k o
    simp only [rightFactors,Matrix.of_apply,zfull,d,Equiv.symm_apply_apply,Sum.elim_inl]
  have hP : P*leftFactors Y=0 := hPY
  have hQ : rightFactors d zfull*Q=0 := by rw [hZ]; exact hZQ
  have hL : L*leftFactors Y=1 := hLY
  have hR : rightFactors d zfull*R=1 := by rw [hZ]; exact hZR
  have hkill : ∀ M : Matrix (Index s 1) (PolynomialRightChart.Nodes t) ℂ,
      P*M=0 → M*Q=0 → P*diagonal x*M=0 →
      M*diagonal (x ∘ d)*Q=0 →
      P*LaurentProjection.laurentWeight x (x ∘ d) M*Q=0 →
      (∀ o,M (d o) o=0) → M=0 := by
    intro M h0 h1 h2 h3 h4 h5
    rw [hxy] at h3 h4
    obtain ⟨hLeft,hRight⟩ := moment_to_stacks s t x y beta W M h0 h2 h1 h3
    exact hsep M hLeft hRight h4 h5
  obtain ⟨eps,_,hspan⟩ := exists_actual_tangent P Q own d hown x hx hn
    Y zfull hP hQ L R hL hR hkill
  exact ⟨_,Y,zfull,hspan⟩

end Chart

section Reindex
variable {I J K J' K' N : Type} [Fintype N]

/-- Reindex the actual second and third factors, not only the
evaluated normal entries. -/
theorem reindex_axes (eJ : J' ≃ J) (eK : K' ≃ K) (own : N → Bool)
    (h : Spans (I:=I) (J:=J) (K:=K) own) :
    Spans (I:=I) (J:=J') (K:=K') own := by
  obtain ⟨x,y,z,hs⟩ := h
  refine ⟨x,fun n j => y n (eJ j),fun n k => z n (eK k),?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩ := hs (fun i j k => T i (eJ.symm j) (eK.symm k))
  refine ⟨u,fun n j => v n (eJ j),fun n k => w n (eK k),?_⟩
  intro i j k
  simpa only [Equiv.symm_apply_apply] using ht i (eJ j) (eK k)

end Reindex

section Local
variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

/-- Literal local witness with the paper's q radial labels and p
full owners, using the exact path dimensions and residual sum. -/
theorem witness_of_paths (s : G → ℕ) (t : H → ℕ)
    (b T q p : ℕ) (hpq : p≤q)
    (hq : Fintype.card (Index s 1)=q)
    (hp : Fintype.card (Index t 0)=p)
    (hb : Fintype.card (Output s ⊕ Input s)=b)
    (hT : Fintype.card (Output t ⊕ Input t)=T)
    (hcap : ∀ g h,s g-t h≤3*t h+1)
    (hbudget : (∑ g : G,∑ h : H,s g-t h)≤p) :
    Witness b T q p := by
  classical
  have hd : finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t) := by
    change finrank ℂ (LinearMap.ker (GroupedPathKernel.pairedLin s t))≤
      Fintype.card (Index t 0)
    rw [GroupedPathKernel.grouped_kernel_dimension,hp]
    exact hbudget
  have hc : Fintype.card (PolynomialRightChart.Nodes t ⊕ Fin (q-p)) =
      Fintype.card (Index s 1) := by
    change Fintype.card (Index t 0 ⊕ Fin (q-p))=Fintype.card (Index s 1)
    rw [Fintype.card_sum,Fintype.card_fin,hp,hq]
    omega
  let e : PolynomialRightChart.Nodes t ⊕ Fin (q-p) ≃ Index s 1 :=
    Fintype.equivOfCardEq hc
  let own : Index s 1 → Bool :=
    (leftOwner (R:=PolynomialRightChart.Nodes t) (S:=Fin (q-p))) ∘ e.symm
  have hown (o : PolynomialRightChart.Nodes t) : own (e (.inl o))=true := by
    simp [own,leftOwner]
  have hs := spans_of_joint_path_chart s t e own hown hcap hd
  let ep : Fin p ≃ PolynomialRightChart.Nodes t :=
    Fintype.equivOfCardEq (by change Fintype.card (Fin p)=Fintype.card (Index t 0)
                            rw [Fintype.card_fin,hp])
  let eR : Fin p ⊕ Fin (q-p) ≃ Index s 1 :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels : own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)) := by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hr := reindex_labels eR own hs
  rw [hlabels] at hr
  let eJ : Fin b ≃ Output s ⊕ Input s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hb])
  let eK : Fin T ≃ Output t ⊕ Input t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT])
  exact reindex_axes eJ eK _ hr

end Local

#print axioms spans_of_joint_path_chart
#print axioms reindex_axes
#print axioms witness_of_paths
end ResearchVerification.Friedland.RectH2.LocalPathWitness
