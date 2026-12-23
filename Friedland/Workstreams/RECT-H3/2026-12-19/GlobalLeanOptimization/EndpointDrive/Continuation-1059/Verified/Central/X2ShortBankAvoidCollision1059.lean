import X2LeadingShort0203
import X2JointFrameAvoidance0245

namespace RectangularH3.X2
open Module Submodule LinearMap TensorProduct
variable {k E V Z I D : Type*} [Field k] [Infinite k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup Z] [Module k Z] [Fintype I] [Fintype D]

/-- The short leading (69) bank with a single surjective physical second
map, simultaneously injective on a prescribed outgoing kernel N.
Unlike merely ensuring that one point of N projects nontrivially, this
allows the receiver collision out(g)=i without a triple intersection.
The exact bank size and outgoing kernel dimension are the only costs. -/
theorem x2_short_bank_avoid_collision1059
    (mass : E →ₗ[k] k) (w : D → E) (ord : I → E)
    (z : I → Z) (diag : I → D → k) (N : Submodule k E)
    (hw : LinearIndependent k w) (hm : ∀ d,mass (w d)=0)
    (ho : ∀ i,mass (ord i)=1) (hz : LinearIndependent k z)
    (hK : 1+Fintype.card D ≤ finrank k V)
    (hE : finrank k V≤finrank k E) (hN : finrank k N≤finrank k V) :
    ∃ Y : E→ₗ[k]V, Function.Surjective Y ∧ Disjoint N Y.ker ∧
      LinearIndependent k (fun u : Sigma (fun _ : I => Option D) =>
        (match u.2 with
        | none => Y (ord u.1)
        | some d => Y (w d-diag u.1 d • ord u.1)) ⊗ₜ[k] z u.1) := by
  classical
  let raw (i : I) : Option D→E := fun j => match j with
    | none => ord i
    | some d => w d-diag i d • ord i
  have hBase (i : I) : LinearIndependent k (fun j : Option D => match j with
      | none => ord i
      | some d => w d) := by
    apply linearIndependent_option.mpr
    refine ⟨hw,?_⟩
    intro h
    have hker : span k (Set.range w) ≤ mass.ker :=
      Submodule.span_le.mpr (by rintro x ⟨d,rfl⟩; exact hm d)
    have h0 := hker h
    change mass (ord i)=0 at h0
    rw [ho] at h0
    exact one_ne_zero h0
  have hRaw (i : I) : LinearIndependent k (raw i) := by
    let base : Option D→E := fun j => match j with
      | none => ord i
      | some d => w d
    let c : Option D→k := fun j => match j with
      | none => 0
      | some d => -diag i d
    have h := (linearIndependent_add_smul_iff (v:=base) (c:=c) (i:=none) rfl).mpr (hBase i)
    have he : raw i = base + (fun x => c x • base none) := by
      funext j
      cases j <;> simp [raw,base,c,sub_eq_add_neg]
    rw [he]
    exact h
  let F : Option I→Submodule k E := fun j => match j with
    | none => N
    | some i => span k (Set.range (raw i))
  have hF (j : Option I) : finrank k (F j) ≤ finrank k V := by
    cases j with
    | none => exact hN
    | some i =>
      change finrank k (span k (Set.range (raw i))) ≤ finrank k V
      rw [finrank_span_eq_card (hRaw i),Fintype.card_option]
      omega
  obtain ⟨T,_,hTD,hT⟩ := extend_prescribed_intersections_0245 (⊥ : Submodule k E)
    F (finrank k E-finrank k V) (fun j => by
      rw [bot_sup_eq]
      have hh:=hF j
      omega)
  rw [finrank_bot,zero_add] at hTD
  have hq := T.finrank_quotient_add_finrank
  let e : (E ⧸ T) ≃ₗ[k] V := LinearEquiv.ofFinrankEq _ _ (by omega)
  let Y := e.toLinearMap.comp T.mkQ
  have hker : Y.ker=T := by
    change LinearMap.ker (e.toLinearMap.comp T.mkQ) = T
    rw [LinearMap.ker_comp_of_ker_eq_bot _ e.ker,T.ker_mkQ]
  have hsep : Disjoint N Y.ker := by
    rw [hker,disjoint_comm]
    exact disjoint_iff.mpr ((hT none).trans (bot_inf_eq _))
  have hrow (i : I) : LinearIndependent k (Y ∘ raw i) := by
    apply (hRaw i).map
    rw [hker,disjoint_comm]
    exact disjoint_iff.mpr ((hT (some i)).trans (bot_inf_eq _))
  refine ⟨Y,e.surjective.comp T.mkQ_surjective,hsep,?_⟩
  have h := independent_labeled_stripes_0134 z (fun i => Y ∘ raw i) hz hrow
  convert h using 1
  funext u
  obtain ⟨i,j⟩:=u
  cases j <;> simp [raw,Function.comp_apply]
#print axioms x2_short_bank_avoid_collision1059
end RectangularH3.X2
