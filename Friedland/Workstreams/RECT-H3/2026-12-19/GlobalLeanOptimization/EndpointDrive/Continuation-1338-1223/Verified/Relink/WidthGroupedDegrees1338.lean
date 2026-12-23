import WidthGroupPairs1338
import Mathlib.Data.Fintype.BigOperators
namespace RectangularH3.WidthStep
open scoped BigOperators

/-- The actual set of endpoint slots, each vertex with its specified
degree. The group partition is a genuine dependent equivalence with
the same endpoint labels. -/
theorem grouped_degree_edges1338 {A G : Type*} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]
    (d : A→ℕ) (grp : A→G) {m : ℕ}
    (hSum : ∑ i,d i=2*m)
    (hCap : ∀ j : G,(∑ i : {i // grp i=j},d i.val)≤m) :
    ∃ f g : Fin m→A,
      (∀ e,grp (f e)≠grp (g e)) ∧
      (∀ i, Fintype.card {e // i=f e∨i=g e}=d i) := by
  classical
  let S := (i : A) × Fin (d i)
  let group : S→G := fun x=>grp x.1
  let Sg (j : G) := {x : S // group x=j}
  let P (j : G) : Sg j ≃ (i : {i // grp i=j}) × Fin (d i.val):= {
    toFun x := ⟨⟨x.val.1,x.property⟩,x.val.2⟩,
    invFun x := ⟨⟨x.1.val,x.2⟩,x.1.property⟩,
    left_inv x := by cases x; rfl,
    right_inv x := by cases x; rfl }
  let J : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let D (j : Fin (Fintype.card G)) := Fintype.card (Sg (J j))
  have hD (j) : D j≤m := by
    dsimp[D]
    rw [Fintype.card_congr (P (J j)),Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hCap (J j)
  let Q : ((j : Fin (Fintype.card G)) × Fin (D j)) ≃ S :=
    (Equiv.sigmaCongr J (fun j=>(Fintype.equivFin (Sg (J j))).symm)).trans
      (Equiv.sigmaFiberEquiv group)
  have hDsum : ∑ j,D j=2*m := by
    have hcard := Fintype.card_congr Q
    simp only [Fintype.card_sigma,Fintype.card_fin,S] at hcard
    exact hcard.trans hSum
  obtain ⟨f0,g0,hB,hN⟩ := group_half_endpoints1338 D hDsum hD
  let fS : Fin m→S := Q ∘ f0
  let gS : Fin m→S := Q ∘ g0
  have hG (x : (j : Fin (Fintype.card G)) × Fin (D j)) : group (Q x)=J x.1 := by
    exact ((Fintype.equivFin (Sg (J x.1))).symm x.2).property
  have hB' : Function.Bijective (Sum.elim fS gS) := by
    convert Q.bijective.comp hB using 1
    funext e; cases e <;> rfl
  have hN' (e : Fin m) : group (fS e)≠group (gS e) := by
    intro h
    apply hN e
    apply J.injective
    simpa only [fS,gS,Function.comp_apply,hG] using h
  let f : Fin m→A := fun e=>(fS e).1
  let g : Fin m→A := fun e=>(gS e).1
  refine ⟨f,g,hN',?_⟩
  intro i
  have h := paired_endpoint_degree1338 (fun (x : S)=>x.1) fS gS hB'
    (fun e h=>hN' e (congrArg grp h)) i
  change Fintype.card {e // i=f e∨i=g e}=Fintype.card {x : S // i=x.1} at h
  rw [h]
  let R : {x : S // i=x.1} ≃ Fin (d i):= {
    toFun x := Fin.cast (congrArg d x.property.symm) x.val.2,
    invFun t := ⟨⟨i,t⟩,rfl⟩,
    left_inv x := by
      rcases x with ⟨⟨j,t⟩,h⟩
      dsimp at h
      subst j
      rfl,
    right_inv t := rfl }
  simpa only [Fintype.card_fin] using Fintype.card_congr R

#print axioms grouped_degree_edges1338
end RectangularH3.WidthStep
