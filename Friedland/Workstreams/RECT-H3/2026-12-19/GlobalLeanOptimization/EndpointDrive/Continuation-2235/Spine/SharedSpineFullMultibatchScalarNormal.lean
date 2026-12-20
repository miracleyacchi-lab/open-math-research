import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.TensorProduct.Basic
namespace RectangularH3.SharedSpine
open Module LinearMap
variable {K Y U J I B : Type} [Field K] [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [Fintype J] [DecidableEq J] [DecidableEq I]

/-- FULL_MULTIBATCH §3 (4), literally as an indexed coordinate column. -/
noncomputable def scalarOwnedColumn
    (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U) (owner : J → I)
    (lam : J → K) (mu : J → I → K) (v : J → I → Y) (j : J) (l : I) :
    U × (J → K) :=
  if l = owner j then (0, Pi.single j (lam j))
  else (F l (v j l) - mu j l • F₀ (v j l), Pi.single j (mu j l))

noncomputable def scalarRow (F : Y →ₗ[K] U) (C : J → U × (J → K)) :
    (Y × (J → K)) →ₗ[K] (U × (J → K)) :=
  ((inl K U (J → K)).comp F).comp (fst K Y (J → K)) +
    (Fintype.linearCombination K C).comp (snd K Y (J → K))

omit [DecidableEq J] in
theorem scalarRow_core (F : Y →ₗ[K] U) (C : J → U × (J → K)) (x : Y) :
    scalarRow F C (x,0) = (F x,0) := by simp [scalarRow]
theorem scalarRow_basis (F : Y →ₗ[K] U) (C : J → U × (J → K)) (j : J) :
    scalarRow F C (0,Pi.single j 1) = C j := by
  simp [scalarRow,Fintype.linearCombination_apply_single]

/-- Exact dual readback of both projected physical arms (the row-0 arm is
essential at the marked scalar itself). -/
theorem scalar_projected_full_tangent_readback
    (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U) (owner : J → I)
    (lam : J → K) (mu : J → I → K) (v : J → I → Y)
    (i : J) (hsep : ∀ j, owner j = owner i → j ≠ i → lam j ≠ lam i)
    (hmu : ∀ j, owner j ≠ owner i → mu j (owner i) ≠ lam i)
    (r : Dual K U) (s : Dual K (J → K)) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
    let Φ := r.coprod s
    ((∀ x, Φ (Q (owner i) x - lam i • Q₀ x) = 0) ∧
      Φ (Q₀ (0,Pi.single i 1)) = 0 ∧ ∀ l, Φ (Q l (0,Pi.single i 1)) = 0) ↔
    ((∀ x, r (F (owner i) x - lam i • F₀ x) = 0) ∧
      (∀ j, s (Pi.single j 1) = if owner j = owner i then 0 else r (F₀ (v j (owner i)))) ∧
      ∀ l, l ≠ owner i → r (F l (v i l) - mu i l • F₀ (v i l)) = 0) := by
  classical
  dsimp only
  let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
  let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
  let Φ := r.coprod s
  change ((∀ x, Φ (Q (owner i) x - lam i • Q₀ x) = 0) ∧
      Φ (Q₀ (0,Pi.single i 1)) = 0 ∧ ∀ l, Φ (Q l (0,Pi.single i 1)) = 0) ↔ _
  have hs (j : J) (t : K) : s (Pi.single j t) = t * s (Pi.single j 1) := by
    have h : (Pi.single j t : J → K) = t • Pi.single j 1 := by
      ext k
      rcases eq_or_ne k j with rfl | hk
      · simp
      · simp [Pi.single_eq_of_ne hk]
    rw [h,map_smul,smul_eq_mul]
  have h0 (j : J) : Φ (Q₀ (0,Pi.single j 1)) = s (Pi.single j 1) := by
    simp [Φ,Q₀,scalarRow_basis]
  have hsames (j : J) (hj : owner j = owner i) :
      Φ (Q (owner i) (0,Pi.single j 1)) = lam j * s (Pi.single j 1) := by
    simp only [Φ,Q,scalarRow_basis,scalarOwnedColumn,if_pos hj.symm,LinearMap.coprod_apply,
      map_zero,zero_add]
    exact hs j (lam j)
  have hcross (j : J) (l : I) (hj : l ≠ owner j) :
      Φ (Q l (0,Pi.single j 1)) =
      r (F l (v j l) - mu j l • F₀ (v j l)) + mu j l * s (Pi.single j 1) := by
    simp only [Φ,Q,scalarRow_basis,scalarOwnedColumn,if_neg hj,LinearMap.coprod_apply]
    rw [hs j (mu j l)]
  have hcore (x : Y) :
      Φ (Q (owner i) (x,0) - lam i • Q₀ (x,0)) = r (F (owner i) x - lam i • F₀ x) := by
    simp [Φ,Q,Q₀,scalarRow_core]
  have hcol (j : J) (hc : ∀ x, r (F (owner i) x - lam i • F₀ x) = 0) :
      Φ (Q (owner i) (0,Pi.single j 1) - lam i • Q₀ (0,Pi.single j 1)) =
        if owner j = owner i then (lam j - lam i) * s (Pi.single j 1)
        else (mu j (owner i) - lam i) * (s (Pi.single j 1) - r (F₀ (v j (owner i)))) := by
    simp only [map_sub,map_smul,h0,smul_eq_mul]
    by_cases hj : owner j = owner i
    · rw [if_pos hj, hsames j hj]
      ring
    · rw [if_neg hj, hcross j _ (Ne.symm hj),map_sub,map_smul,smul_eq_mul]
      have he := hc (v j (owner i))
      simp only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
      rw [he]
      ring
  constructor
  · rintro ⟨hp,hi,ha⟩
    have hc : ∀ x, r (F (owner i) x - lam i • F₀ x) = 0 := fun x => by rw [← hcore, hp]
    have hsi : s (Pi.single i 1) = 0 := by rwa [h0] at hi
    refine ⟨hc, ?_,?_⟩
    · intro j
      have hz := hp (0,Pi.single j 1)
      rw [hcol j hc] at hz
      by_cases hj : owner j = owner i
      · rw [if_pos hj]
        rcases eq_or_ne j i with rfl | hji
        · exact hsi
        · rw [if_pos hj] at hz
          exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hsep j hj hji))
      · rw [if_neg hj] at hz ⊢
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hmu j hj)))
    · intro l hl
      have ht := ha l
      rw [hcross i l hl, hsi, mul_zero, add_zero] at ht
      exact ht
  · rintro ⟨hc,hseq,ha⟩
    have hsi : s (Pi.single i 1) = 0 := by simpa using hseq i
    refine ⟨?_, by rwa [h0], ?_⟩
    · let L := Φ.comp (Q (owner i) - lam i • Q₀)
      change ∀ x, L x = 0
      rintro ⟨x,a⟩
      have hsplit : (x,a) = (x,0) + ∑ j, a j • (0,Pi.single j 1) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_add, Prod.snd_sum, zero_add]
          change a = ∑ j, a j • Pi.single j 1
          have hb := (Pi.basisFun K J).sum_repr a
          simpa [Pi.basisFun_apply] using hb.symm
      rw [hsplit,map_add,map_sum]
      have hc0 : L (x,0) = 0 := (hcore x).trans (hc x)
      rw [hc0,zero_add]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul]
      suffices L (0,Pi.single j 1) = 0 by rw [this,smul_zero]
      change Φ (Q (owner i) (0,Pi.single j 1) - lam i • Q₀ (0,Pi.single j 1)) = 0
      rw [hcol j hc]
      by_cases hj : owner j = owner i <;> simp [hj,hseq j]
    · intro l
      by_cases hl : l = owner i
      · rw [hl,hsames i rfl,hsi,mul_zero]
      · rw [hcross i l hl,hsi,mul_zero,add_zero,ha l hl]

#print axioms scalar_projected_full_tangent_readback
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
variable {K I Y U : Type} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]

noncomputable def scalarTangentPreRaw
    (Q0 : Y →ₗ[K] U) (Q : I → Y →ₗ[K] U) :
    ((Option I → K) ⊗[K] Y) →ₗ[K] U :=
  TensorProduct.lift (Fintype.linearCombination K (fun i : Option I => i.elim Q0 Q))

noncomputable def scalarMarkedFirst (p : I) (lam : K) : Option I → K :=
  Pi.single (some p) 1 - lam • Pi.single none 1

theorem scalarTangentPreRaw_marked
    (Q0 : Y →ₗ[K] U) (Q : I → Y →ₗ[K] U)
    (p : I) (lam : K) (y : Y) :
    scalarTangentPreRaw Q0 Q (scalarMarkedFirst p lam ⊗ₜ[K] y) = Q p y - lam • Q0 y := by
  simp [scalarTangentPreRaw,scalarMarkedFirst,Fintype.linearCombination_apply_single]

/-- No projective-coordinate hypothesis: both complete tensor-product arms,
in the exact scalar-extended map, are equivalent to the pencil plus all rows. -/
theorem scalarTangentPreRaw_full_tests
    (Q0 : Y →ₗ[K] U) (Q : I → Y →ₗ[K] U) (Φ : Dual K U)
    (p : I) (lam : K) (y : Y) :
    (∀ (u : Option I → K) (v : Y), Φ (scalarTangentPreRaw Q0 Q
       ((u ⊗ₜ[K] y) + (scalarMarkedFirst p lam ⊗ₜ[K] v))) = 0) ↔
    ((∀ v, Φ (Q p v - lam • Q0 v) = 0) ∧ Φ (Q0 y) = 0 ∧ ∀ l, Φ (Q l y) = 0) := by
  constructor
  · intro h
    refine ⟨fun v => ?_,?_,fun l => ?_⟩
    · simpa [scalarTangentPreRaw_marked] using h 0 v
    · simpa [scalarTangentPreRaw,Fintype.linearCombination_apply_single] using h (Pi.single none 1) 0
    · simpa [scalarTangentPreRaw,Fintype.linearCombination_apply_single] using h (Pi.single (some l) 1) 0
  · rintro ⟨hp,h0,hQ⟩ u v
    rw [map_add,map_add,scalarTangentPreRaw_marked,hp v,add_zero]
    simp only [scalarTangentPreRaw,TensorProduct.lift.tmul,Fintype.linearCombination_apply,
      LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    cases j with
    | none => simp [h0]
    | some j => simp [hQ]
#print axioms scalarTangentPreRaw_full_tests
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
variable {K Y U J I : Type} [Field K] [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- The same actual raw pair tangent has the complete prescribed dual graph.
The premises hCore and hLift are the exact core cutoff and the two original
scalar tests (5),(6), not assumptions on the actual tangent. -/
theorem scalar_full_prescribed_normal_graph
    (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U) (owner : J → I)
    (lam : J → K) (mu : J → I → K) (v : J → I → Y)
    (i : J) (hsep : ∀ j, owner j = owner i → j ≠ i → lam j ≠ lam i)
    (hmu : ∀ j, owner j ≠ owner i → mu j (owner i) ≠ lam i)
    (N : Submodule K (Dual K U)) (lift : N →ₗ[K] Dual K (J → K))
    (hCore : ∀ r : Dual K U, r ∈ N ↔
      (∀ x, r (F (owner i) x - lam i • F₀ x) = 0) ∧
      ∀ l, l ≠ owner i → r (F l (v i l) - mu i l • F₀ (v i l)) = 0)
    (hLift : ∀ (r : N) (j : J), (lift r) (Pi.single j 1) =
      if owner j = owner i then 0 else r.val (F₀ (v j (owner i)))) (r : Dual K U) (s : Dual K (J → K)) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
    let x := scalarMarkedFirst (owner i) (lam i)
    let y : Y × (J → K) := (0, Pi.single i 1)
    (∀ u w, (r.coprod s) (scalarTangentPreRaw Q₀ Q ((u ⊗ₜ[K] y) + (x ⊗ₜ[K] w))) = 0) ↔
      (r,s) ∈ LinearMap.range (N.subtype.prod lift) := by
  dsimp only
  have hRead := scalar_projected_full_tangent_readback F₀ F owner lam mu v i hsep hmu r s
  dsimp only at hRead
  rw [scalarTangentPreRaw_full_tests, hRead]
  constructor
  · rintro ⟨hc,hS,hA⟩
    let rn : N := ⟨r,(hCore r).2 ⟨hc,hA⟩⟩
    refine ⟨rn, Prod.ext rfl ?_⟩
    apply (Pi.basisFun K J).ext
    intro j
    rw [Pi.basisFun_apply]
    change (lift rn) (Pi.single j 1) = s (Pi.single j 1)
    rw [hLift, hS]
  · rintro ⟨rn,he⟩
    have hr : rn.val = r := congrArg Prod.fst he
    have hs : lift rn = s := congrArg Prod.snd he
    subst r
    subst s
    obtain ⟨hc,hA⟩ := (hCore rn.val).1 rn.property
    exact ⟨hc,hLift rn,hA⟩
#print axioms scalar_full_prescribed_normal_graph
end RectangularH3.SharedSpine
