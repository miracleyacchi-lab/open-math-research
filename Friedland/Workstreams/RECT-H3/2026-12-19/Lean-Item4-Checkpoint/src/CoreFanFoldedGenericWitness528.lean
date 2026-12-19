import CoreFanFoldedActualSelection517
import CoreFanFoldedProjectedColumns522
import CoreFanGenericThirdOutside521

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
noncomputable section

/-- Make the exact polynomial rank witness from the original selected
marks, preserving the omitted test label and the tested width. -/
theorem folded_rank_witness_finset528 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (j : Fin r) (w : ℕ)
    (K : Type) (emb : K ↪ {i : Fin r // i≠j})
    (hK : Nat.card K=w)
    (hSpan : let m := literalMarkOf294 (x ∘ e)
      let T := slices293 (fun p => eval x (f p))
      finrank ℂ (Submodule.span ℂ (Set.range (fun i =>
        (fixedPairMatrix364 m j*T) *ᵥ m.z (emb i).val)))=w) :
    ∃ U : Finset (Fin r), U.card=w ∧ j∉U ∧
      ((foldedProjectedColumn522 e f j U).map (eval x)).rank=w := by
  classical
  let _ : Finite K := Finite.of_injective emb emb.injective
  let _ : Fintype K := Fintype.ofFinite K
  let t : K ↪ Fin r := emb.trans (Function.Embedding.subtype (fun i => i≠j))
  let U := Finset.univ.map t
  have hU : U.card=w := by
    rw [Finset.card_map,Finset.card_univ,← Nat.card_eq_fintype_card,hK]
  have hN : j∉U := by
    intro hj
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp hj
    exact (emb i).property he
  refine ⟨U,hU,hN,?_⟩
  let N := (foldedProjectedColumn522 e f j U).map (eval x)
  let m := literalMarkOf294 (x ∘ e)
  let T := slices293 (fun p => eval x (f p))
  let v (i : Fin r) := (fixedPairMatrix364 m j*T) *ᵥ m.z i
  have hCol (p : U) : N.col p=v p.val := folded_projected_col_eval522 e f x j U p
  have hSet : Set.range N.col=Set.range (fun i => v (emb i).val) := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp p.property
      change (emb i).val = p.val at hi
      exact ⟨i,(congrArg v hi).trans (hCol p).symm⟩
    · rintro ⟨i,rfl⟩
      let p : U := ⟨t i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      exact ⟨p,hCol p⟩
  change N.rank=w
  rw [Matrix.rank_eq_finrank_span_cols,hSet]
  exact hSpan

/-- Nonempty generic selection, not a separate witness chosen for each
entry of a proof. This is the input to the finite transport lemma. -/
theorem folded_generic_witness528 {a b c r w : ℕ} {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] (e : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ, ((literalJacPoly294 a b c r).map (eval u)).rank≤Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ, Function.Injective
      (((literalJacPoly294 a b c r).map (eval u)).submatrix _root_.id (e ∘ Sum.inl)).mulVec)
    (hr : 0<r) (hc : c≤r-1)
    (hNull : Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let m := literalMarkOf294 (x ∘ Sum.inl)
      let T := slices293 (fun p => eval x (fanRawWord307 e p))
      ∀ i, 2≤finrank ℂ (ker (fixedPairMatrix364 m i*T).mulVecLin)))
    (hWidth : Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      ∀ i, finrank ℂ ((actualCoefficient460 Sum.inl (fanRawWord307 e) x ∅).map
        (fixedPairMatrix364 (literalMarkOf294 (x ∘ Sum.inl)) i).mulVecLin)=w)) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      ∃ (U : Finset (Fin r)) (i : Fin r), U.card=w ∧ i∉U ∧
        ((foldedProjectedColumn522 Sum.inl (fanRawWord307 e) i U).map (eval x)).rank=w) := by
  apply ((((folded_actual_selection517 e hR hSeed).and
    (generic_third_outside521 (a:=a) (b:=b) (c:=c) (r:=r)
      (Function.Embedding.inl : Arm293 a b c r ↪ Arm293 a b c r ⊕ J) hc)).and hNull).and hWidth).mono
  intro x hx
  let j : Fin r := ⟨0,hr⟩
  obtain ⟨K,u,hK,_,hS⟩ := hx.1.1.1.2 hx.1.2 j (hx.1.1.2 j)
  have hW := hx.2 j
  obtain ⟨U,hU,hj,hRank⟩ := folded_rank_witness_finset528 Sum.inl (fanRawWord307 e) x j w K u
    (hK.trans hW) (by
      let m := literalMarkOf294 (x ∘ Sum.inl)
      let T := slices293 (fun p => eval x (fanRawWord307 e p))
      let A := fixedPairMatrix364 m j
      have hEq : (fun i : K => (A*T) *ᵥ m.z (u i).val) =
          fun i => A.mulVecLin (T *ᵥ m.z (u i).val) :=
        funext (fun i => (Matrix.mulVec_mulVec (m.z (u i).val) A T).symm)
      change finrank ℂ (Submodule.span ℂ (Set.range (fun i : K => (A*T) *ᵥ m.z (u i).val)))=w
      rw [hEq]
      change Submodule.span ℂ (Set.range (fun i : K => A.mulVecLin (T *ᵥ m.z (u i).val))) = _ at hS
      rw [hS]
      exact hW)
  exact ⟨U,j,hU,hj,hRank⟩

#print axioms folded_rank_witness_finset528
#print axioms folded_generic_witness528
end
end RectangularH3.FortyEight.SmallWide
