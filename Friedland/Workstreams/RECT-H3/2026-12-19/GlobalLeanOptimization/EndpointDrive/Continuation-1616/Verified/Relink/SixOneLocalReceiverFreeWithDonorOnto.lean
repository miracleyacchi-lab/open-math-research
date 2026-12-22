import SixOneActualOrdinary143
import SixOneCommonSurj140
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.FirstAxes.SixOne
open MvPolynomial Matrix Module
open scoped BigOperators
noncomputable section

theorem label_indexed_ordinary_completion {I J A Free : Type*}
    [Fintype I] [Fintype J] [Fintype A] [Fintype Free]
    (active : Matrix (I × J) A ℂ)
    (budget : finrank ℂ (I × J → ℂ) ≤
      finrank ℂ (LinearMap.range active.mulVecLin) + Fintype.card Free) :
    ∃ (Y : Free → I → ℂ) (Z : Free → J → ℂ),
      Function.Surjective (Matrix.fromCols active (Matrix.of fun p j => Y j p.1 * Z j p.2)).mulVec := by
  classical
  let U : Submodule ℂ (I → ℂ) := ⊤
  have hP : Function.Surjective ((LinearMap.id : (I → ℂ) →ₗ[ℂ] (I → ℂ)).domRestrict U) :=
    fun v => ⟨⟨v,Submodule.mem_top⟩,rfl⟩
  obtain ⟨xs,hlen,hx⟩ := sixActualOrdinaryComplete143 U LinearMap.id LinearMap.id hP
    (fun v : J→ℂ => ⟨v,rfl⟩) (LinearMap.range active.mulVecLin) (Fintype.card Free) budget
  let e := Fintype.equivFin Free
  let dat (j : Free) : U × (J → ℂ) :=
    if h : (e j).val < xs.length then xs.get ⟨(e j).val,h⟩ else 0
  let Y (j : Free) := (dat j).1.val
  let Z (j : Free) := (dat j).2
  let ext := Matrix.of fun (p : I×J) (j : Free) => Y j p.1 * Z j p.2
  let M := Matrix.fromCols active ext
  have ha : LinearMap.range active.mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨a,rfl⟩
    exact ⟨Sum.elim a 0,by
      change (Matrix.fromCols active ext).mulVec (Sum.elim a 0) = active.mulVec a
      rw [Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_zero,add_zero]⟩
  have hb : Submodule.span ℂ {v | ∃ x ∈ xs, v = (fun p : I × J =>
      x.1.val p.1 * x.2 p.2)} ≤ LinearMap.range M.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
    let j := e.symm (i.castLE hlen)
    have hd : dat j = x := by
      simp only [dat,j,Equiv.apply_symm_apply,Fin.val_castLE,i.isLt,dif_pos]
      exact hi
    refine ⟨Sum.elim 0 (Pi.single j 1),?_⟩
    change (Matrix.fromCols active ext).mulVec (Sum.elim 0 (Pi.single j 1)) = _
    rw [Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_zero,zero_add,Matrix.mulVec_single_one]
    funext p
    change (dat j).1.val p.1 * (dat j).2 p.2 = _
    rw [hd]
  refine ⟨Y,Z,?_⟩
  have ht : LinearMap.range M.mulVecLin = ⊤ :=
    top_unique (hx ▸ sup_le ha hb)
  exact LinearMap.range_eq_top.mp ht

def actualFreeOrdinaryPolynomial {I J F A : Type*} (M : Matrix (I × J) A ℂ) :
    Matrix (I × J) (A ⊕ F) (MvPolynomial ((F × I) ⊕ (F × J)) ℂ) :=
  Matrix.fromCols (M.map MvPolynomial.C) (Matrix.of fun p j =>
    X (Sum.inl (j,p.1)) * X (Sum.inr (j,p.2)))

def projectedExteriorDonorPolynomial {I J F H : Type*} (labels : H ↪ F) :
    Matrix I H (MvPolynomial ((F × I) ⊕ (F × J)) ℂ) :=
  Matrix.of fun i h => X (Sum.inl (labels h,i))

theorem donor_free_projection_rank {I J F H : Type*}
    [Fintype I] [Nonempty I] [Fintype H] (labels : H ↪ F) (hc : Fintype.card I ≤ Fintype.card H) :
    ∃ p : ((F × I) ⊕ (F × J)) → ℂ,
      Function.Surjective (((projectedExteriorDonorPolynomial labels).map (eval p))).mulVec := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let read : I ↪ F := e.trans labels
  let p : ((F × I) ⊕ (F × J)) → ℂ := Sum.elim
    (fun r => if r.1 = read r.2 then 1 else 0) (fun _ => 0)
  refine ⟨p,?_⟩
  intro t
  let x : H → ℂ := fun h => if q : h ∈ Set.range e then t (Function.invFun e h) else 0
  refine ⟨x,?_⟩
  funext i
  simp only [Matrix.mulVec,dotProduct,projectedExteriorDonorPolynomial,Matrix.map_apply,
    Matrix.of_apply,MvPolynomial.eval_X,p,Sum.elim_inl]
  rw [Finset.sum_eq_single (e i)]
  · have he : Function.invFun e (e i) = i := Function.leftInverse_invFun e.injective i
    simp [read,he,x]
  · intro h _ hh
    have hh' : labels h ≠ read i := fun h' => hh (labels.injective h')
    simp [hh']
  · simp

theorem local_receiver_free_with_donor_onto {I J F A D : Type u}
    [Fintype I] [Nonempty I] [Fintype J] [Fintype F] [Fintype A] [Fintype D]
    {H : D → Type u} [∀ d,Fintype (H d)]
    (M : Matrix (I × J) A ℂ) (labels : (d : D) → H d ↪ F)
    (hc : ∀ d, Fintype.card I ≤ Fintype.card (H d))
    (budget : finrank ℂ (I × J → ℂ) ≤ finrank ℂ (LinearMap.range M.mulVecLin) + Fintype.card F) :
    ∃ (Y : F → I → ℂ) (Z : F → J → ℂ),
      Function.Surjective (Matrix.fromCols M (Matrix.of fun p j => Y j p.1 * Z j p.2)).mulVec ∧
      ∀ d, Function.Surjective (Matrix.of fun i h => Y (labels d h) i).mulVec := by
  let R : Option D → Type u := fun d => match d with | none => I × J | some _ => I
  let C : Option D → Type u := fun d => match d with | none => A ⊕ F | some d => H d
  let _ : ∀ d, Fintype (R d) := fun d => by cases d <;> dsimp only [R] <;> infer_instance
  let _ : ∀ d, Fintype (C d) := fun d => by cases d <;> dsimp only [C] <;> infer_instance
  let P : ∀ d, Matrix (R d) (C d) (MvPolynomial ((F × I) ⊕ (F × J)) ℂ)
    | none => actualFreeOrdinaryPolynomial M
    | some d => projectedExteriorDonorPolynomial (labels d)
  have hread (p : (F × I) ⊕ (F × J) → ℂ) :
    ((P none).map (eval p)) =
      Matrix.fromCols M (Matrix.of fun r j => p (Sum.inl (j,r.1)) * p (Sum.inr (j,r.2))) := by
    ext r c
    cases c <;> simp [P,actualFreeOrdinaryPolynomial]
  have hreadD (d : D) (p : (F × I) ⊕ (F × J) → ℂ) :
    ((P (some d)).map (eval p)) =
      Matrix.of fun i h => p (Sum.inl (labels d h,i)) := by
    ext r c
    simp [P,projectedExteriorDonorPolynomial]
  have heach (d : Option D) : ∃ p : (F × I) ⊕ (F × J) → ℂ,
    Function.Surjective ((P d).map (eval p)).mulVec := by
    cases d with
    | none =>
      obtain ⟨Y,Z,hYZ⟩ := label_indexed_ordinary_completion M budget
      refine ⟨Sum.elim (fun q => Y q.1 q.2) (fun q => Z q.1 q.2),?_⟩
      rw [hread]
      exact hYZ
    | some d => exact donor_free_projection_rank (J:=J) (labels d) (hc d)
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨p,_,hp⟩ := normalized_common_receiver_open P heach (D:=1) one_ne_zero
  refine ⟨fun j i => p (Sum.inl (j,i)), fun j t => p (Sum.inr (j,t)), ?_, ?_⟩
  · rw [← hread]
    exact hp none
  · intro d
    rw [← hreadD]
    exact hp (some d)
end
end RectangularH3.FirstAxes.SixOne
