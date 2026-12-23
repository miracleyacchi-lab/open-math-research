import ContactOpen
import Mathlib.Algebra.CharZero.Infinite
namespace RectangularH3.EvenDivisor
open MvPolynomial RectangularH3.Contact
noncomputable section

theorem eval_specialize_right1442 {σ τ:Type*}
    (f:MvPolynomial (σ⊕τ) ℂ) (x:σ→ℂ) (y:τ→ℂ) :
    eval x (eval₂Hom C (Sum.elim X (C∘y)) f)=eval (Sum.elim x y) f := by
  rw [MvPolynomial.map_eval₂Hom]
  congr 1
  ext a
  · simp
  · cases a <;> simp [Function.comp_def]


theorem eval_specialize_left1442 {σ τ:Type*}
    (f:MvPolynomial (σ⊕τ) ℂ) (x:σ→ℂ) (y:τ→ℂ) :
    eval y (eval₂Hom C (Sum.elim (C∘x) X) f)=eval (Sum.elim x y) f := by
  rw [MvPolynomial.map_eval₂Hom]
  congr 1
  ext a
  · simp
  · cases a <;> simp [Function.comp_def]


/-- The nonzero polynomial of the entire actual raw space gives a
nonempty polynomial open in the first group of variables on which
the residual fibre is still a nonempty polynomial open. This allows
the original physical prefix to be chosen first without destroying
the availability of generic remaining points. -/
theorem generic_fibre1442 {σ τ:Type*} {P:(σ→ℂ)→(τ→ℂ)→Prop}
    (h:Generic (fun p:σ⊕τ→ℂ=>P (p∘Sum.inl) (p∘Sum.inr))) :
    Generic (fun x:σ→ℂ=>Generic (P x)) := by
  obtain ⟨f,hf,hg⟩:=h
  have hZ : Generic (fun p:σ⊕τ→ℂ=>eval p f≠0) := ⟨f,hf,fun _ h=>h⟩
  obtain ⟨p,hp⟩ := hZ.nonempty
  let x0:=p∘Sum.inl
  let y0:=p∘Sum.inr
  let q:=eval₂Hom C (Sum.elim X (C∘y0)) f
  have he:Sum.elim x0 y0=p := by funext i;cases i <;> rfl
  have hq:q≠0 := by
    intro hq0
    have hh:=eval_specialize_right1442 f x0 y0
    rw [he] at hh
    change eval x0 q=eval p f at hh
    rw [hq0,map_zero] at hh
    exact hp hh.symm
  refine ⟨q,hq,?_⟩
  intro x hx
  let r:=eval₂Hom C (Sum.elim (C∘x) X) f
  have hr:r≠0:=by
    intro hr0
    have h1:=eval_specialize_left1442 f x y0
    have h2:=eval_specialize_right1442 f x y0
    change eval y0 r=eval (Sum.elim x y0) f at h1
    change eval x q=eval (Sum.elim x y0) f at h2
    rw [hr0,map_zero] at h1
    exact hx (h2.trans h1.symm)
  refine ⟨r,hr,?_⟩
  intro y hy
  have hh:=eval_specialize_left1442 f x y
  change eval y r=eval (Sum.elim x y) f at hh
  exact hg (Sum.elim x y) (hh ▸ hy)

theorem generic_rename_pull1442 {σ τ:Type*} (e:σ↪τ) {P:(σ→ℂ)→Prop}
    (h:Generic P) : Generic (fun p:τ→ℂ=>P (p∘e)) := by
  obtain ⟨f,hf,hg⟩:=h
  refine ⟨rename e f,fun h=>(hf ((rename_injective e e.injective) (by simpa using h))),?_⟩
  intro p hp
  exact hg (p∘e) (by simpa only [eval_rename] using hp)

#print axioms generic_fibre1442
#print axioms generic_rename_pull1442
end
end RectangularH3.EvenDivisor
