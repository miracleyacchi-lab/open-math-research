import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace RectangularH3.U2Jan
open Matrix Submodule
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {a b:ℕ} {I A:Type}

def curve57 [Fintype A] (b:ℕ) (x:A) (k:Fin b):ℂ:=
  ((Fintype.equivFin A x).val:ℂ)^k.val

theorem system57 [Fintype A] [Fintype I] (v:I→A) (hv:Function.Injective v)
    (bound:Fintype.card I≤b) : LinearIndependent ℂ (fun i=>curve57 b (v i)):=by
  let q:=Fintype.card I
  let lab:=Fintype.equivFin I
  let t:Fin q→ℂ:=fun i=>(Fintype.equivFin A (v (lab.symm i))).val
  have it:Function.Injective t:=by
    intro i j h
    exact lab.symm.injective (hv ((Fintype.equivFin A).injective (Fin.ext (Nat.cast_injective (R:=ℂ) h))))
  let restrict:(Fin b→ℂ)→ₗ[ℂ](Fin q→ℂ):={
    toFun:=fun f j=>f (Fin.castLE bound j)
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}
  apply LinearIndependent.of_comp restrict
  have base:=Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr it)
  have re:=base.comp lab lab.injective
  have same:(restrict ∘ (fun i=>curve57 b (v i)))=(fun i=>vandermonde t (lab i)):=by
    funext i j
    change curve57 b (v i) (Fin.castLE bound j)=t (lab i)^j.val
    simp [curve57,t]
  rw [same]
  exact re

abbrev ID57 (d f:Fin a→ℕ):=(Σ i,Fin (d i)) ⊕ (Σ i,Fin (f i))
abbrev Lab57 (prv:Fin a→Fin a) (d f:Fin a→ℕ) (i:Fin a):=
  Fin (d i) ⊕ Fin (d (prv i)) ⊕ Fin (f i)

def tag57 {d f:Fin a→ℕ} {prv:Fin a→Fin a} (i:Fin a) : Lab57 prv d f i→ID57 d f:=
  Sum.elim (fun r=>.inl ⟨i,r⟩) (Sum.elim (fun r=>.inl ⟨prv i,r⟩) (fun r=>.inr ⟨i,r⟩))

variable {d f:Fin a→ℕ} {prv nxt:Fin a→Fin a}
theorem tagInj57 (i:Fin a) (ne:prv i≠i):Function.Injective (tag57 (d:=d) (f:=f) (prv:=prv) i):=by
  rintro (x|x|x) (y|y|y) eq <;> simp [tag57,ne,Ne.symm ne] at eq ⊢ <;> grind

def joined57 (i j:Fin a) : Lab57 prv d f i ⊕ (Fin (d j) ⊕ Fin (f j))→ID57 d f:=
  Sum.elim (tag57 i) (Sum.elim (fun r=>.inl ⟨j,r⟩) (fun r=>.inr ⟨j,r⟩))

theorem joinedInj57 (i j:Fin a) (ne:prv i≠i) (ji:j≠i) (jp:j≠prv i):
    Function.Injective (joined57 (d:=d) (f:=f) (prv:=prv) i j):=by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (tagInj57 i ne he)
  · rcases x with x|x|x <;> cases y <;>
      simp [joined57,tag57,Ne.symm ji,Ne.symm jp] at he
  · rcases y with y|y|y <;> cases x <;> simp [joined57,tag57,ji,jp] at he
  cases x <;> cases y <;> simp [joined57] at he ⊢ <;> grind

def rows57 (b:ℕ) (i:Fin a) (s:Lab57 prv d f i) :=curve57 b (tag57 i s)
def space57 (prv:Fin a→Fin a) (d f:Fin a→ℕ) (b:ℕ) (i:Fin a):Submodule ℂ (Fin b→ℂ):=
  span ℂ (Set.range (rows57 (prv:=prv) (d:=d) (f:=f) b i))

theorem adjacent57 (i j:Fin a) (ne:prv i≠i) (ji:j≠i) (jp:j≠prv i)
    (sz:d i+d (prv i)+f i+d j+f j=b):
    space57 prv d f b i ⊔ space57 prv d f b j=⊤:=by
  let P:=Lab57 prv d f i ⊕ (Fin (d j) ⊕ Fin (f j))
  let key:P→ID57 d f:=joined57 i j
  have dim:Fintype.card P=b:=by simp only [P,Lab57,Fintype.card_sum,Fintype.card_fin];omega
  have ind:=system57 key (joinedInj57 i j ne ji jp) dim.le
  have all:=ind.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_pi,Fintype.card_fin];exact dim)
  apply top_unique
  rw [←all]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  rcases s with s|s|s
  · exact Submodule.mem_sup_left (show curve57 b (key (.inl s))∈space57 prv d f b i from
      Submodule.subset_span ⟨s,rfl⟩)
  · exact Submodule.mem_sup_right (show curve57 b (key (.inr (.inl s)))∈space57 prv d f b j from
      Submodule.subset_span ⟨.inl s,rfl⟩)
  exact Submodule.mem_sup_right (show curve57 b (key (.inr (.inr s)))∈space57 prv d f b j from
    Submodule.subset_span ⟨.inr (.inr s),rfl⟩)
#print axioms system57
#print axioms adjacent57
end
end RectangularH3.U2Jan
