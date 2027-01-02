import U2Orbit78
import U2Coupled78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2400000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

variable {X Y:Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem onto_block (Q:X →ₗ[ℂ] Y) (sur:Function.Surjective Q) (A:Submodule ℂ X)
    (top:A ⊔ Q.ker=⊤) : Function.Surjective (Q.domRestrict A) := by
  intro y
  obtain ⟨x,rfl⟩:=sur y
  have h:x∈A ⊔ Q.ker:=by rw [top];exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp h
  exact ⟨⟨a,ha⟩,by rw [map_add,LinearMap.mem_ker.mp hb,add_zero];rfl⟩

/-- Lift on the ambient space, fixing the kernel pointwise and preserving
the other specified block. Only the previous sender will be moved. -/
theorem lift_quotient (Q:X →ₗ[ℂ] Y) (A:Submodule ℂ X) (sur:Function.Surjective (Q.domRestrict A))
    (g:Y ≃ₗ[ℂ] Y) :
    ∃ f:X ≃ₗ[ℂ] X, (∀x,Q (f x)=g (Q x)) ∧ (∀x∈Q.ker,f x=x) ∧ (∀ x,f x∈A ↔ x∈A) := by
  obtain ⟨S,hS⟩:=(Q.domRestrict A).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let s:=A.subtype.comp S
  have sec (y:Y):Q (s y)=y:=LinearMap.congr_fun hS y
  let l (e:Y ≃ₗ[ℂ] Y) : X →ₗ[ℂ] X :=
    LinearMap.id+s.comp ((e.toLinearMap.comp Q)-Q)
  have formula (e:Y ≃ₗ[ℂ] Y) (x:X) : l e x=x+s (e (Q x)-Q x):=rfl
  have act (e:Y ≃ₗ[ℂ] Y) (x:X):Q (l e x)=e (Q x) := by
    rw [formula,map_add,sec];abel
  have rev (e:Y ≃ₗ[ℂ] Y) (x:X) : l e.symm (l e x)=x := by
    rw [formula e.symm,act,e.symm_apply_apply,formula]
    rw [map_sub,map_sub];abel
  let f:X ≃ₗ[ℂ] X:={l g with invFun:=l g.symm, left_inv:=rev g, right_inv:=rev g.symm}
  refine ⟨f,act g,?_,?_⟩
  · intro x hx
    change l g x=x
    rw [formula,LinearMap.mem_ker.mp hx,map_zero,sub_zero,map_zero,add_zero]
  intro x
  change l g x∈A ↔ x∈A
  rw [formula]
  have h:s (g (Q x)-Q x)∈A:=(S _).property
  exact ⟨fun e=>by simpa using A.sub_mem e h,fun e=>A.add_mem e h⟩

theorem sum_rows (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ) (reg:Regular Y)
    (i j:Fin a) (ne:i≠j) (len:b≤T.M i.val+T.M j.val) :
    blocks u Y i ⊔ blocks u Y j=⊤ := by
  let t: Fin (T.M i.val) ⊕ Fin (T.M j.val) → Idx T a :=
    Sum.elim (fun l=>⟨i,l⟩) (fun l=>⟨j,l⟩)
  have inj:Function.Injective t := by
    rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj eq).2)
    · exact (ne (Sigma.mk.inj eq).1).elim
    · exact (ne (Sigma.mk.inj eq).1.symm).elim
    exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj eq).2)
  obtain ⟨g⟩:=Function.Embedding.nonempty_of_card_le (α:=Fin b)
    (β:=Fin (T.M i.val) ⊕ Fin (T.M j.val)) (by simpa using len)
  apply full_rows reg ((g.trans ⟨t,inj⟩).trans u)
  intro x
  change Y (u (t (g x)))∈_
  cases g x with
  | inl l=>exact Submodule.mem_sup_left (Submodule.subset_span ⟨l,rfl⟩)
  | inr l=>exact Submodule.mem_sup_right (Submodule.subset_span ⟨l,rfl⟩)

#print axioms lift_quotient
#print axioms sum_rows
end
end RectangularH3.U2Jan.High77
