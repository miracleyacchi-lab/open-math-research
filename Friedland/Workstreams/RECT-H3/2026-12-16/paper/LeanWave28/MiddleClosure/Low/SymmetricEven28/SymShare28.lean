import SymOpen28
import YSpanOpen

namespace RectangularH3.OneSided.Many.Symmetric
open MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {P R I : Type*} [Fintype P] [DecidableEq P] [Fintype R] [Fintype I]
variable {m : ℕ}

theorem pull_generic {A B : Type*} (e : A → B) (he : Function.Injective e)
    {U : (A → ℂ) → Prop} (hu : Contact.Generic U) :
    Contact.Generic (fun x : B → ℂ => U (x ∘ e)) := by
  obtain ⟨p,hp,force⟩ := hu
  refine ⟨rename e p,?_,?_⟩
  · intro h
    apply hp
    exact rename_injective e he (by simpa using h)
  · intro x hx
    apply force
    simpa only [eval_rename] using hx

theorem simultaneous (g : P → Fin m) (recv : I → R → P)
    (s : Option P → ℂ)
    (h : ∀ k, ∃ v w, Slice g (recv k) s s v w) :
    ∃ v w, Submodule.span ℂ (Set.range (sharedRel v))=⊤ ∧
      Submodule.span ℂ (Set.range (sharedRel w))=⊤ ∧
      (∀ k, Slice g (recv k) s s v w) ∧ (∀ k, Slice g (recv k) s s w v) := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have h1 := pull_generic (Sum.inl : SharedVar P → J P) Sum.inl_injective shared_y_span
  have h2 := pull_generic (Sum.inr : SharedVar P → J P) Sum.inr_injective shared_y_span
  have h3 := Contact.generic_forall (fun k => slice_generic g (recv k) s s (h k))
  have h4 := pull_generic (Equiv.sumComm (SharedVar P) (SharedVar P))
    (Equiv.sumComm _ _).injective h3
  obtain ⟨z,hu,hv,hx,hy⟩ := (h1.and (h2.and (h3.and h4))).nonempty
  exact ⟨v0 z,v1 z,hu,hv,hx,hy⟩

variable {n : ℕ} [NeZero m] {T : Type*} [Fintype T] [DecidableEq T]

abbrev Pad (m n : ℕ) (T : Type*) := Lot m n ⊕ T

def tint (ι : T ↪ Fin m) : Pad m n T → Fin m :=
  Sum.elim group ι

open Classical in
def reserve (ι : T ↪ Fin m) (i : Fin n) (d : Fin m) : Pad m n T :=
  if h : d∈Set.range ι then .inr h.choose else .inl (.inr ((rot i).symm d),i)

theorem reserve_color (ι : T ↪ Fin m) (i : Fin n) (d : Fin m) :
    tint ι (reserve ι i d) = d := by
  unfold reserve
  split
  · rename_i h
    exact h.choose_spec
  · exact (rot i).apply_symm_apply d

theorem reserve_extra (ι : T ↪ Fin m) (i : Fin n) (t : T) :
    Sum.inr t ∈ Set.range (reserve ι i) := by
  refine ⟨ι t,?_⟩
  unfold reserve
  split
  · rename_i h
    exact congrArg Sum.inr (ι.injective h.choose_spec)
  · rename_i h
    exact (h ⟨t,rfl⟩).elim

def recv (k : Bucket m) (i : Fin n) : Pad m n T := Sum.inl (k,i)

theorem actual_slices (ι : T ↪ Fin m) (hw : m≤2*n) (s : Option (Pad m n T) → ℂ)
    (hs : Function.Injective s) :
    ∃ v w, Submodule.span ℂ (Set.range (sharedRel v))=⊤ ∧
      Submodule.span ℂ (Set.range (sharedRel w))=⊤ ∧
      (∀ k, Slice (tint ι) (recv k) s s v w) ∧ (∀ k, Slice (tint ι) (recv k) s s w v) := by
  let i : Fin n := ⟨0,by have := NeZero.pos m;omega⟩
  apply simultaneous
  intro k
  obtain ⟨v,hv⟩ := witness k hw (tint ι) (fun _ => rfl)
    (reserve ι i) (reserve_color ι i) (reserve_extra ι i) s s hs hs
  exact ⟨v,base,hv⟩

#print axioms simultaneous
#print axioms actual_slices
end
end RectangularH3.OneSided.Many.Symmetric
