import PairMarked39

/-! Independent nonempty opens for the two extra columns.
A free external first factor can specialize to any existing marked factor
in one witness. The generic locus imposes no such identification. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open Matrix MvPolynomial
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {I J K L R S A B C U V : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C]
variable [Fintype U] [Fintype V]

def adjoin40 {α β σ : Type} (f : α ↪ σ) (g : β ↪ σ) (sep : ∀ i j, f i ≠ g j) : α ⊕ β ↪ σ where
  toFun := Sum.elim f g
  inj' := by
    rintro (i|j) (i'|j') h
    · exact congrArg Sum.inl (f.injective h)
    · exact (sep i j' h).elim
    · exact (sep i' j h.symm).elim
    · exact congrArg Sum.inr (g.injective h)

def outMat {F : Type} [Mul F] [Zero F]
    (p : Par I J K R A B C → F) (v : K → F) (w : I → F) (e : C) :
    Matrix (Row I J K) (Col I J K R A B C ⊕ Unit) F
  | row, .inl col => matrix p row col
  | (i,j,k), .inr _ => w i * y p (.inr (.inr e)) j * v k

theorem generic_out {σ : Type} (f : Par I J K R A B C ↪ σ) (g : I ↪ σ)
    (sep : ∀ t i, f t ≠ g i) {d e : C} (h : Extra I J K R A B C d e) :
    Contact.Generic (fun p : σ ⊕ K → ℂ =>
      Function.Surjective (outMat ((p ∘ Sum.inl) ∘ f) (p ∘ Sum.inr) ((p ∘ Sum.inl) ∘ g) e).mulVec) := by
  let xvar : σ ⊕ K → MvPolynomial (σ ⊕ K) ℂ := MvPolynomial.X
  let m := outMat ((xvar ∘ Sum.inl) ∘ f) (xvar ∘ Sum.inr) ((xvar ∘ Sum.inl) ∘ g) e
  have he (p : σ ⊕ K → ℂ) : m.map (eval p) =
      outMat ((p ∘ Sum.inl) ∘ f) (p ∘ Sum.inr) ((p ∘ Sum.inl) ∘ g) e := by
    ext row col
    rcases row with ⟨i,j,k⟩
    rcases col with (⟨r,u|v|w⟩|⟨a,u⟩|⟨b,v⟩|⟨c,w⟩)|t
    all_goals simp only [m, xvar, Matrix.map_apply, outMat,matrix,x,y,z,Function.comp_apply]
    all_goals first | (split <;> simp) | simp
  have hm : ∃ p : σ ⊕ K → ℂ, Function.Surjective (m.map (eval p)).mulVec := by
    obtain ⟨q,v,hq⟩ := h
    obtain ⟨p,hp⟩ := extend_parameter (adjoin40 f g sep) (Sum.elim q (x q (.inr (.inr d))))
    have hf : p ∘ f = q := funext fun i => congrFun hp (.inl i)
    have hg : p ∘ g = x q (.inr (.inr d)) := funext fun i => congrFun hp (.inr i)
    refine ⟨Sum.elim p v,?_⟩
    rw [he]
    change Function.Surjective (outMat (p ∘ f) v (p ∘ g) e).mulVec
    rw [hf,hg]
    have eq : outMat q v (x q (.inr (.inr d))) e = extraMat q v d e := by
      ext row col
      rcases row with ⟨i,j,k⟩
      cases col <;> rfl
    rw [eq]
    exact hq
  simpa only [he] using Contact.generic_surjective m hm

def spareX40 (d : B) : I ↪ Par I J K R A B C where
  toFun := fun i => .inl (.inr (.inl d),i)
  inj' := by intro i j h; cases h; rfl

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R] [Fintype S]
    [Fintype A] [Fintype B] [Fintype C] [Fintype U] [Fintype V] in
theorem outside_left (d : V) (t : Par I J K R A B (C ⊕ S)) (i : I) :
    (injLeft t : Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C) ≠ spareX40 (.inr d) i := by
  rcases t with ⟨r|b|c|s,j⟩|t|t <;> intro e <;> cases e

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R] [Fintype S]
    [Fintype A] [Fintype B] [Fintype C] [Fintype U] [Fintype V] in
theorem outside_right (d : B) (t : Par I J L S U V (C ⊕ R)) (i : I) :
    (injRight t : Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C) ≠ spareX40 (.inl d) i := by
  rcases t with ⟨s|v|c|r,j⟩|t|t <;> intro e <;> cases e

#print axioms generic_out
#print axioms outside_left
#print axioms outside_right
end
end RectangularH3.Split26.Pair39
