import SplitFin26

/-! Two-label specialisation. Finiteness sizes are kept out of the
linear-algebraic statements; the actual matrix is Split26.matrix. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open Matrix MvPolynomial
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
variable {I J K L R S A B C U V D : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C]
variable [Fintype U] [Fintype V] [Fintype D]

theorem generic_pull {σ : Type} (f : Par I J K R A B C → σ)
    (h : ∃ p : σ → ℂ, At (p ∘ f)) :
    Contact.Generic (fun p : σ → ℂ => At (p ∘ f)) := by
  have hh : ∃ p : σ → ℂ, Function.Surjective (((Mat f).map (eval p)).mulVec) := by
    obtain ⟨p,hp⟩ := h
    exact ⟨p, by rw [map_eval]; exact hp⟩
  simpa only [map_eval, At] using Contact.generic_surjective (Mat f) hh

theorem extend_parameter {α β : Type} (e : α ↪ β) (q : α → ℂ) :
    ∃ p : β → ℂ, p ∘ e = q := by
  refine ⟨Function.extend e q (fun _ => 0), ?_⟩
  funext i
  exact e.injective.extend_apply q (fun _ => 0) i

theorem jointly {σ : Type} (f : Par I J K R A B (C ⊕ S) → σ)
    (g : Par I J L S U V (C ⊕ R) → σ)
    (hf : ∃ p : σ → ℂ, At (p ∘ f)) (hg : ∃ p : σ → ℂ, At (p ∘ g)) :
    ∃ p : σ → ℂ, At (p ∘ f) ∧ At (p ∘ g) := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact ((generic_pull f hf).and (generic_pull g hg)).nonempty

theorem at_split
    (p : Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C → ℂ)
    (h : At (p ∘ injLeft)) (g : At (p ∘ injRight)) : At (zeroInactive p) :=
  glue_by_equiv rowSplit colSplit _ _ _ h g
    (left_left p) (left_right p) (right_left p) (right_right p)

theorem at_ab {p : Par I J K R A B C → ℂ} (h : At p) : At (p ∘ parAB) := by
  refine reindex_surj rowAB colAB _ _ h ?_
  rintro ⟨j,i,k⟩ (⟨r,u|v|w⟩|⟨b,v⟩|⟨a,u⟩|⟨c,w⟩) <;>
    simp [rowAB,colAB,parAB,matrix,x,y,z,mul_comm]

theorem at_bc {p : Par I J K R A B C → ℂ} (h : At p) : At (p ∘ parBC) := by
  refine reindex_surj rowBC colBC _ _ h ?_
  rintro ⟨i,k,j⟩ (⟨r,u|v|w⟩|⟨a,u⟩|⟨c,w⟩|⟨b,v⟩) <;>
    simp [rowBC,colBC,parBC,matrix,x,y,z,mul_comm]

theorem columns {M N P : Type} [Fintype N] [Fintype P]
    (m : Matrix M N ℂ) (n : Matrix M P ℂ) (f : N → P)
    (h : Function.Surjective m.mulVec)
    (e : ∀ i j, m i j = n i (f j)) : Function.Surjective n.mulVec := by
  classical
  let w : Matrix P N ℂ := fun i j => if i = f j then 1 else 0
  have eq : n * w = m := by
    ext i j
    change (∑ t : P, n i t * (if t = f j then 1 else 0)) = m i j
    simp [mul_ite, e]
  intro y
  obtain ⟨v,hv⟩ := h y
  exact ⟨w.mulVec v, by rw [Matrix.mulVec_mulVec, eq]; exact hv⟩

def skipC (e : C ↪ D) : Par I J K R A B C ↪ Par I J K R A B D :=
  .sumMap (.prodMap (.sumMap (.refl _) (.sumMap (.refl _) e)) (.refl _))
    (.sumMap (.prodMap (.sumMap (.refl _) (.sumMap (.refl _) e)) (.refl _)) (.refl _))

def subC (e : C ↪ D) : Col I J K R A B C → Col I J K R A B D
  | .inl t => .inl t
  | .inr (.inl t) => .inr (.inl t)
  | .inr (.inr (.inl t)) => .inr (.inr (.inl t))
  | .inr (.inr (.inr (v,k))) => .inr (.inr (.inr (e v,k)))

theorem keepC {p : Par I J K R A B D → ℂ} (e : C ↪ D) (h : At (p ∘ skipC e)) :
    At p := by
  refine columns _ _ (subC e) h ?_
  rintro ⟨i,j,k⟩ (⟨r,u|v|w⟩|⟨a,u⟩|⟨b,v⟩|⟨c,w⟩) <;> rfl

#print axioms jointly
#print axioms at_split
#print axioms keepC

end
end RectangularH3.Split26.Pair39
