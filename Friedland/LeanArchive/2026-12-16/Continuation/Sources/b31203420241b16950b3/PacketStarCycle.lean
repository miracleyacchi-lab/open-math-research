import PacketStarAlign
import PacketPrimary

/-!
# One common cyclic layout for all target charts

The three groups of a target are g, πg, π²g. Every label moves first
toward its immediate predecessor and then toward its second predecessor.
-/
namespace RectangularH3.Packet.Star

noncomputable section
variable {a m r : ℕ} (ρ : Fin a × Fin m ≃ Fin r)

def cycle (g : Fin a) : Groups m r where
  src i := ρ (finRotate a (finRotate a g),i)
  full i := ρ (finRotate a g,i)
  part i := ρ (g,i)

theorem cycle_inj (ha : 3≤a) (g : Fin a) :
    Function.Injective (cycle ρ g).triple := by
  have h (j : Fin a) : Function.Injective (fun i : Fin m => ρ (j,i)) :=
    fun _ _ hx => (Prod.mk.inj (ρ.injective hx)).2
  have hsep {i j : Fin a} (hij : j ≠ i) (p q : Fin m) : ρ (i,p) ≠ ρ (j,q) :=
    fun he => hij (Prod.mk.inj (ρ.injective he)).1.symm
  apply Function.Injective.sumElim
  · exact (h g).sumElim (h _) (hsep (rotate_ne ha g).1)
  · exact h _
  intro p q
  cases p with
  | inl l => exact hsep (rotate_ne ha g).2 l q
  | inr l => exact hsep (rotate_ne ha (finRotate a g)).1 l q

theorem cycle_common (t : Fin m → ℂ) (u : ℕ) :
    ∃ (x f : ListOf r a) (s : Fin r → ℂ) (V : ListOf r a), ∀ g,
      Aligned (cycle ρ g) t u x f s V (axis g) := by
  let π := finRotate a
  let x : ListOf r a := fun l => axis (ρ.symm l).1
  let f : ListOf r a := fun l => axis (π.symm (ρ.symm l).1)
  let s : Fin r → ℂ := fun l => t (ρ.symm l).2
  let V : ListOf r a := fun l => s l ^ u • axis (π.symm (π.symm (ρ.symm l).1))
  refine ⟨x,f,s,V,fun g => ?_⟩
  constructor <;> intros <;> simp only [cycle,x,f,s,V,π,Equiv.symm_apply_apply]

end
#print axioms cycle_inj
#print axioms cycle_common
end RectangularH3.Packet.Star
