import OrbitPolynomial28
import LiftSymmetry28

/-! The common marked-factor orbit, with every selected label fixed. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b r p N : ℕ}

def outsideGroup28 (out : Fin N ↪ Fin r) : Subgroup (Equiv.Perm (Fin r)) where
  carrier := {τ | ∀ i ∉ Set.range out, τ i = i}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh i hi
    change g (h i) = i
    rw [hh i hi,hg i hi]
  inv_mem' := by
    intro g hg i hi
    exact g.symm_apply_eq.mpr (hg i hi).symm

noncomputable instance outsideFinite28 (out : Fin N ↪ Fin r) :
    Fintype (outsideGroup28 out) := Fintype.ofFinite _

def action28 (out : Fin N ↪ Fin r) (a b : ℕ) (g : outsideGroup28 out) :
    Equiv.Perm (Marks25 r a b) := permuteMarks28 a b g.val

theorem orbit_separate28 (out : Fin N ↪ Fin r)
    (z : Marks25 r a b → ℂ) (hi : LinearIndependent ℂ (Radial25 z)) :
    ∃ D : MvPolynomial (Marks25 r a b) ℂ, eval z D = 1 ∧
      ∀ g : outsideGroup28 out, g ≠ 1 → eval (z ∘ action28 out a b g) D = 0 := by
  apply orbit_delta28 (action28 out a b) z
  intro g hg he
  apply hg
  apply Subtype.ext
  apply Equiv.ext
  intro i
  apply hi.injective
  change Radial25 (z ∘ action28 out a b g) i = Radial25 z i
  rw [he]

def average28 (out : Fin N ↪ Fin r) (D f : MvPolynomial (Marks25 r a b) ℂ) :
    MvPolynomial (Marks25 r a b) ℂ := orbit_sum28 (action28 out a b) D f

theorem average_fixed28 (out : Fin N ↪ Fin r)
    (D f : MvPolynomial (Marks25 r a b) ℂ) (z : Marks25 r a b → ℂ) (g : outsideGroup28 out) :
    eval (z ∘ action28 out a b g) (average28 out D f) = eval z (average28 out D f) :=
  equivariant_orbit28 (action28 out a b) (fun _ _ => rfl) D f z g

theorem average_stable28 (out : Fin N ↪ Fin r)
    (t : Fin p → Fin r) (ht : ∀ l, t l ∉ Set.range out)
    (D : MvPolynomial (Marks25 r a b) ℂ)
    (u : Fin p → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (v : Fin p → Fin b → MvPolynomial (Marks25 r a b) ℂ) :
    StableLifts28 out (fun l => liftSection28 (t l)
      (fun k => average28 out D (u l k)) (fun j => average28 out D (v l j))) := by
  intro τ hτ
  let g : outsideGroup28 out := ⟨τ,hτ⟩
  refine ⟨1,one_ne_zero,?_⟩
  intro z _ l
  let Y := fun l => liftSection28 (t l) (fun k => average28 out D (u l k))
    (fun j => average28 out D (v l j))
  have he : sectionValue28 (z ∘ action28 out a b g) (Y l) = sectionValue28 z (Y l) := by
    funext j k
    simp only [Y,sectionValue28,liftSection28,map_add,map_mul,eval_X,average_fixed28]
    change z (τ (t l),Sum.inr j) * _ + _ * z (τ (t l),Sum.inl k) = _
    rw [hτ (t l) (ht l)]
  change sectionValue28 (z ∘ action28 out a b g) (Y l) ∈ selectedRadials28 out z ⊔
    Submodule.span ℂ (Set.range (fun l => sectionValue28 z (Y l)))
  rw [he]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self l))

theorem average_lift28 (out : Fin N ↪ Fin r)
    (i : Fin r) (hi : i ∉ Set.range out) (D : MvPolynomial (Marks25 r a b) ℂ)
    (u : Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (v : Fin b → MvPolynomial (Marks25 r a b) ℂ) (z : Marks25 r a b → ℂ) :
    sectionValue28 z (liftSection28 i (fun k => average28 out D (u k))
      (fun j => average28 out D (v j))) =
    ∑ g : outsideGroup28 out, eval (z ∘ action28 out a b g) D •
      sectionValue28 (z ∘ action28 out a b g) (liftSection28 i u v) := by
  funext j k
  simp only [sectionValue28,liftSection28,map_add,map_mul,eval_X,average28,eval_orbit28,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  have hg : g.val i = i := g.property i hi
  have he (w : Fin a ⊕ Fin b) : (z ∘ action28 out a b g) (i,w) = z (i,w) := by
    change z (g.val i,w) = _
    rw [hg]
  simp only [he]
  ring

#print axioms orbit_separate28
#print axioms average_fixed28
#print axioms average_stable28
#print axioms average_lift28
end
end RectangularH3.FortyEight
