import BilPencil28
import BilRows28

/-! Realize both directions for a common pair of middle families. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open scoped BigOperators
variable {l m b k D J : ℕ} {P : Type*} [Fintype P]

theorem lin_read (e : ℂ) (y Y f : P → ℂ) :
    read (y+e • Y) f = read y f+e*read Y f := by
  simp [read,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem lin_sample (e : ℂ) (z : Fin l → ℂ) (y Y : P → ℂ) (f : Fin l → P → ℂ) :
    sample z (y+e • Y) f = sample z y f+e*sample z Y f := by
  simp only [sample,lin_read,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm])

variable (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) (u : ℕ) (y Y : Fin m → P → ℂ)

theorem system_affine (e : ℂ) (v : Input l m P) :
    system t z u (y+e • Y) (Y+e • y) v=system t z u y Y v+e • system t z u Y y v := by
  funext a
  rcases a with ⟨r,i⟩|i|i|⟨i,j⟩ <;>
    simp [system,coord_eval,row0_eval,row1_eval,lin_read,lin_sample] <;> ring

theorem both (h : Bilateral t z u y Y) : ∃ y' Y' : Fin m → P → ℂ,
    Bilateral t z u y' Y' ∧ Bilateral t z u Y' y' := by
  classical
  obtain ⟨e,h₀,h₁⟩ := reverse_pencil (system t z u y Y) (system t z u Y y)
    ((bilateral_iff t z u y Y).mp h)
  exact ⟨y+e • Y,Y+e • y,(bilateral_iff _ _ _ _ _).mpr
    (fun v hv => h₀ v ((system_affine t z u y Y e v).symm.trans hv)),
    (bilateral_iff _ _ _ _ _).mpr (fun v hv => h₁ v ((system_affine t z u Y y e v).symm.trans hv))⟩

theorem separates_middle (h : Bilateral t z u y Y) (hm : 0<m)
    (f : P → ℂ) (hf : ∀ i, read (y i) f=0) : f=0 := by
  have hz := (h 0 0 (fun _ => f) (by simp [read]) (by simp [sample,read])
    (by simp [sample,read]) (by intro i j; rw [hf]; simp [sample,read])).2.2
  exact congrFun hz ⟨0,hm⟩

theorem both_realized (H : Shape b k l m D J) (hd : 0<D) :
    ∃ (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ)
      (y Y : Fin m → Seat b k l m J → ℂ),
      Function.Injective t ∧ Bilateral t z (length m l) y Y ∧ Bilateral t z (length m l) Y y := by
  obtain ⟨s,r,v,w,hi,h⟩ := realized_shape H hd
  obtain ⟨v',w',ha,hb⟩ := both s r _ v w h
  exact ⟨s,r,v',w',hi,ha,hb⟩

#print axioms both
#print axioms separates_middle
#print axioms both_realized
end
end RectangularH3.Four.Bins.Shape.Opposite
