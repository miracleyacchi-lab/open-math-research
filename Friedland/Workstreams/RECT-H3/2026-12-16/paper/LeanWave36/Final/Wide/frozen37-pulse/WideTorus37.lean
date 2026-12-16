import WidePropagation37
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

/-! Vanishing for simultaneous horizontal/vertical selected equations
on the discrete torus. No divisibility between the periods is needed. -/
namespace RectangularH3.Wide29.Pulse
variable {b c r s : ℕ}

theorem rotate_axis (hb : 0<b) (u : ℕ) :
    finRotate b (axis hb u)=axis hb (u+1) := by
  cases b with
  | zero => omega
  | succ n =>
    apply Fin.ext
    rw [coe_finRotate]
    have h : (u+1)%(n+1)=(u%(n+1)+1)%(n+1) := (Nat.mod_add_mod _ _ _).symm
    change (if axis hb u=Fin.last n then 0 else u%(n+1)+1)=(u+1)%(n+1)
    rw [h]
    by_cases hi : axis hb u=Fin.last n
    · have he : u%(n+1)=n := congrArg Fin.val hi
      rw [if_pos hi,he,Nat.mod_self]
    · have he : u%(n+1)≠n := fun e => hi (Fin.ext e)
      have hl := Nat.mod_lt u hb
      rw [if_neg hi,Nat.mod_eq_of_lt (show u%(n+1)+1<n+1 by omega)]

theorem reach (hb : 0<b) (p : Fin b) :
    axis hb (((finRotate b).symm p).val+1)=p := by
  have e : axis hb ((finRotate b).symm p).val=(finRotate b).symm p :=
    Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
  rw [←rotate_axis,e,Equiv.apply_symm_apply]

theorem torus (hb : 0<b) (hc : 0<c) (hr : r≤b) (hs : s≤c)
    (hv : b*c≤r*c+s*b) (T : Fin b → Fin c → ℂ)
    (h : ∀ (t : Fin r) (v : Fin c),
      T (hit hb t) v=2*T (finRotate b (hit hb t)) (finRotate c v))
    (h' : ∀ (u : Fin b) (t : Fin s),
      T u (hit hc t)=3*T (finRotate b u) (finRotate c (hit hc t))) :
    ∀ u v, T u v=0 := by
  intro u v
  let g : Fin b × Fin c → ℝ := fun p => Complex.normSq (T p.1 p.2)
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ g
    ⟨(u,v),Finset.mem_univ _⟩
  let i := ((finRotate b).symm p.1).val
  let j := ((finRotate c).symm p.2).val
  let f := fun n => T (axis hb (i+n)) (axis hc (j+n))
  have h₁ : f 1=T p.1 p.2 := by unfold f i j;rw [reach,reach]
  have hm : Complex.normSq (f 0)≤Complex.normSq (f 1) := by
    rw [h₁]
    exact hp (axis hb (i+0),axis hc (j+0)) (Finset.mem_univ _)
  have hx (n : ℕ) (hn : mark b r (i+n)) : f n=2*f (n+1) := by
    obtain ⟨t,ht⟩ := covers hb hn
    have e := h t (axis hc (j+n))
    rw [ht,rotate_axis,rotate_axis,Nat.add_assoc i,Nat.add_assoc j] at e
    exact e
  have hy (n : ℕ) (hn : mark c s (j+n)) : f n=3*f (n+1) := by
    obtain ⟨t,ht⟩ := covers hc hn
    have e := h' (axis hb (i+n)) t
    rw [ht,rotate_axis,rotate_axis,Nat.add_assoc i,Nat.add_assoc j] at e
    exact e
  have hz := descend hb hc hr hs hv i j f hx hy hm
  have he : Complex.normSq (T u v)≤Complex.normSq (T p.1 p.2) :=
    hp (u,v) (Finset.mem_univ _)
  rw [←h₁,hz,Complex.normSq_zero] at he
  by_contra h₀
  exact (not_lt_of_ge he) (Complex.normSq_pos.mpr h₀)

#print axioms rotate_axis
#print axioms reach
#print axioms torus
end RectangularH3.Wide29.Pulse
