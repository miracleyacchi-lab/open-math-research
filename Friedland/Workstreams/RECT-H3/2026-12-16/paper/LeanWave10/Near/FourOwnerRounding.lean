import PlateauEndpoint
namespace RectangularH3.FourOwner
open scoped Nat

theorem one_quarter_rounding {A B D V : ℕ} (hA : 0<A) (hD : 0<D) (hV : V<D)
    (h : A*D=4*B+V) :
    B ⌈/⌉ D = A ⌈/⌉ 4 := by
  let q := A ⌈/⌉ 4
  have hq : 0<q := by
    by_contra! hh
    have he : q=0 := by omega
    have hh' := (ceilDiv_le_iff_le_mul (by decide : 0<4)).1 (show A ⌈/⌉ 4 ≤ q from le_rfl)
    rw [he,Nat.mul_zero] at hh'
    omega
  rcases (ceil_eq_iff (by decide : 0<4) hq).1 (show A ⌈/⌉ 4=q from rfl) with ⟨hlo,hhi⟩
  apply (ceil_eq_iff hD hq).2
  constructor
  · have hh := Nat.mul_le_mul_right D (show 4*(q-1)+1≤A by omega)
    rw [Nat.add_mul,Nat.one_mul,h] at hh
    have hh' : (4*(q-1))*D = 4*(D*(q-1)) := by ring
    rw [hh'] at hh
    omega
  · have hh := Nat.mul_le_mul_right D hhi
    rw [h,show (4*q)*D = 4*(D*q) by ring] at hh
    omega

/-- Uniform exact rounding in the paper's four-owner branch. -/
theorem critical_rounding {a b c t : ℕ} (h : Strict a b c) (ht : c=L a b+t)
    (htp : 0<t) (hw : (a*t-1)*(2*a-4+t)<2*b) :
    expected a b c = (a*(2*b+t)) ⌈/⌉ 4 := by
  have ha := h.first
  have hb := h.ordered₁
  have hL : L a b+2=a+b := by unfold L; omega
  have hD : a+b+c-2=2*b+(2*a-4+t) := by omega
  have hAP : 0<a*t := Nat.mul_pos (by omega) htp
  have hv := Nat.add_lt_add_right hw (2*a-4+t)
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hAP] at hv
  unfold expected
  apply one_quarter_rounding (V:=a*t*(2*a-4+t)) (Nat.mul_pos (by omega) (by omega)) (by omega) (by omega)
  obtain ⟨u,rfl⟩ : ∃ u, a=4+u := ⟨a-4,by omega⟩
  rw [hD]
  have hc' : c=2+u+b+t := by omega
  have hu : 2*(4+u)-4+t=4+2*u+t := by omega
  rw [hc',hu]
  ring

theorem sufficient_width {a b t : ℕ} (ha : 4≤a) (ht : 0<t)
    (hw : (a*t-1)*(2*a-4+t)<2*b) :
    (t=1 ∧ 8≤b) ∨ (2≤t ∧ 3*t+8≤b) := by
  by_cases ht1 : t=1
  · left
    subst t
    have q := (Nat.mul_le_mul (show 3≤a*1-1 by omega)
      (show 5≤2*a-4+1 by omega))
    omega
  · right
    have h2 : 2≤t := by omega
    refine ⟨h2,?_⟩
    have hq := (Nat.mul_le_mul (show 7≤a*t-1 by
      have hh := Nat.mul_le_mul ha h2
      omega) (show 4+t≤2*a-4+t by omega))
    omega

#print axioms one_quarter_rounding
#print axioms critical_rounding
#print axioms sufficient_width
end RectangularH3.FourOwner
