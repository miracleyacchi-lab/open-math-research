import OddRename29
import OddGrid29
import FlexLock29

/-! The full two-capacity theorem with one extra opposing label.
No divisibility, guard-position or parity cut on either skeleton. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
noncomputable section
open scoped BigOperators
variable {b k l m n D J : ℕ}

theorem one_list (H : Flex b k l m D J) (s : ℕ) (hB : b=k+1+s) (hn : n=k+2+2*s) :
    ∃ (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) (u : ℕ),
      Function.Injective t ∧ ∀ T : Fin n → ℂ, Function.Injective T →
        ∃ (y : Fin m → Fin b → ℂ) (Y : Fin n → Fin b → ℂ), Dual t T z u y Y := by
  classical
  obtain ⟨S⟩ := Flex.arrange H
  obtain ⟨t,z,y,w,Q,hi,hy,hw,hs⟩ := S.layout H
  refine ⟨t,z,S.size+1,hi,fun T hiT => ?_⟩
  obtain ⟨Q',Y,hs',hp⟩ := opposite t T z y w _ s ((S.seat_card H).trans hB) hn hiT Q hs
  let d : S.Seat b ≃ Fin b := Fintype.equivFinOfCardEq (S.seat_card H)
  exact ⟨_,_,rename d (dual_lift t T z y w _ Y Q' hy hw hs' hp)⟩

theorem from_flex {K L D' J' c : ℕ} (H : Flex b k l m D J) (H' : Flex b K L n D' J')
    (s r : ℕ) (hB : b=k+1+s) (hn : n=k+2+2*s)
    (hB' : b=K+1+r) (hm : m=K+2+2*r) (hc : c=n+l) (hc' : c=m+L) :
    GridSpan 4 b c (m+n) := by
  obtain ⟨t,z,u,hi,hu⟩ := one_list H s hB hn
  obtain ⟨T,z',v,hiT,hv⟩ := one_list H' r hB' hm
  obtain ⟨y,Y,hy⟩ := hu T hiT
  obtain ⟨q,p,hq⟩ := hv t hi
  exact from_independent t T u v y Y z z' p q hi hiT H.positive H'.positive hy hq
    (Fintype.card_fin b) hc hc'

theorem ordinary {c : ℕ} (hb : b=k+D+1) (hm : m=b+D) (hc : c=m+1+l)
    (hd : 0<D) (hk : D+2≤k) (hl : D+2≤l) (hl' : l≤m)
    (h : k*l≤(D+2)*m) (h' : (k+1)*(l+1)≤(D+3)*(m+1)) :
    GridSpan 4 b c (2*m+1) := by
  have lo : m<k*l := by
    nlinarith [Nat.mul_le_mul_left k hl,Nat.mul_le_mul_right (D+1) hk]
  obtain ⟨J,H⟩ := Flex.pick (b:=b) (D:=D) (by omega) hl' (by omega) hm (by omega) lo h
  have lo' : m+1<(k+1)*(l+1) := by nlinarith
  obtain ⟨J',H'⟩ := Flex.pick (b:=b) (D:=D+1) (l:=l+1) (m:=m+1) (k:=k+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) lo' h'
  rw [show 2*m+1=m+(m+1) by omega]
  exact from_flex H H' D (D-1) (by omega) (by omega) (by omega) (by omega) hc (by omega)

#print axioms one_list
#print axioms from_flex
#print axioms ordinary
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym
