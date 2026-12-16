import ShearSharp34
import ShearCompletePrice33

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

/-- The sharp budget repaired by an actual four-plane head even when q>a.
This first terminal uses the separate rounded costs from the previous
chart; the choice of local chart is not built into the join lemma. -/
theorem sharp_grid {a b c r q : ℕ} (ha : 4≤a) (hab : a≤b) (hc : L a b<c)
    (hr : r=expected a b c) (hqa : a<q) (hs : 4≤2*a-q)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r)
    (hprice : expense (2*a-q) (q-a) (b-q)≤r)
    (hfit : Ready29 a b c q r ∨ (3*a≠2*q+5 ∧ 3*a≠2*q+8) ∨ tailCost a b q≤r) :
    GridSpan a b c r := by
  obtain ⟨hb,hmax,_⟩ := long_limits ha hab hc hr hm
  by_cases ready : Ready29 a b c q r
  · exact rounded_grid hab (by unfold L at hc;omega) hqa hb hmax.le hs hcost hm ready hprice
  apply sharp_price ha hab hc hr hqa hmax hcost ready (hfit.resolve_left ready)
  let s := 2*a-q
  let d := q-a
  have hq : q=s+2*d := by unfold s d;omega
  have hA : a=s+d := by unfold s d;omega
  refine ⟨Owner s d,inferInstance,dir,?_,?_⟩
  · rw [card_owner,←hq]
  exact rounded_local (s:=s) (d:=d) (f:=b-q) hs (by unfold d s;omega : d≤s)
    hA (by rw [←hq];omega) hprice

theorem fails33_sharp {a b c r q : ℕ} (hr : r=expected a b c) (hodd : c%2=1)
    (hL : 1<L a b) (hqa : a<q) (hc : 1<c) (he : 3*(a*b)+1=3*r+q*L a b)
    (hm : 3*r=c*q+1) (hbad : ¬Ready29 a b c q r)
    (H' : 2*r+a*L a c<2*(a*c)) (H'' : 2*r+b*L b c<2*(b*c)) :
    ¬Certified33 a b c := by
  have unique {p : ℕ} (hco : 3*(a*b)≤3*r+p*L a b) (hM : c*p≤3*r) : p=q := by
    by_cases h1 : q≤p
    · by_contra hne
      have hh := Nat.mul_le_mul_left c (show q+1≤p by omega)
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    have hh := Nat.mul_le_mul_right (L a b) (show p+1≤q by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  have alt {a b c : ℕ} (C : 2*r+a*L a b<2*(a*b)) : ¬Gate33 a b c r := by
    intro hg
    obtain ⟨_,_,_,_,_,hx,_,hco,_⟩ := gate_iff33.mp hg
    have hi := Nat.mul_le_mul_right (L a b) hx
    rw [Nat.mul_assoc,Nat.mul_assoc 3] at hi
    omega
  have hh := Nat.mul_le_mul_right (L a b) (show a+1≤q by omega)
  rw [Nat.add_mul,Nat.one_mul] at hh
  have hq : q%3=2 := by unfold Ready29 at hbad;omega
  subst r
  rintro ((h|h|h|h)|h|h|h)
  · exact fails31 rfl hodd (by omega) H' H'' h
  · obtain ⟨_,_,p,_,_,_,_,hp,hco,hM⟩ := gate_iff32.mp h
    have := unique hco hM
    omega
  · exact no_shear32_alt H' h
  · exact no_shear32_alt H'' h
  · obtain ⟨_,_,p,_,_,_,_,hco,hM,hR,_⟩ := gate_iff33.mp h
    exact hbad (unique hco hM ▸ hR)
  · exact alt H' h
  · exact alt H'' h

#print axioms sharp_grid
#print axioms fails33_sharp
end RectangularH3.ShortPencil.Steiner.Directed.Shear
