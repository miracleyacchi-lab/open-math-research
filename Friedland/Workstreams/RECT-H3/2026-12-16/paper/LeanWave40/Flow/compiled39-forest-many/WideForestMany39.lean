import WideForestManyBill39
import WideForestManyCells39
import WideForestAll39

/-! One extra positive multiplicity m≥j/2 suffices alongside unit
cells. m may be fixed once for a given j; no residue class of b or c
needs its own auxiliary multiplicity. -/
namespace RectangularH3.Wide29.Forest39.Many
open Middle34
variable {s j R n c b δ l m : ℕ}

theorem mixed (hj : 2≤j) (ht : 2*j<s+2)
    (hr : R+j*s+δ=(s+2-j)*b)
    (hd : 1≤δ) (hu : δ≤j*s) (hl : 2≤l) (hb : (δ+2)*l≤b)
    (hm : m≤j) (hm' : j≤2*m) (hdm : m≤δ)
    (charge : (s+2-j)*δ≤j*n) (bill : j*c+n≤R) (room : n*l≤c)
    (G : ∀ q, l≤q → q≤(b+s)/δ → Scaled (s+2) q (j*q+1) 1 (q-s))
    (M : ∀ q, l≤q → q≤m*(b+s)/δ → Scaled (s+2) q (j*q+m) 1 (q-s)) :
    GridSpan (s+2) b c R := by
  let x := n/m
  let t := n%m
  have hm₀ : 1≤m := by omega
  have ht₀ : t<m := Nat.mod_lt _ hm₀
  have split : x*m+t=n := by
    rw [Nat.mul_comm,Nat.add_comm];exact Nat.mod_add_div _ _
  have h₁ := Nat.le_mul_of_pos_right x hm₀
  have low := (Nat.mul_le_mul_right l (show x+t≤n by omega)).trans room
  have high := group_height hj hd hu hm' (show t≤s by omega) split hr bill charge
  have e : l≤(b+s)/δ := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm]
    have := Nat.mul_le_mul_right l (show δ≤δ+2 by omega)
    omega
  have f : l≤m*(b+s)/δ := e.trans (Nat.div_le_div_right
    (Nat.le_mul_of_pos_left _ hm₀))
  obtain ⟨u,v,h₁,h₂,h₃,h₄,h₅⟩ := distribute low high f e
  have left := running hj ht hr hd hl hb hm hdm hm₀ h₁ h₂ M
  have right := running (m:=1) hj ht hr hd hl hb (by omega) hd (by decide) h₃
    (by rwa [Nat.one_mul]) (by rw [Nat.one_mul];exact G)
  have r := left.add right
  rw [show j*u+x*m+(j*v+t*1)=j*c+n by rw [←h₅,←split];ring,h₅] at r
  exact r.grid bill

theorem funded (H : Strict (s+2) b c) (hj : 2≤j) (ht : 2*j<s+2)
    (he : deficit (s+2) b c=j*(b+s)+δ)
    (hd : 1≤δ) (hu : δ≤j*s) (hl : 2≤l) (hb : (δ+2)*l≤b)
    (hm : m≤j) (hm' : j≤2*m)
    (charge : (s+2-j)*δ≤j*(expected (s+2) b c-j*c))
    (G : ∀ q, l≤q → Scaled (s+2) q (j*q+1) 1 (q-s))
    (M : ∀ q, l≤q → Scaled (s+2) q (j*q+m) 1 (q-s)) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  obtain ⟨hr,hv,hx⟩ := Joint38.actual H ht he
  obtain ⟨hn,_,h₁⟩ := labels hd H.ordered₂ hb hv hx
  by_cases small : δ<m
  · have e := Nat.mod_lt (b+s) (show 0<δ by omega)
    exact tail H hj ht he hd hl hb (by omega) charge (fun q a _ => G q a)
  exact mixed hj ht hr hd hu hl hb hm hm' (by omega) charge hn.le h₁
    (fun q a _ => G q a) (fun q a _ => M q a)

theorem all_layers (H : Strict (s+2) b c) (hj : 2≤j) (ht : 2*j<s+2)
    (he : deficit (s+2) b c=j*(b+s)+δ)
    (hd : 1≤δ) (hu : δ≤j*s) (hl : 2≤l) (hb : (j*s+2)*l≤b)
    (hm : m≤j) (hm' : j≤2*m) (wide : j*(2*(s+2)*s*s)≤b)
    (G : ∀ q, l≤q → Scaled (s+2) q (j*q+1) 1 (q-s))
    (M : ∀ q, l≤q → Scaled (s+2) q (j*q+m) 1 (q-s)) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  obtain ⟨hr,hv,hx⟩ := Joint38.actual H ht he
  have lb := (Nat.mul_le_mul_right l (show δ+2≤j*s+2 by omega)).trans hb
  obtain ⟨hn,hc,_⟩ := labels hd H.ordered₂ lb hv hx
  have wide' : (s+2)*δ*(j*s+δ)≤1*j*b := by
    calc
      _ ≤ j*j*(2*(s+2)*s*s) := wide_charge hu le_rfl
      _ = 1*j*(j*(2*(s+2)*s*s)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ wide
  have a := affordable (Nat.sub_add_cancel (by omega)) hd hr hn hc (fun _ d => d) wide'
  exact funded H hj ht he hd hu hl lb hm hm' a G M

#print axioms mixed
#print axioms funded
#print axioms all_layers
end RectangularH3.Wide29.Forest39.Many
