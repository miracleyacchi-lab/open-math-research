import WideForest39

/-! Sharp count at an arbitrary offset. The packet ceiling is rounded
only once; the exact remainder is paid by the total slack. -/
namespace RectangularH3.Wide29.Forest39
variable {s j A R n c b δ l h r : ℕ}

theorem pay (hj : 2≤j) (hd : 1≤δ) (ha : A+j=s+2) (hr : R+j*s+δ=A*b)
    (bill : j*c+n≤R) (fixed : j*n=A*δ)
    (rem : r+δ*h=b+s) (limit : j*A*r≤(s+2)*(j*s+δ)) :
    c≤n*h := by
  have face : j*(δ*c)+δ*(j*s+δ+n)≤j*n*b := by
    calc
      _ = δ*(j*c+n+j*s+δ) := by ring
      _ ≤ δ*(R+j*s+δ) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [hr,fixed];ring
  have share : j*n*r≤j*n*s+δ*(j*s+δ+n) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<j by omega)
    calc
      _ = δ*(j*A*r) := by rw [fixed];ring
      _ ≤ δ*((s+2)*(j*s+δ)) := Nat.mul_le_mul_left _ limit
      _ = j*((n+δ)*(j*s+δ)) := by
        rw [←ha,←Nat.mul_assoc j,Nat.mul_add j,fixed]
        ring
      _ = _ := by ring
  have exact₁ : j*n*b+j*n*s=j*n*r+j*(δ*(n*h)) := by
    calc
      _ = j*n*(b+s) := by ring
      _ = j*n*(r+δ*h) := by rw [rem]
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hd
  apply Nat.le_of_mul_le_mul_left _ (show 0<j by omega)
  omega

theorem sharp_tail (H : Strict (s+2) b c) (hj : 2≤j) (ht : 2*j<s+2)
    (he : deficit (s+2) b c=j*(b+s)+δ)
    (hd : 1≤δ) (hl : 2≤l) (hb : (δ+2)*l≤b)
    (fixed : j*n=(s+2-j)*δ) (bill : j*c+n≤expected (s+2) b c)
    (limit : j*(s+2-j)*((b+s)%δ)≤(s+2)*(j*s+δ))
    (G : ∀ q, l≤q → q≤(b+s)/δ → Scaled (s+2) q (j*q+1) 1 (q-s)) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  obtain ⟨hr,hv,hx⟩ := Joint38.actual H ht he
  obtain ⟨_,_,h₁⟩ := labels hd H.ordered₂ hb hv hx
  have h₂ := pay hj hd (Nat.sub_add_cancel (by omega)) hr bill fixed
    (Nat.mod_add_div (b+s) δ) limit
  have h₃ := (Nat.mul_le_mul_right l (show n≤expected (s+2) b c-j*c by omega)).trans h₁
  have hh : l≤(b+s)/δ := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm]
    have := Nat.mul_le_mul_right l (show δ≤δ+2 by omega)
    omega
  exact assigned hj ht hr hl hh (Nat.div_le_self _ _) (Nat.mul_div_le _ _) h₃ h₂ bill G

theorem integral_tail (H : Strict (s+2) b c) (hj : 2≤j) (ht : 2*j<s+2)
    (he : deficit (s+2) b c=j*(b+s)+δ)
    (hd : 1≤δ) (hl : 2≤l) (hb : (δ+2)*l≤b)
    (hi : j ∣ (s+2-j)*δ)
    (wide : (s+2)*δ*(j*s+δ)≤j*j*b)
    (limit : j*(s+2-j)*((b+s)%δ)≤(s+2)*(j*s+δ))
    (G : ∀ q, l≤q → Scaled (s+2) q (j*q+1) 1 (q-s)) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  obtain ⟨hr,hv,hx⟩ := Joint38.actual H ht he
  obtain ⟨hn,hc,_⟩ := labels hd H.ordered₂ hb hv hx
  have a := affordable (Nat.sub_add_cancel (by omega)) hd hr hn hc (gap_whole hi) wide
  obtain ⟨k,e⟩ := hi
  have hk : k≤expected (s+2) b c-j*c :=
    Nat.le_of_mul_le_mul_left (e.symm.le.trans a) (by omega)
  exact sharp_tail H hj ht he hd hl hb e.symm (by omega) limit (fun q h _ => G q h)

#print axioms pay
#print axioms sharp_tail
#print axioms integral_tail
end RectangularH3.Wide29.Forest39
