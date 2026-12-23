import EvenDivisorResidualBudget1302
namespace RectangularH3.EvenDivisor

/-- Original §6.160 counting margin. When there are remaining ordinary
points (w < s-2), the common-line alternative has enough points even
if floor((k-1)/2) previous ordinary pairs both annihilate the line. -/
theorem residual_line_budget1405 (s m k D ell L : ℕ)
    (hs:2≤s) (hk:3≤k) (hm:m=k+2*D) (hL:L=2*s+D+k-2)
    (_hell:ell≤(s-1)*m) (h23:k*ell≤m*(D+2*(s-1))) :
    let w:=min (s-1) (D/(k-2))
    w<s-2 → ell>w*m →
    ell-w*m+(k-1)/2≤m+(s-w-2)*m := by
  dsimp only
  set w:=min (s-1) (D/(k-2))
  intro hw he
  have hw' : w=D/(k-2) := by
    have hd : D/(k-2)<s-1 := by
      by_contra! hn
      have heq : w=s-1:=min_eq_left hn
      omega
    exact min_eq_right hd.le
  have hD : D<(s-2)*(k-2) := by
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0<k-2)).mp (hw' ▸ hw)
    simpa [Nat.mul_comm] using h
  have hk2 : k-2+2=k := by omega
  have hs2 : s-2+2=s := by omega
  have hstrict : L+(k-1)≤s*k := by
    have hprod : (s-2)*(k-2)+2*(s-2)+2*(k-2)+4=s*k := by
      calc
        _=(s-2+2)*(k-2+2) := by ring
        _=s*k := by rw [hs2,hk2]
    omega
  have hL' : D+2*(s-1)+k=L := by omega
  have hkc : k*(ell+m)≤m*L := by
    rw [Nat.mul_add]
    calc
      k*ell+k*m≤m*(D+2*(s-1))+m*k := by rw [Nat.mul_comm k m];omega
      _=m*L := by rw [←Nat.mul_add,hL']
  have hm' : k≤m := by omega
  have hkpos : 0<k := by omega
  have ht : ell+m+(k-1)≤s*m := by
    apply Nat.le_of_mul_le_mul_left (c:=k) _ hkpos
    calc
      k*(ell+m+(k-1))=k*(ell+m)+k*(k-1) := by rw [Nat.mul_add]
      _≤m*L+m*(k-1) := Nat.add_le_add hkc (Nat.mul_le_mul_right _ hm')
      _=m*(L+(k-1)) := by rw [Nat.mul_add]
      _≤m*(s*k) := Nat.mul_le_mul_left _ hstrict
      _=k*(s*m) := by ring
  have hsdec : s=(s-w-2)+w+2 := by omega
  have hprod : s*m=(s-w-2)*m+w*m+2*m := by
    conv_lhs => rw [hsdec]
    ring
  have hhalf : (k-1)/2≤k-1 := Nat.div_le_self _ _
  omega
#print axioms residual_line_budget1405
end RectangularH3.EvenDivisor
