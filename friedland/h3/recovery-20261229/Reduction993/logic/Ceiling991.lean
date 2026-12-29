import Bound989
namespace SmallDiff989
set_option Elab.async false
variable {a b d e : Nat}

def limit (d : Nat) : Nat := max 25000 (((d+3)/2)*((d+3)/2-2+d)*d)

theorem allWidths (h : b < 25000 ∨ 4*a<b) (hd : 2≤d)
    (he : e+2=a+b+d) (ha : 5≤a)
    (use : 4*a≤b → 100≤b → 10*d≤b → d*d≤e →
        b < ((d+3)/2)*((d+3)/2-2+d)*d) : b < limit d := by
  by_cases small : d≤31
  · have r := bounded h hd he use small
    unfold limit;omega
  have base : d≤((d+3)/2)*((d+3)/2-2+d) := by
    have t:=Nat.mul_le_mul (show 1≤(d+3)/2 by omega) (show d≤(d+3)/2-2+d by omega)
    omega
  have h1:=Nat.mul_le_mul_right d base
  have h2:=Nat.mul_le_mul_right d (show 10≤d by omega)
  unfold limit
  apply Classical.byContradiction
  intro no
  have t := use (by omega) (by omega) (by omega) (by omega)
  omega

#print axioms allWidths
end SmallDiff989
