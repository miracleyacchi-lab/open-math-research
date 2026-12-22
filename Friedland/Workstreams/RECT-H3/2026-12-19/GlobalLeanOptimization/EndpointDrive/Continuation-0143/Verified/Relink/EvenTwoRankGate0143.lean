import EarlyRoundingExact0058
namespace RectangularH3

/-- The alternating one-width roster has the expected rank exactly at
this strict threshold, for arbitrary even first and second dimensions. -/
theorem even_owner_two_rank_gate0143 {h m : ℕ} (hh : 2≤h) (hm : 7≤m)
    (hab : 2*h≤2*m) :
    expected (2*h) (2*m) (2*m+2*h) = (2*h)*m+h ↔ (2*h-1)*(2*h-2)<4*m := by
  let a:=2*h
  let b:=2*m
  have ha : 4≤a := by dsimp [a]; omega
  have hS : a*(2*b+2)=4*(a*m+h) := by dsimp [a,b]; ring
  have hR : (a*(2*b+2)+3)/4=a*m+h := by
    rw [hS,show 4*(a*m+h)+3=3+(a*m+h)*4 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0<4)]
    omega
  have h0 := early_rounding_exact0058 ha hab (by decide : 1≤(2:ℕ))
  rw [hR,hS,Nat.sub_self] at h0
  have hL : a+b-2+2=2*m+2*h := by dsimp [a,b]; omega
  have hD : a+b+(a+b-2+2)-2=2*(a+b-1) := by omega
  have hC : a*2*(2*a-4+2)=4*(a*(a-1)) := by
    rw [show 2*a-4+2=2*(a-1) by omega]
    ring
  have hgap : a*(a-1)=(a-1)*(a-2)+2*(a-1) := by
    calc
      a*(a-1)=((a-2)+2)*(a-1) := by rw [show a-2+2=a by omega]
      _=(a-1)*(a-2)+2*(a-1) := by ring
  change expected a b (2*m+2*h)=a*m+h ↔ (a-1)*(a-2)<4*m
  rw [←hL,h0,hD,hC,hgap]
  dsimp [b]
  omega

#print axioms even_owner_two_rank_gate0143
end RectangularH3
