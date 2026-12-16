import WideHalf35
import WideHeight34
import WideContact31

/-! Both parities of the owner-free complementary rectangle are obtained
from the marked pencil hinge. No finite residue table is needed. -/
namespace RectangularH3.Wide29
open Split26
variable {a p : ℕ}

private theorem same_cost (hp : 3≤p) :
    (2*p-p)*p=p*(p-2)+2*(p+0) := by
  rw [show 2*p-p=p by omega,Nat.add_zero,Nat.mul_comm 2 p,←Nat.mul_add]
  rw [show p-2+2=p by omega]

private theorem different_cost (hp : 3≤p) :
    (2*(p+1)-p)*(p+1)=p*((p+1)-2)+2*(p+(p+1)) := by
  rw [show 2*(p+1)-p=p+2 by omega]
  calc
    _ = p*((p+1)-2+2)+2*(p+1) := by rw [show p+1-2+2=p+1 by omega];ring
    _ = _ := by ring

theorem pencil_anchor (hp : 3≤p) (ho : p%2≠0) (hl : p<a) :
    ∃ w y : ℕ, w≤a ∧ (2*a-p)*w=p*(a-2)+2*(p+y) ∧
      NatRealized a 2 w p 0 y 0 := by
  by_cases hm : a%2=p%2
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, a=p+2*k := ⟨(a-p)/2,by omega⟩
    have g : NatRealized p 2 p p 0 0 0 := matrix_frame (by omega) (by
      rw [show 2-1=1 by decide,Nat.mul_one];omega)
    have hd : p+p=p*2 := by omega
    have G := raise_height (by decide : 0<2) (by omega) (by omega) hd (by omega) g k
    have J := lifted_cost (by omega) (by omega) hd (same_cost hp) k
    rw [←hk] at G J
    exact ⟨p,0+p*k,by omega,J,G⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, a=p+1+2*k := ⟨(a-(p+1))/2,by omega⟩
  have g : NatRealized (p+1) 2 (p+1) p 0 (p+1) 0 := by
    have H := Pencil35.even_hinge ((p-3)/2)
    rw [show 4+2*((p-3)/2)=p+1 by omega,Nat.add_sub_cancel] at H
    exact H
  have hd : (p+2)+p=(p+1)*2 := by omega
  have G := raise_height (by decide : 0<2) (by omega) (by omega) hd (by omega) g k
  have J := lifted_cost (by omega) (by omega) hd (different_cost hp) k
  rw [←hk] at G J
  exact ⟨p+1,(p+1)+(p+2)*k,by omega,J,G⟩

#print axioms pencil_anchor
end RectangularH3.Wide29
