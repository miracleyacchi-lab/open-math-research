import ShearWall34
namespace RectangularH3.PencilBudget31

theorem shear_layout {a b c r q L S t : Nat}
    (ha : a<q) (hbound : 2*q+11≤3*a)
    (hL : L=a+b-2) (hc : L<c) (hc₃ : c%3=1)
    (hqt : q+1=3*t) (hS : S≤4) (he : 3*r=c*q+1)
    (hbase : 3*a*b+S=q*(L+c)+1) :
    ∃ n g h d f : Nat,
      a=(4*(n+1)+3)+2*(2*g+h)+d ∧
      b=(4*(n+1)+3)+4*(2*g+h)+f ∧
      3*((4*(n+1)+3)+4*(2*g+h))=4*q+1 ∧
      4*(a*b)+4*(2*g+h)+2*h≤4*r+((4*(n+1)+3)+4*(2*g+h))*L := by
  let x := q-a
  let w := t-x
  let z := 3*a-2*q
  have hx : 1≤x := by unfold x;omega
  have hw : 4≤w := by unfold w x;omega
  have hqa : q=a+x := by unfold x;omega
  have hqw : q+1=3*(w+x) := by unfold w;omega
  have hza : z+2*q=3*a := by unfold z;omega
  have wall : 2*q*a+1≤z*b+3*q+S := by
    have h := Nat.mul_le_mul_left q (show (a+b)*2+1≤L+c+4 by omega)
    have e : q*((a+b)*2+1)=2*q*a+2*q*b+q := by
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_add,Nat.add_mul];ac_rfl
    have e' : q*(L+c+4)=q*(L+c)+4*q := by rw [Nat.mul_add];ac_rfl
    have hz : z*b+2*q*b=3*a*b := by rw [← Nat.add_mul,hza]
    omega
  have hb : 2*a-3≤b := by
    by_cases hm : 2*a-3≤b
    · exact hm
    have h0 := Nat.mul_le_mul_right b (show z≤q by omega)
    have h1 := Nat.mul_le_mul_left q (show b+4≤2*a by omega)
    have e : q*(b+4)=q*b+4*q := by rw [Nat.mul_add];ac_rfl
    have e' : q*(2*a)=2*q*a := by ac_rfl
    omega
  let U := 4*t-1
  let D := U-a
  let K := (D+1)/2
  let H := K%2
  let g := K/2
  have hU : 3*U=4*q+1 := by unfold U;omega
  have hD : D=w+2*x := by unfold D;omega
  have hK : K=(w+2*x+1)/2 := by unfold K;omega
  have hbudget : 12*K+6*H≤L+4*S := by
    by_cases hg : 7≤w ∨ 4≤x
    · let B := 3*t+7*x+15
      have big : z*B+3*q+3≤2*q*a := lower_separation hx hw hg hqa hqt hqw hza
      have hB : B≤b := by
        by_cases hm : b<B
        · have h := Nat.mul_lt_mul_of_pos_left hm (show 0<z by omega)
          omega
        omega
      unfold B at hB
      unfold H
      omega
    exact budget_small hx hw (by omega) (by omega) hqa hqw hL hc hc₃ hK hbase
  let n := t-2-K
  let d := 2*K-D
  let f := b-U
  have hm : 2*g+H=K := by unfold g H;omega
  have head : (4*(n+1)+3)+4*(2*g+H)=U := by rw [hm];unfold n;omega
  refine ⟨n,g,H,d,f,?_,?_,?_,?_⟩
  · rw [hm];unfold n d;omega
  · rw [head];unfold f;omega
  · rw [head];exact hU
  · rw [head,hm]
    have eq₁ : 3*r+q*L=3*a*b+S := by rw [he,hbase,Nat.mul_add];ac_rfl
    have eq₂ : 3*(4*r+U*L)=3*(4*(a*b))+L+4*S := by
      calc
        _ = 4*(3*r)+(3*U)*L := by rw [Nat.mul_add];ac_rfl
        _ = 4*(3*r+q*L)+L := by rw [hU,Nat.add_mul,Nat.one_mul,Nat.mul_add];ac_rfl
        _ = _ := by rw [eq₁,Nat.mul_add];ac_rfl
    have eq₃ : 3*(4*(a*b)+4*K+2*H)=3*(4*(a*b))+12*K+6*H := by omega
    omega

#print axioms shear_layout
end RectangularH3.PencilBudget31
