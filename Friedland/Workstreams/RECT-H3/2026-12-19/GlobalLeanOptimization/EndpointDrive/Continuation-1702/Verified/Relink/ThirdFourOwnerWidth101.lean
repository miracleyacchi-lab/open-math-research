import ThirdCriticalDeficit101

namespace RectangularH3.EarlyTransport46

def thirdFourRank101 (a b : Nat) : Nat := (a*(2*b+3)+3)/4

/-- The four-owner wide test implies the literal equality of the two
ceiling ranks and (b≥17). All arithmetic is checked in core Lean. -/
theorem third_four_owner_width101 {a b : Nat} (ha : 4≤a)
    (hb : (3*a-1)*(2*a-1)<2*b) :
    17≤b ∧ thirdCritical101 a b=thirdFourRank101 a b := by
  let c := a+b+1
  let D := 2*a+2*b-1
  let N := a*b*c
  let W := a*(2*b+3)
  let R := thirdCritical101 a b
  let T := thirdFourRank101 a b
  let u := a*(6*a-3)
  have hw : 77≤(3*a-1)*(2*a-1) :=
    Nat.mul_le_mul (show 11≤3*a-1 by omega) (show 7≤2*a-1 by omega)
  refine ⟨by omega,?_⟩
  change R=T
  have hD0 : 0<D := by dsimp [D]; omega
  have hden : a+b+c-2=D := by dsimp [c,D]; omega
  have hR : R=(N+D-1)/D := by simp only [R,thirdCritical101,N,←hden,c]
  have hT : T=(W+3)/4 := rfl
  have hN : N≤D*R := by
    have hsum := Nat.mod_add_div (N+D-1) D
    have hrem := Nat.mod_lt (N+D-1) hD0
    rw [←hR] at hsum
    omega
  have hWt : W≤4*T := by
    have hsum := Nat.mod_add_div (W+3) 4
    have hrem := Nat.mod_lt (W+3) (by decide : 0<4)
    rw [←hT] at hsum
    omega
  have hDc : 2*c=D+3 := by dsimp [D,c]; omega
  have hD3 : 3*D=6*b+(6*a-3) := by dsimp [D]; omega
  have hco : (a*(2*b))*3=a*(6*b) := calc
    _ = a*((2*3)*b) := by ac_rfl
    _ = _ := rfl
  have hN4 : 4*N=(a*(2*b))*D+a*(6*b) := calc
    _ = (a*(2*b))*(2*c) := by dsimp only [N]; ac_rfl
    _ = _ := by rw [hDc,Nat.mul_add,hco]
  have hWprod : W*D=(a*(2*b))*D + a*(3*D) := by
    dsimp only [W]
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc a 3 D]
  have hS : a*(3*D)=a*(6*b)+u := by rw [hD3,Nat.mul_add]
  have hidentity : 4*N+u=W*D := by omega
  have hwidth : (3*a-1)*(2*a-1)+(2*a-1)=u := by
    have h₁ : (3*a-1)+1=3*a := Nat.sub_add_cancel (by omega)
    have h₂ : 3*(2*a-1)=6*a-3 := by omega
    calc
      _ = ((3*a-1)+1)*(2*a-1) := by rw [Nat.add_mul,Nat.one_mul]
      _ = a*(3*(2*a-1)) := by rw [h₁]; ac_rfl
      _ = _ := by rw [h₂]
  have hu : u<D := by dsimp [D]; omega
  have hRT : R≤T := by
    have hWD : W*D≤4*(T*D) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right D hWt
    have hND : N≤T*D := by omega
    have hlt : N+D-1 < (T+1)*D := by rw [Nat.add_mul,Nat.one_mul]; omega
    rw [hR]
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD0).mpr hlt)
  have hTR : T≤R := by
    have hWW : W≤4*R := by
      by_cases hh : W≤4*R
      · exact hh
      · have hcontra : (4*R+1)*D≤W*D := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 4 R D,Nat.mul_comm R D] at hcontra
        omega
    have hlt : W+3<(R+1)*4 := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm R 4]; omega
    rw [hT]
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by decide : 0<4)).mpr hlt)
  exact Nat.le_antisymm hRT hTR

#print axioms third_four_owner_width101
end RectangularH3.EarlyTransport46
