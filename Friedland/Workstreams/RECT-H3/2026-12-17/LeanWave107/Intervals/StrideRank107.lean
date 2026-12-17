import IntervalQuadratic107
import EarlyThirdRankSurplus100

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- The ceiling remainder after restricting to one parity and one rank
plateau. The quadratic terms cancel even for variable first axis. -/
def strideSlack107 (a p h m : Nat) : Int :=
  (4*(h:Int)+(a:Int)*(2*(p:Int)-3))*(m:Int) +
    (h:Int)*(2*(a:Int)-2*(p:Int)-1)+
    (a:Int)*(p:Int)*((a:Int)+1-(p:Int))

theorem stride_slack_formula107 {a p h m : Nat} (ha : 1≤a) (hp : p≤1) (hm : 1≤m) :
    let b := 2*m-p
    let r := a*m+h
    strideSlack107 a p h m =
      (r:Int)*((2*a+2*b-1 : Nat):Int)-(a:Int)*(b:Int)*((a+b+1 : Nat):Int) := by
  dsimp [strideSlack107]
  rw [Nat.cast_sub (by omega : 1≤2*a+2*(2*m-p)), Nat.cast_sub (by omega : p≤2*m)]
  push_cast
  rw [Nat.cast_sub (by omega : p≤2*m)]
  push_cast
  ring

theorem stride_ceiling107 {a p h m : Nat} (ha : 1≤a) (hp : p≤1) (hm : 1≤m)
    (hl : 0≤strideSlack107 a p h m)
    (hu : strideSlack107 a p h m<4*(m:Int)+2*(a:Int)-2*(p:Int)-1) :
    let b := 2*m-p
    expected a b (a+b+1) = a*m+h := by
  let b := 2*m-p
  let r := a*m+h
  let D := 2*a+2*b-1
  let N := a*b*(a+b+1)
  have hD : 0<D := by dsimp [D,b]; omega
  have hcast : (D:Int)=4*(m:Int)+2*(a:Int)-2*(p:Int)-1 := by
    dsimp [D,b]
    rw [Nat.cast_sub (by omega : 1≤2*a+2*(2*m-p))]
    push_cast
    rw [Nat.cast_sub (by omega : p≤2*m)]
    push_cast
    ring
  have he : strideSlack107 a p h m = (r:Int)*(D:Int)-(N:Int) := by
    dsimp only [N]
    push_cast
    exact stride_slack_formula107 ha hp hm
  have hle : N≤D*r := by
    have hc : (N:Int)≤(D:Int)*(r:Int) := by nlinarith only [hl,he]
    exact_mod_cast hc
  have hpos : 0<r := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega : 0<a) (by omega : 0<m))
    (Nat.le_add_right _ _)
  have hlt : D*(r-1)<N := by
    have hd : D*(r-1)+D=D*r := by rw [←Nat.mul_succ, show (r-1).succ=r by omega]
    have hltZ : (r:Int)*(D:Int)<(N:Int)+(D:Int) := by
      rw [←hcast] at hu
      omega
    have hnat : r*D<N+D := by exact_mod_cast hltZ
    rw [Nat.mul_comm r D] at hnat
    omega
  have hden : a+b+(a+b+1)-2=D := by dsimp [D]; omega
  change N ⌈/⌉ (a+b+(a+b+1)-2)=r
  rw [hden]
  refine le_antisymm ((ceilDiv_le_iff_le_mul hD).2 hle) ?_
  by_contra! hn
  exact (not_lt_of_ge ((ceilDiv_le_iff_le_mul hD).1
    (show N ⌈/⌉ D ≤ r-1 by omega))) hlt

/-- Checking the two endpoints of an affine-rank/parity row proves the
critical ceiling at every intermediate width. -/
theorem stride_ceiling_endpoints107 {a p h l u m : Nat}
    (ha : 1≤a) (hp : p≤1) (hm : 1≤m) (hl : l≤m) (hu : m≤u)
    (leftLo : 0≤strideSlack107 a p h l) (rightLo : 0≤strideSlack107 a p h u)
    (leftHi : strideSlack107 a p h l <4*(l:Int)+2*(a:Int)-2*(p:Int)-1)
    (rightHi : strideSlack107 a p h u <4*(u:Int)+2*(a:Int)-2*(p:Int)-1) :
    let b := 2*m-p
    expected a b (a+b+1) = a*m+h := by
  let f : Int := 4*(h:Int)+(a:Int)*(2*(p:Int)-3)
  let t : Int := (h:Int)*(2*(a:Int)-2*(p:Int)-1)+(a:Int)*(p:Int)*((a:Int)+1-(p:Int))
  have hk (x : Nat) : strideSlack107 a p h x=f*(x:Int)+t := by
    simp only [strideSlack107,f,t,add_assoc]
  have hl' : (l:Int)≤m := by exact_mod_cast hl
  have hu' : (m:Int)≤u := by exact_mod_cast hu
  have affine (B C : Int) (h₁ : 0≤B*(l:Int)+C) (h₂ : 0≤B*(u:Int)+C) :
      0≤B*(m:Int)+C := by
    simpa only [ExactIntegerInterval107.q,zero_mul,zero_add] using
      (ExactIntegerInterval107.endpoints_of_concave (A:=0) (B:=B) (C:=C)
        (by decide) hl' hu'
        (by simpa only [ExactIntegerInterval107.q,zero_mul,zero_add] using h₁)
        (by simpa only [ExactIntegerInterval107.q,zero_mul,zero_add] using h₂))
  rw [hk l] at leftLo leftHi
  rw [hk u] at rightLo rightHi
  apply stride_ceiling107 ha hp hm
  · rw [hk]; exact affine f t leftLo rightLo
  · rw [hk]
    have hh := affine (4-f) (2*(a:Int)-2*(p:Int)-2-t)
      (by nlinarith only [Int.add_one_le_iff.mpr leftHi])
      (by nlinarith only [Int.add_one_le_iff.mpr rightHi])
    linarith only [show f*(m:Int)+t+1≤4*(m:Int)+2*(a:Int)-2*(p:Int)-1 by nlinarith only [hh]]

#print axioms stride_ceiling107
#print axioms stride_ceiling_endpoints107
end RectangularH3.EarlyTransport46
