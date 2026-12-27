import FC16OriginalV24CombineMathematicalBodyDec27
import SlimFifthDegree13ArithmeticDec27
import FC16OriginalSharpAFromSameCachedPolynomialInequalityDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 3200000

/-- Unrounded original degree bounds in the interior of §8.79.
No condition on b/a, the parity of E or the residue of a. -/
lemma interiorCost {a b t c m r : ℕ} (ha : 220≤a) (ab : a≤b) (hb : 480≤b)
    (hc : a+b-2+t=c) (lt : b≤2*t) (rt : t+135≤a+b-2)
    (hr : expected a b c=r) (hm : r/a=m) :
    let D := 2*m-b
    2*m=b+D ∧ b≤10*D ∧ 3*D+42≤b ∧ 2*b+t+a < 35*D := by
  intro D
  let W := a+b-2+c
  have wp : 0<W := by unfold W;omega
  have wl : W≤4*b+t := by unfold W;omega
  have wh : W≤6*b := by unfold W;omega
  obtain ⟨bl,bu⟩ := degree13 (by omega) (by omega) hc hr hm
  change b*t+b*W<(2*m+2)*W at bl
  change 2*m*W<b*t+(b+1)*W at bu
  have drag : W≤9*t := by omega
  have dl : 9*b+b < 10*(9*(2*m+2-b)) := by
    have z := Nat.mul_le_mul_left b drag
    have dd : b<2*m+2 := by
      by_contra! e
      have := Nat.mul_le_mul_right W e
      omega
    have h : b < 9*(2*m+2-b) := by
      apply Nat.lt_of_mul_lt_mul_right (a:=W)
      have e := congrArg (fun y:ℕ=>y*W) (Nat.sub_add_cancel dd.le)
      rw [Nat.add_mul] at e
      nlinarith only [e,z,bl]
    omega
  have hd : 2*m=b+D := by unfold D;omega
  rw [hd,Nat.add_mul,Nat.add_mul] at bl
  rw [hd,Nat.add_mul,Nat.add_mul,one_mul] at bu
  have raw : D*W < b*t+W := by omega
  have price : 3*D+42≤b := by
    have edge : 3*t+270≤W := by unfold W;omega
    apply Nat.le_of_mul_le_mul_right _ wp
    nlinarith only [raw,Nat.mul_le_mul_left b edge,wh]
  refine ⟨hd,by omega,price,?_⟩
  have lt1 : 2*b+t+a+70 ≤ 3*b+t+70 := by omega
  have bill := Nat.mul_le_mul lt1 wl
  have maxT : t≤2*b := by omega
  have u := Nat.mul_le_mul_left t maxT
  have x := Nat.mul_le_mul_left b lt
  have y := Nat.mul_le_mul_left b hb
  apply Nat.lt_of_mul_lt_mul_right (a:=W)
  nlinarith only [bill,bl,u,x,y,maxT,hb]

theorem interiorCert {a b c : ℕ} (ha : 220≤a) (ab : a≤b) (hb : 480≤b)
    (lt : b≤2*(c-L a b)) (rt : c+135≤2*L a b) :
    ∃ t m D sig A S g w v, Cert a b c (expected a b c) t m D sig A S g w v := by
  let t := c-L a b
  let r := expected a b c
  let m := r/a
  let D := 2*m-b
  let sig := r*(a+b-2+c)-a*b*c
  let A := 2*b+t+a
  let S := b/30
  have hc : a+b-2+t=c := by unfold t L at *;omega
  change b≤2*t at lt
  have cap : t+135≤a+b-2 := by unfold t L at *;omega
  obtain ⟨hd,dd,du,al⟩ := interiorCost ha ab hb hc lt cap (show expected a b c=r from rfl)
    (show r/a=m from rfl)
  change 2*m=b+D at hd
  change b≤10*D at dd
  change 3*D+42≤b at du
  change A<35*D at al
  obtain ⟨g,small,quot,room⟩ : ∃ g, g≤34 ∧ A/D≤g ∧ 2*(D+2)+g≤m := by
    by_cases h : 3*D+76≤b
    · refine ⟨34,le_rfl,?_,by omega⟩
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0<D)).mpr al)
    refine ⟨17,by decide,?_,by omega⟩
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0<D)).mpr (by unfold A;omega))
  have pay : sig/a+1≤S := by
    have lim := (native_rank_slack_738 a b c (by omega) (by omega)).2
    change r*(a+b-2+c)<a*b*c+(a+b-2+c) at lim
    have y : sig<6*b := by unfold sig;omega
    have u := Nat.mul_le_mul_left (sig/a) ha
    have v := Nat.div_mul_le_self sig a
    unfold S
    omega
  let v := (a-3)*m-g-S-4
  have q : 217*m≤(a-3)*m := Nat.mul_le_mul_right m (by omega)
  have vs : S≤b/30 := le_rfl
  have vmin : 216*m≤v := by unfold v;omega
  have bulk : (a-3)*(b-m)+(D+2)≤v := by
    have id : (a-3)*(b-m)+(a-3)*D=(a-3)*m := by
      rw [←Nat.mul_add,show b-m+D=m by omega]
    have xp := Nat.mul_le_mul_right D (show 217≤a-3 by omega)
    unfold v
    omega
  have first : m+1+(g+1)*(c-b-D)≤v := by
    have x := Nat.mul_le_mul (show g+1≤35 by omega) (show c-b-D≤6*m by omega)
    omega
  have last : (D+2)-1+g*(b-m-D-1)+(b-m-1)≤v := by
    have h := Nat.mul_le_mul small (show b-m-D-1≤m by omega)
    omega
  have cash : v+(m+1)+g+1+S+b+(D+2)≤r := by
    have id : (a-3)*m+3*m=m*a := by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega),Nat.mul_comm]
    have ml : m*a≤r := Nat.div_mul_le_self r a
    unfold v
    omega
  exact ⟨t,m,D,sig,A,S,g,0,v,by omega,by omega,hc,rfl,hd,rfl,pay,sharpA13 (by omega),
    .inl (by omega),by omega,by omega,by omega,by omega,by simpa using quot,bulk,first,last,cash⟩

theorem interior {a b c : ℕ} (ha : 220≤a) (ab : a≤b) (hb : 480≤b)
    (lt : b≤2*(c-L a b)) (rt : c+135≤2*L a b) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := interiorCert ha ab hb lt rt
  exact grid rfl q
#print axioms interior
end RectangularH3.V24Central
