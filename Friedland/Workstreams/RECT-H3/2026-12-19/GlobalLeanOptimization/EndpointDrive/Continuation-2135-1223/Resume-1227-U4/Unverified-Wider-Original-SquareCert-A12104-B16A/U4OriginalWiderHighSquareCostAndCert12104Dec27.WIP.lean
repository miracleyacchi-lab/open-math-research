import U4OriginalHighNearSquareCentralCostAndCertDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 2500000

/-- Estimate used with X.3 when the available offset is zero. -/
theorem wideSquareCost12104 {a b c t r m : ℕ} (ha : 12104≤a) (ab : a≤b) (thin : b≤16*a)
    (hc : a+b-2+t=c) (h : 2*t≤b) (sq : 102*b≤(t-9)^2)
    (hr : expected a b c=r) (hm : r/a=m) :
    let D := 2*m-b
    2*m=b+D ∧ 5*D≤b+4 ∧ 5*b≤D^2 ∧ 246≤D := by
  intro D
  let W := a+b-2+c
  have wp : 0<W := by unfold W;omega
  have lp : 5*t≤W := by unfold W;omega
  have up : 2*W≤9*b := by unfold W;omega
  obtain ⟨l,u⟩ := degree13 (by omega) (by omega) hc hr hm
  change b*t+b*W<(2*m+2)*W at l
  change 2*m*W<b*t+(b+1)*W at u
  have v : 2*t<9*(D+2) := by
    have o : b≤2*m+2 := by
      by_contra! y
      have := Nat.mul_le_mul_right W y.le
      omega
    have x : b+D+2=2*m+2 := by
      have y : 2*t<9*(2*m+2-b) := by
        have z := congrArg (fun i:ℕ=> i*W) (Nat.sub_add_cancel o)
        rw [Nat.add_mul] at z
        have w := Nat.mul_le_mul_left (2*m+2-b) up
        apply Nat.lt_of_mul_lt_mul_right (a:=b)
        nlinarith only [l,z,w]
      have p : 10≤t := by
        by_contra! j
        rw [show t-9=0 by omega,show (0:ℕ)^2=0 by decide] at sq
        omega
      unfold D
      omega
    rw [←x,Nat.add_mul,Nat.add_mul] at l
    have z := Nat.mul_le_mul_left (D+2) up
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    nlinarith only [l,z]
  have v2 : 2*(t-9)≤9*D := by omega
  have w := Nat.mul_le_mul v2 v2
  have sd : 5*b≤D^2 := by nlinarith only [w,sq,Nat.zero_le b]
  have md : 246≤D := by
    by_contra! small
    have sm : D≤245 := by omega
    have bound := Nat.mul_le_mul sm sm
    nlinarith only [bound,sd,ha,ab]
  have hd : 2*m=b+D := by unfold D at *;omega
  have u2 : 5*D<b+5 := by
    rw [hd,Nat.add_mul,Nat.add_mul,one_mul] at u
    have x := Nat.mul_le_mul_left b lp
    apply Nat.lt_of_mul_lt_mul_right (a:=W)
    nlinarith only [x,u]
  exact ⟨hd,by omega,sd,md⟩

theorem wideSquareCert12104 {a b c : ℕ} (ha : 12104≤a) (ab : a≤b) (thin : b≤16*a)
    (h : 2*(c-L a b)≤b) (sq : 102*b≤(c-L a b-9)^2) :
    ∃ t m D sig A S g w v, Cert a b c (expected a b c) t m D sig A S g w v := by
  let t := c-L a b
  let r := expected a b c
  let m := r/a
  let D := 2*m-b
  let sig := r*(a+b-2+c)-a*b*c
  let A := 2*b+t+a
  let g := A/D
  let S := b/30
  change 2*t≤b at h
  change 102*b≤(t-9)^2 at sq
  have pos : 9<t := by
    by_contra! e
    rw [show t-9=0 by omega,show (0:ℕ)^2=0 by decide] at sq
    omega
  have hc : a+b-2+t=c := by unfold t L at *;omega
  obtain ⟨hd,du,sqD,md⟩ := wideSquareCost12104 ha ab thin hc h sq (show expected a b c=r from rfl)
    (show r/a=m from rfl)
  change 2*m=b+D at hd
  change 5*D≤b+4 at du
  change 5*b≤D^2 at sqD
  change 246≤D at md
  have gl : g*D≤A := Nat.div_mul_le_self A D
  have gs : 6*g≤a := by
    have x := Nat.mul_le_mul_left g md
    unfold A at gl
    omega
  have gap : g+4≤D := by
    by_contra! e
    have x := Nat.mul_le_mul_right D (show D≤g+3 by omega)
    have y : A+3*D<5*b := by unfold A;omega
    nlinarith only [gl,sqD,x,y]
  have pay : sig/a+1≤S := by
    have lim := (native_rank_slack_738 a b c (by omega) (by omega)).2
    change r*(a+b-2+c)<a*b*c+(a+b-2+c) at lim
    have y : sig<6*b := by unfold sig;omega
    have w := Nat.mul_le_mul_left (sig/a) ha
    have z := Nat.div_mul_le_self sig a
    unfold S
    omega
  let v := (a-3)*m-g-S-4
  have vs : S≤b/30 := le_rfl
  have q := Nat.mul_le_mul_right m (show 4*(g+1)+3≤a-3 by omega)
  have vmin : 4*(g+1)*m+2*m≤v := by
    rw [Nat.add_mul] at q
    unfold v
    omega
  have bulk : (a-3)*(b-m)+(D+2)≤v := by
    have id : (a-3)*(b-m)+(a-3)*D=(a-3)*m := by
      rw [←Nat.mul_add,show b-m+D=m by omega]
    have xp := Nat.mul_le_mul_left (a-3) md
    unfold v
    omega
  have first : m+1+(g+1)*(c-b-D)≤v := by
    have x := Nat.mul_le_mul_left (g+1) (show c-b-D≤4*m by omega)
    nlinarith only [x,vmin,show 1≤m by omega]
  have last : (D+2)-1+g*(b-m-D-1)+(b-m-1)≤v := by
    have y := Nat.mul_le_mul_left g (show b-m-D-1≤m by omega)
    nlinarith only [y,vmin,Nat.zero_le (g*m),show D≤m by omega,show b-m-1≤m by omega,show D+2-1=D+1 by omega,show 1≤m by omega]
  have cash : v+(m+1)+g+1+S+b+(D+2)≤r := by
    have id : (a-3)*m+3*m=m*a := by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega),Nat.mul_comm]
    have ml : m*a≤r := Nat.div_mul_le_self r a
    have q2 := Nat.mul_le_mul_right m (show 4≤a-3 by omega)
    unfold v
    omega
  have room : 2*(D+2)+g≤m := by omega
  exact ⟨t,m,D,sig,A,S,g,0,v,by omega,by omega,hc,rfl,hd,rfl,pay,sharpA13 (by omega),
    .inl (by omega),by omega,gap,by omega,by omega,by simp [g],bulk,first,last,cash⟩
theorem original_wider_high_square_12104_pays_the_same_original_full75_dec27
 {a b c:ℕ}(ha:12104≤a)(ab:a≤b)(thin:b≤16*a)
 (h:2*(c-L a b)≤b)(sq:102*b≤(c-L a b-9)^2) :
 rosterFull75ActualHit1353 a b c := by
 obtain ⟨_,_,_,_,_,_,_,_,_,cert⟩ := wideSquareCert12104 ha ab thin h sq
 exact supply rfl cert
#check @wideSquareCost12104
#print axioms wideSquareCost12104
#check @wideSquareCert12104
#print axioms wideSquareCert12104
#print axioms original_wider_high_square_12104_pays_the_same_original_full75_dec27
end RectangularH3.V24Central
