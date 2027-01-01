import U2Bare139
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J:Nat} {D B G lo hi:Nat→Nat}
variable {H:Nat}
variable {Q:Nat→Nat}
namespace Strip137
variable (s0:Strip137 a b c r m d H)
include s0

theorem pair (cut:∀i,i<a→m/4≤Q i ∧ Q i≤m-m/4)
    (bill:∀i,i<a→bill134 a b c r i+Q i*shared a b r i≤
        offer134 a b r i+Q (prev a i)*shared a b r (prev a i)) (hg:g<a):
    valid a b c r (move138 a r Q) g=true:=by
  obtain ⟨hi,hj,ig,jg,ij,ni,nj,_,_⟩:=idx138 s0.start hg
  let u:=move138 a r Q
  have low:=s0.big
  have big:=s0.size
  have gap:=s0.gap
  have sz:=s0.room
  have height:=s0.height g
  have Lp:4≤ell a c r g:=by omega
  have limit:∀i,i<a→Q i≤count a r i:=by
    intro i h
    have z:=cut i h
    have z' :=s0.bounds i
    omega
  have p1:=cut _ hi
  have p2:=cut _ hj
  have x1:=s0.bounds (first138 a g)
  have x2:=s0.bounds (second138 a g)
  have d1:=s0.share (first138 a g)
  have d2:=s0.share (second138 a g)
  have z1:=s0.share (prev a (first138 a g))
  have z2:=s0.share (prev a (second138 a g))
  have a1:3*ell a c r g≤u.P g:=by
    change 3*ell a c r g≤count a r (first138 a g)-Q (first138 a g)
    omega
  have a2:3*ell a c r g≤u.Q g:=by
    change 3*ell a c r g≤Q (second138 a g)
    omega
  have b1:shared a b r (u.i g)+2≤ell a c r g:=by
    change shared a b r (first138 a g)+2≤_
    omega
  have b2:shared a b r (u.j g)+2≤ell a c r g:=by
    change shared a b r (second138 a g)+2≤_
    omega
  have rentAll:∀t,t<a→M a r u g t≤F a b r u g t*ell a c r g:=by
    intro t _
    apply s0.rent
    unfold active
    split
    · change count a r (first138 a g)-Q (first138 a g)≤_
      omega
    split
    · change Q (second138 a g)≤_
      omega
    omega
  unfold valid
  dsimp only
  rw [Bool.and_eq_true]
  constructor
  · apply decide_eq_true
    simp only [move138,spare]
    exact ⟨hi,hj,ig,jg,ij,ni,nj,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact fast126 (by omega) (by omega) (cover126 a1 b1) (cover126 a2 b2) _ _
    (charge139 hg s0.start limit bill) rentAll

theorem verify (vol:c*e+a*(d+1)≤r*l) (sum:r+e=a*b) (ll:l+2=a+b)
    (hc:0<c) (lb:a*b≤2*r) (ub:3*r≤a*(2*b)) (ac:2*r≤a*c):
    ∃u,pass a b c r u=true:=by
  obtain ⟨q,cut,bill⟩:=s0.choose vol sum ll
  have p:=s0.start
  refine ⟨move138 a r q,?_⟩
  unfold pass
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true ⟨by omega,hc,lb,ub,ac⟩,each126 _ (fun g hg=>s0.pair cut bill hg)⟩,
    each126 _ (fun i hi=>load138 hi ?_)⟩
  have z:=cut i hi
  have z' :=s0.bounds i
  omega
#print axioms verify
end Strip137
end RectangularH3.U2Jan.Num120
