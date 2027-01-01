import U2Gain65
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 7000000
variable {L b E u d r p c v C N K:ℕ}

theorem price66Core (lp:101≤L) (ht:1≤u) (ut:u≤34) (step:5*u+60≤L)
    (zE:3*E+35=7*L+u) (zr:3*r+70+u=14*L)
    (pick:(u≤3 ∧ v=0 ∧ C=50) ∨ (u≤5 ∧ v=2 ∧ C=45) ∨
          (u=6 ∧ v=3 ∧ C=43) ∨ (7≤u ∧ v=4 ∧ C=40))
    (n:N+v=L) (k:K+C=5*N):
    N*(E*r)≤K*L*(r-E):=by
  have er:E≤r:=by omega
  have proc: N*(7*L+u-35)*(14*L-(70+u))≤3*K*L*(7*L-(35+2*u)) → N*(E*r)≤K*L*(r-E):=by
    rw [show 7*L+u-35=3*E by omega,show 14*L-(70+u)=3*r by omega,
      show 7*L-(35+2*u)=3*(r-E) by omega]
    intro h
    nlinarith only [h]
  apply proc
  zify [show 35≤7*L+u by omega,show 70+u≤14*L by omega,show 35+2*u≤7*L by omega] at n k ⊢
  have nn:(N:ℤ)=L-v:=by omega
  have kk:(K:ℤ)=5*((L:ℤ)-v)-C:=by omega
  rw [nn,kk]
  have pos:(0:ℤ)≤L:=by omega
  have uu:(u:ℤ)≤34:=by omega
  rcases pick with ⟨hu,rfl,rfl⟩|⟨hu,rfl,rfl⟩|⟨hu,rfl,rfl⟩|⟨hu,rfl,rfl⟩ <;> norm_num
  · have le:(0:ℤ)≤7*L-595-37*u:=by omega
    nlinarith only [mul_nonneg le (mul_nonneg pos pos),show (0:ℤ)≤L*u*(u:ℤ) by positivity,
      show (0:ℤ)≤L*(u:ℤ) by positivity,pos]
  · have le:(0:ℤ)≤7*L-504-37*u:=by omega
    nlinarith only [mul_nonneg le (mul_nonneg pos pos),
      mul_nonneg (show (0:ℤ)≤L-2 by omega) (sq_nonneg (u:ℤ)),
      mul_nonneg (show (0:ℤ)≤379*L-70 by omega) (show (0:ℤ)≤u by omega),pos]
  · have le:(0:ℤ)≤7*L-469-37*u:=by omega
    nlinarith only [mul_nonneg le (mul_nonneg pos pos),
      mul_nonneg (show (0:ℤ)≤L-3 by omega) (sq_nonneg (u:ℤ)),
      mul_nonneg (show (0:ℤ)≤404*L-105 by omega) (show (0:ℤ)≤u by omega),pos]
  let x:ℤ:=(L:ℤ)-5*u-60
  have hx:0≤x:=by unfold x;omega
  have hL:(L:ℤ)=x+5*u+60:=by unfold x;ring
  rw [hL]
  have un:(0:ℤ)≤u:=by omega
  have f:=mul_nonneg (sub_nonneg.mpr uu) (sq_nonneg (u:ℤ))
  have g:=mul_nonneg (sub_nonneg.mpr uu) un
  nlinarith only [f,g,un,hx,mul_nonneg hx (sq_nonneg (u:ℤ)),mul_nonneg un (sq_nonneg x),
    mul_nonneg hx un,mul_nonneg hx (sq_nonneg x),sq_nonneg x]

theorem price66 (lp:101≤L) (hl:L+2=7+b) (pos:7*b<3*E) (top:3*E<7*L)
    (step:5*(3*E-7*b)+60≤L) (eq:E=L+d) (vol:r+E=7*b) (cost:c*E≤r*L) :
    ∃N K v C:ℕ,0<N ∧ K+C=5*N ∧ v≤4 ∧ 100≤2*C+5*v ∧ N*C+C*v≤C*L ∧ c+v≤2*L ∧
      N*(E*E)≤K*d*L ∧ N*(E*r)≤K*min d L*(r-E):=by
  let u:=3*E-7*b
  have zu:3*E=7*b+u:=by unfold u;omega
  have uc:u*L+c*E≤2*L*E:=by
    nlinarith only [cost,congrArg (fun t=>t*L) (show u+r=2*E by omega)]
  have pick:∃ v C:ℕ, c+v≤2*L ∧
      ((u≤3 ∧ v=0 ∧ C=50) ∨ (u≤5 ∧ v=2 ∧ C=45) ∨
        (u=6 ∧ v=3 ∧ C=43) ∨ (7≤u ∧ v=4 ∧ C=40)):=by
    have topc:c<2*L:=by
      by_contra! big
      nlinarith only [uc,Nat.mul_le_mul_right E big, Nat.mul_le_mul_right L (show 1≤u by omega),lp]
    by_cases three:u≤3
    · exact ⟨0,50,by omega,.inl ⟨three,rfl,rfl⟩⟩
    by_cases five:u≤5
    · refine ⟨2,45,?_,.inr (.inl ⟨five,rfl,rfl⟩)⟩
      by_contra! bad
      nlinarith only [uc,Nat.mul_le_mul_right E (show 2*L≤c+1 by omega),
        Nat.mul_le_mul_right L (show 4≤u by omega),top,lp]
    by_cases six:u=6
    · refine ⟨3,43,?_,.inr (.inr (.inl ⟨six,rfl,rfl⟩))⟩
      by_contra! bad
      nlinarith only [uc,Nat.mul_le_mul_right E (show 2*L≤c+2 by omega),
        Nat.mul_le_mul_right L (show 6≤u by omega),top,lp]
    refine ⟨4,40,?_,.inr (.inr (.inr ⟨by omega,rfl,rfl⟩))⟩
    by_contra! bad
    nlinarith only [uc,Nat.mul_le_mul_right E (show 2*L≤c+3 by omega),
      Nat.mul_le_mul_right L (show 7≤u by omega),top]
  obtain ⟨v,C,cv,q⟩:=pick
  have lim:v≤4 ∧ 100≤2*C+5*v ∧ 2*C+v≤L:=by rcases q with h|h|h|h <;> omega
  let N:=L-v
  let K:=5*N-C
  have n:N+v=L:=by unfold N;omega
  have k:K+C=5*N:=by unfold K;omega
  refine ⟨N,K,v,C,by omega,k,lim.1,lim.2.1,?_,cv,?_,?_⟩
  · rw [Nat.mul_comm N C,←Nat.mul_add,n]
  · have sq:2*(E*E)≤9*d*L:=by
      nlinarith only [Nat.mul_le_mul top.le top.le, Nat.mul_le_mul_right L (show 11*L≤9*d by omega),
        Nat.zero_le (L*L)]
    nlinarith only [Nat.mul_le_mul_left N sq,Nat.mul_le_mul_right (d*L) (show 9*N≤2*K by omega)]
  rw [min_eq_right (show L≤d by omega)]
  exact price66Core lp (by omega) (by omega) step (by omega) (by omega) q n k
#print axioms price66Core
#print axioms price66
end RectangularH3.U2Jan
