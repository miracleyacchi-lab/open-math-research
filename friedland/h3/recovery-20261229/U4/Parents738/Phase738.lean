import Parents738

/- Round28.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.EarlyTransport46 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.H3Split28
set_option maxHeartbeats 3000000

/-- At a common shift, both pieces have their true sizes, including the
loss of one mark if the remainder is nonzero. -/
theorem both {m M d T U E : ℕ} {Y : ℤ}
    (dm : 0 < d) (own : m≤M ∧ M≤m+1) (need : m+1≤T+U)
    (cost : 4*d*T+E ≤ 2*d*m)
    (bot : -(E:ℤ) ≤ 4*Y-2*(d:ℤ)*m) (top : 4*Y-2*(d:ℤ)*m ≤ E) :
    0 ≤ Y ∧ ∀ P:ℕ, P = Y.toNat/d ∨ P=M-Y.toNat/d-(if Y.toNat%d=0 then 0 else 1) →
      T ≤ P ∧ P ≤ U := by
  have ci : 4*(d:ℤ)*T+E ≤ 2*(d:ℤ)*m := by exact_mod_cast cost
  have yl : (d:ℤ)*T ≤ Y := by nlinarith only [ci,bot]
  have yr : Y+(d:ℤ)*T ≤ (d:ℤ)*m := by nlinarith only [ci,top]
  have yn : 0 ≤ Y := le_trans (by positivity) yl
  have low : d*T ≤ Y.toNat := by omega
  have high : Y.toNat+d*T ≤ d*m := by omega
  let q:=Y.toNat/d
  let e:=if Y.toNat%d=0 then 0 else 1
  have nq : T ≤ q := (Nat.le_div_iff_mul_le dm).mpr (by rwa [Nat.mul_comm])
  have uq : q+e+T ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ dm
    have h:=Nat.mod_add_div Y.toNat d
    rw [Nat.mul_add,Nat.mul_add]
    change Y.toNat%d+d*q=Y.toNat at h
    by_cases hz : Y.toNat%d=0
    · simp only [e,hz,if_true,Nat.mul_zero]
      omega
    · have hl : d*q+d*T<d*m := by omega
      rw [←Nat.mul_add] at hl
      have := Nat.lt_of_mul_lt_mul_left hl
      have w:=Nat.mul_le_mul_left d (show q+T+1 ≤ m by omega)
      simp only [Nat.mul_add,Nat.mul_one] at w
      simp only [e,if_neg hz,Nat.mul_one]
      omega
  refine ⟨yn,?_⟩
  intro P h
  change P=q ∨ P=M-q-e at h
  omega

/-- A weight bound with no condition on the residue class of r. -/
def Fits (a b t m D : ℕ) : Prop :=
  let T := max (a+b-2+t-b-D) (2*m+2-b)
  3*(D+2) ≤ m ∧ 4*D*T+(m+2*(2*b+t+a)+2) ≤ 2*D*m

theorem split {a b t m D d M : ℕ} {Y : ℤ}
    (dd : 2≤D) (dl : D≤d) (own : m≤M ∧ M≤m+1) (fit : Fits a b t m D)
    (bot : -((m:ℤ)+2*((2*b+t+a:ℕ):ℤ)+2) ≤ 4*Y-2*(d:ℤ)*m)
    (top : 4*Y-2*(d:ℤ)*m ≤ (m:ℤ)+2*((2*b+t+a:ℕ):ℤ)+2) :
    0 ≤ Y ∧ ∀ P:ℕ, P = Y.toNat/d ∨ P=M-Y.toNat/d-(if Y.toNat%d=0 then 0 else 1) →
      a+b-2+t-b-D ≤ P ∧ P ≤ b-(m+1) := by
  let T := max (a+b-2+t-b-D) (2*m+2-b)
  let E := m+2*(2*b+t+a)+2
  have h : 4*D*T+E ≤ 2*D*m := fit.2
  have lt : 2*T ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<D by omega)
    have hh : 4*D*T ≤ 2*D*m := by omega
    nlinarith only [hh]
  have cost : 4*d*T+E ≤ 2*d*m := by
    nlinarith only [h,Nat.mul_le_mul_left (d-D) lt, Nat.sub_add_cancel dl,
      congrArg (fun x:ℕ=>x*T) (Nat.sub_add_cancel dl),congrArg (fun x:ℕ=>x*m) (Nat.sub_add_cancel dl)]
  have out := both (Y:=Y) (U:=b-(m+1)) (by omega) own (by unfold T;omega) cost
    (by unfold E;omega) (by unfold E;omega)
  exact ⟨out.1,fun p hp => ⟨(le_max_left _ _).trans (out.2 p hp).1,(out.2 p hp).2⟩⟩
#print axioms split
end RectangularH3.H3Split28

end

/- Phase28.lean, Proof43 -/
section
namespace RectangularH3.H3Split28
open RectangularH3 RectangularH3.PaperPencil RectangularH3.EarlyTransport46 RectangularH3.Backwards107.YearEnd
set_option maxHeartbeats 2400000

open RectangularH3.EarlyTransport46
/-- Direct sufficient condition for every numeric inequality of V24 (73) on the
actual receiver and BOTH raw multiplicities p_i,q_i, with one concrete
original cumulative source C and a SINGLE integral λ. -/
theorem common_phase (a b t:ℕ)[NeZero a]
 (ha:13≤a)(wide:a≤b)(short:100*t≤43*b):
 let L:=a+b-2;let c:=L+t;let r:=expected a b c;let m:=r/a;let D:=2*m-b
 let sig:=r*(L+c)-a*b*c;let C:=original_C68 a b t r sig;let M:=balancedOwner100 a r
 let d:=thirdDegree100 a b r
 2≤D → Fits a b t m D → ∃lam:ℤ,∀i g:Fin a,let Y:=C i.val+lam;let dp:=d ((finRotate a).symm g)
 let K:=b-M g;let ell:=c-b-dp;let cells:=r-b-dp;let sg:=balancedOwner100 a sig g
 0≤Y ∧ 3*(D+2)≤m ∧ d i+6≤ell ∧ 2*(m+1)≤cells-sg ∧ ∀P:ℕ,
 P=Y.toNat/d i ∨ P=M i-Y.toNat/d i-(if Y.toNat%d i=0 then 0 else 1) →
 ell≤P ∧ P≤K ∧ P+2*(D+3)≤(P-d i)*ell:=by
 classical
 let L:=a+b-2;let c:=L+t;let r:=expected a b c;let m:=r/a;let D:=2*m-b
 let sig:=r*(L+c)-a*b*c;let C:=original_C68 a b t r sig;let M:=balancedOwner100 a r
 let d:=thirdDegree100 a b r;let N:=finRotate a;let d0:=2*r/a-b
 dsimp only
 intro d14 fit
 change 2≤D at d14
 have ap:0<a:=by omega
 have mb:D+b=2*m:=by dsimp only[D] at d14 ⊢;omega
 obtain ⟨_,o,omin⟩:=native_true_cumulative_min_and_81_all a b t (by omega) (by omega) (by omega:0<D)
 obtain ⟨k,_,omax⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin a)) (fun i:Fin a=>C i.val) Finset.univ_nonempty
 let lo:=C o.val;let hi:=C k.val
 let lam:ℤ:=(2*((d0:ℤ)*m)+m-2*(hi+lo)+2)/4
 refine ⟨lam,?_⟩
 intro i g
 let Y:=C i.val+lam;let dp:=d (N.symm g);let K:=b-M g;let ell:=c-b-dp
 let cells:=r-b-dp;let sg:=balancedOwner100 a sig g
 change 0≤Y ∧ 3*(D+2)≤m ∧ d i+6≤ell ∧ 2*(m+1)≤cells-sg ∧ _
 have sizes:d i=d0 ∨ d i=d0+1:=by
  have u:=balanced_owner_pair_bounds100 (R:=r) ap i
  change 2*r/a≤M i+M (N i) ∧ M i+M (N i)≤2*r/a+1 at u
  change M i+M (N i)-b=d0 ∨ M i+M (N i)-b=d0+1
  unfold d0
  omega
 have bits:(d i:ℤ)=d0 ∨ (d i:ℤ)=d0+1:=by
  rcases sizes with a|b
  · exact Or.inl (by exact_mod_cast a)
  · exact Or.inr (by exact_mod_cast b)
 have cl:lo≤C i.val:=(omin i).1
 have cu:C i.val≤hi:=omax i (Finset.mem_univ i)
 have os:(hi-lo).toNat≤2*b+t+a:=exact_81_has_global_loose_bound a b t _ ap (by omega) (omin k).2
 have intcap:(hi-lo)≤((2*b+t+a:ℕ):ℤ):=by
  have non:= (omin k).1;change lo≤hi at non;omega
 have Ydist: -((m:ℤ)+2*(hi-lo)+2)≤4*Y-2*((d i:ℤ)*m) ∧
     4*Y-2*((d i:ℤ)*m)≤m+2*(hi-lo)+2 := by
  unfold Y lam
  rcases bits with e|e
  · rw [e]; omega
  · rw [e,add_mul,one_mul]; omega
 have own(u:Fin a):m≤M u ∧ M u≤m+1:=balanced_owner_bounds100 ap u
 have dl:D≤d i:=by have x:=own i;have y:=own (N i);change D≤M i+M (N i)-b;omega
 have dl2(x:Fin a):D≤d x ∧ d x≤D+2:=by
  have o0:=own x
  have o1:=own (N x)
  change D≤M x+M (N x)-b ∧ M x+M (N x)-b≤D+2
  omega
 have de:D≤dp ∧ dp≤D+2:=dl2 _
 have dt:=dl2 i
 have half:2*D≤t:=original_rank_two_degree_le_offset79 a b t (by omega) (by omega)
 have e6:d i+6≤ell:=by unfold ell c L;omega
 have room:2*(m+1)≤cells-sg:=by
  have r0:13*m≤r:=(Nat.mul_le_mul_right m ha).trans (Nat.mul_div_le r a)
  have sl:sig≤L+c:=by
    have sl0: r*(L+c)<a*b*c+(L+c):= (native_rank_slack_738 a b c (by omega) (by omega)).2
    unfold sig;omega
  have sk:sg≤sig+1:=(balanced_owner_bounds100 ap g).2.trans (Nat.add_le_add_right (Nat.div_le_self sig a) 1)
  unfold cells
  unfold c L at sl
  omega
 obtain ⟨ny,all⟩:=H3Split28.split (Y:=Y) d14 dl (own i) fit (by nlinarith only [intcap,Ydist.1]) (by nlinarith only [intcap,Ydist.2])
 refine ⟨ny,fit.1,e6,room,?_⟩
 intro P eq
 have ⟨lp,up⟩:=all P eq
 have lP : ell≤P:=by unfold ell c L;omega
 have hP : P≤K:=by have og:=own g;unfold K;omega
 exact ⟨lP,hP,native_original_large_hall_row_is_free_from_six_spare dl e6 lP⟩

def Ready (a b c : ℕ) : Prop :=
  13≤a ∧ a≤b ∧ 120≤b ∧ L a b+5≤c ∧ 100*(c-L a b)≤43*b ∧
  2≤2*(expected a b c/a)-b ∧ Fits a b (c-L a b) (expected a b c/a) (2*(expected a b c/a)-b)

theorem grid {a b c : ℕ} (p : Ready a b c) (e : 3*b<deficit a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨a0,b0,w,lo,sh,d,f⟩:=p
  let t:=c-L a b
  let _ : NeZero a:=⟨by omega⟩
  have hc:a+b-2+t=c:=by unfold t L;unfold L at lo;omega
  have g : U5OriginalPhysicalTwoPositiveSplitCountsDec26 a b t := by
    refine ⟨by rwa [hc], common_phase a b t a0 b0 sh (by rwa [hc]) ?_⟩
    rwa [hc]
  have k:=native_large_all_balanced_actual_local_tops_and_grid_u5u4_dec26_twoPositive a b t
    (by omega) b0 w (by unfold t;omega) sh (by rwa [hc]) g
  rwa [hc] at k

#print axioms common_phase
#print axioms grid
end RectangularH3.H3Split28

end
