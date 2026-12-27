import U4OriginalNearSquarePhysicalParityGridDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 2800000

/-- The exact same original parity geometry applies at unbounded tall ratio T
when the first axis can pay the quadratic expense of its real slice margin. -/
theorem innerParametricTallCertDec27 {a b c T:ℕ} (s:Strict a b c)
 (ht:3≤T)(ha:2048*(T+1)^2≤a)(wide:b≤16*a)
 (lower:3*L a b≤c)(upper:c≤T*L a b)
 (par:L a b%2=1 ∨ deficit a b c%2=0 ∨
      c*(deficit a b c+1)≤expected a b c*L a b):
 ∃ e lo hi p,Parity a b c (expected a b c) e lo hi p:=by
 let l:=L a b
 let r:=expected a b c
 let E:=deficit a b c
 let W:=l+c
 have ab:=s.ordered₁
 have bc:=s.ordered₂
 have T1:1≤T+1:=by omega
 have ts:T+1≤(T+1)^2:=by
   have t:=Nat.mul_le_mul_left (T+1) T1
   simpa[pow_two] using t
 have big1:2048*(T+1)≤a:=(Nat.mul_le_mul_left 2048 ts).trans ha
 have a0:4≤a:=by omega
 have len:l+2=a+b:=by unfold l L;omega
 have lp:0<l:=by omega
 have cp:0<c:=by omega
 have Wpos:0<W:=by unfold W;omega
 change 3*l≤c at lower
 change c≤T*l at upper
 have Wlo:4*l≤W:=by unfold W;omega
 have Whi:W≤(T+1)*l:=by unfold W;rw[Nat.add_mul,one_mul];omega
 have lb:l≤2*b:=by unfold l L;omega
 have bl:b≤l:=by unfold l L;omega
 have Tl:T+1≤l:=by omega
 have lb17:l≤17*a:=by omega
 have er:E+r=a*b:=Nat.sub_add_cancel (strict_rank_range0143 s).2.le
 obtain ⟨ru,rl⟩:=native_rank_slack_738 a b c (by omega) (by omega)
 change a*b*c≤r*W at ru
 change r*W<a*b*c+W at rl
 have ew:W=l+c:=rfl
 have rank:c*E≤r*l:=by nlinarith only[ru,congrArg (fun z:ℕ=>z*c) er,congrArg (fun z:ℕ=>r*z) ew]
 have slack:r*l<c*E+(T+1)*l:=by
   nlinarith only[rl,congrArg (fun z:ℕ=>z*c) er,congrArg (fun z:ℕ=>r*z) ew,Whi]
 obtain ⟨e,le,ge,hp,paid⟩:∃e,E≤e ∧ e≤E+1 ∧ (l%2=1 ∨ e%2=0) ∧ c*e≤r*l:=by
   by_cases h:l%2=1 ∨ E%2=0
   · exact ⟨E,le_rfl,by omega,h,rank⟩
   exact ⟨E+1,by omega,le_rfl,.inr (by omega),par.resolve_left (fun x=>h (.inl x)) |>.resolve_left (fun x=>h (.inr x))⟩
 let q:=e/l
 have lo0:a*b*l<(e+1)*W:=by
   have h:=Nat.mul_le_mul_right W (show a*b≤r+e by omega)
   nlinarith only[h,rl,congrArg (fun z:ℕ=>a*b*z) ew]
 have up0:e*W≤a*b*l+W:=by
   have h:=Nat.mul_le_mul_right W (show r+e≤a*b+1 by omega)
   nlinarith only[h,ru,congrArg (fun z:ℕ=>a*b*z) ew]
 have lw:a*W≤2*(T+1)*(a*b):=by
   nlinarith only[Nat.mul_le_mul_left a Whi,Nat.mul_le_mul_left (a*(T+1)) lb]
 have aq0:a*l<2*(T+1)*(e+1):=by
   apply Nat.lt_of_mul_lt_mul_right (a:=W)
   have m:=Nat.mul_lt_mul_of_pos_left lo0 (show 0<2*(T+1) by positivity)
   nlinarith only[m,Nat.mul_le_mul_right l lw]
 have qlt:e<(q+1)*l:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
 have aq1:a<2*(T+1)*(q+1):=by
   apply Nat.lt_of_mul_lt_mul_right (a:=l)
   have m:=Nat.mul_le_mul_left (2*(T+1)) (show e+1≤(q+1)*l by omega)
   nlinarith only[aq0,m]
 have q2:2≤q:=by
   by_contra! tiny
   have h:=Nat.mul_le_mul_left (2*(T+1)) (show q+1≤2 by omega)
   nlinarith only[aq1,h,big1,Nat.zero_le T]
 have aq:a≤3*(T+1)*q:=by
   have m:=Nat.mul_le_mul_left (T+1) (show 2*(q+1)≤3*q by omega)
   nlinarith only[aq1,m]
 have eup:4*e≤a*l+T+1:=by
   apply Nat.le_of_mul_le_mul_right _ lp
   nlinarith only[up0,Nat.mul_le_mul_left e Wlo,Nat.mul_le_mul_right l (Nat.mul_le_mul_left a bl),Whi]
 have qup:4*q≤a+1:=by
   apply Nat.le_of_mul_le_mul_right _ lp
   have z: q*l≤e:=Nat.div_mul_le_self e l
   nlinarith only[eup,z,Tl]
 have square:a*a≤(3*(T+1)*q)*(3*(T+1)*q):=Nat.mul_le_mul aq aq
 have q200:200*a≤q*q:=by
   by_contra! bad
   have m:=Nat.mul_lt_mul_of_pos_left bad (show 0<9*(T+1)^2 by positivity)
   have z:=Nat.mul_le_mul_right a ha
   nlinarith only[square,m,z,Nat.zero_le ((T+1)^2*a)]
 have q8T:8*(T+4)≤q:=by
   by_contra! bad
   have y:=Nat.mul_lt_mul_of_pos_left bad (show 0<3*(T+1) by positivity)
   have z:=Nat.mul_le_mul_left (24*(T+1)) (show T+4≤2*(T+1) by omega)
   nlinarith only[aq,y,z,ha,Nat.zero_le ((T+1)^2)]
 let p:=q-1
 let hi:=q+T+3
 have qbot:(p+1)*l≤e:=by unfold p;rw[Nat.sub_add_cancel (by omega)];exact Nat.div_mul_le_self e l
 have qtop:e+2*l+(r*l-c*e)≤(hi+1)*l:=by
   have ce:=Nat.mul_le_mul_left c le
   have eq:(hi+1)*l=(q+1)*l+2*l+(T+1)*l:=by unfold hi;ring
   omega
 have room:2*hi+p≤a:=by unfold hi p;omega
 have four1:4*(2*l)≤q*q:=by omega
 have four2:4*(2*(T+4)*q)≤q*q:=by
   nlinarith only[Nat.mul_le_mul_right q q8T]
 have four3:4*(T+4)^2≤q*q:=by
   have w:2*(T+4)≤q:=by omega
   nlinarith only[Nat.mul_le_mul w w]
 have four4:4*(3*q)≤q*q:=by
   nlinarith only[Nat.mul_le_mul_right q (show 12≤q by omega)]
 have sum:2*l+2*(T+4)*q+(T+4)^2+3*q≤q*q:=by omega
 have cap:hi*(hi-1)+2*l≤p*(p-1)+p*(p-1):=by
   unfold p hi
   zify [show 1≤q-1 by omega,show 1≤q+T+3 by omega,show 1≤q by omega] at sum ⊢
   nlinarith only[sum,show 0≤(T:ℤ) by positivity]
 exact ⟨e,p,hi,p,by omega,by omega,ab,by unfold p;omega,le_rfl,room,by omega,paid,hp,qbot,qtop,cap⟩

theorem original_grid_on_all_parametric_tall_parity_axes_dec27 {a b c T:ℕ}(s:Strict a b c)
 (ht:3≤T)(ha:2048*(T+1)^2≤a)(wide:b≤16*a)(lower:3*L a b≤c)(upper:c≤T*L a b)
 (par:L a b%2=1 ∨ deficit a b c%2=0 ∨ c*(deficit a b c+1)≤expected a b c*L a b):
 GridSpan a b c (expected a b c):=by
 obtain ⟨e,lo,hi,p,w⟩:=innerParametricTallCertDec27 s ht ha wide lower upper par
 exact parityGrid w
#check @innerParametricTallCertDec27
#print axioms innerParametricTallCertDec27
#print axioms original_grid_on_all_parametric_tall_parity_axes_dec27
end RectangularH3.V24Central
