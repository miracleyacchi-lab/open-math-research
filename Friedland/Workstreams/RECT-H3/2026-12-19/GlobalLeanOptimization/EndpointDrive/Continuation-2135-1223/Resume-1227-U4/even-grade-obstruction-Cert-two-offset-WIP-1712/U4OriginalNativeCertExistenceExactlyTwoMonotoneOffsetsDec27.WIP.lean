import U4OriginalHighNearSquareAndInteriorActualFull75AndTrueGShapeDec27R2
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000

/-- The canonical minimum A/S/g/v in the original X.3 certificate at a prescribed
offset. The original physical Full75 supply is exactly reused. -/
def canonicalCertAtOffsetDec27 (a b c r w:ℕ):Prop :=
 let t:=c-L a b
 let m:=r/a
 let D:=2*m-b
 let sig:=r*(a+b-2+c)-a*b*c
 let A:=((a-1)*(2*b+t+a-4)+4*a)/a
 let S:=sig/a+1
 let g:=(A+(if w=0 then 0 else D-1))/D
 let v:=max ((a-3)*(b-m)+(D+2)) (max (m+1+(g+1)*(c-b-D)) ((D+2)-1+g*(b-m-D-1)+(b-m-1)))
 Cert a b c r t m D sig A S g w v

def canonicalCertTwoOffsetsDec27 (a b c r:ℕ):Prop :=
 canonicalCertAtOffsetDec27 a b c r 0 ∨
 canonicalCertAtOffsetDec27 a b c r ((2*(r/a)-b-1)/a)

private theorem minimizeAtOffsetDec27 {a b c r t m D sig A S g w v z:ℕ}
 (old:Cert a b c r t m D sig A S g w v) (wz:w≤z)
 (zero:w=0 ↔ z=0) (fewz:a*z<D) : canonicalCertAtOffsetDec27 a b c r z :=by
 obtain ⟨ha,hb,hc,hm,hd,hs,hS,hA,cap,small,gstep,room,few,quot,bulk,extra,long,cash⟩:=old
 have pa:0<a:=by omega
 have te:t=c-L a b:=by unfold L;omega
 have me:m=r/a:=hm.symm
 have de:D=2*(r/a)-b:=by omega
 let T:=c-L a b
 let M:=r/a
 let E:=2*M-b
 let sig0:=r*(a+b-2+c)-a*b*c
 let A0:=((a-1)*(2*b+T+a-4)+4*a)/a
 let S0:=sig0/a+1
 let g0:=(A0+(if z=0 then 0 else E-1))/E
 let v0:=max ((a-3)*(b-M)+(E+2)) (max (M+1+(g0+1)*(c-b-E)) ((E+2)-1+g0*(b-M-E-1)+(b-M-1)))
 have t0:t=T:=te
 have m0:m=M:=me
 have d0:D=E:=de
 have s0:sig=sig0:=hs
 subst t;subst m;subst D;subst sig
 have alo:A0≤A:=by
   unfold A0
   have p : (a-1)*(2*b+T+a-4)+4*a<(A+1)*a:=by simpa only [Nat.mul_comm] using hA
   exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pa).mpr p)
 have goodA:(a-1)*(2*b+T+a-4)+4*a<a*(A0+1):=by
   unfold A0
   rw[Nat.mul_comm a]
   exact (Nat.div_lt_iff_lt_mul pa).mp (Nat.lt_succ_self _)
 have slo:S0≤S:=hS
 have z0:(if z=0 then 0 else E-1)=(if w=0 then 0 else E-1):=by
   by_cases e:w=0
   · simp[e,zero.mp e]
   · have ne:z≠0:=fun h=>e (zero.mpr h)
     simp[e,ne]
 have gg:g0≤g:=by
   unfold g0;rw[z0]
   exact (Nat.div_le_div_right (Nat.add_le_add_right alo _)).trans quot
 have ex:M+1+(g0+1)*(c-b-E)≤v:=by
   have q:=Nat.mul_le_mul_right (c-b-E) (show g0+1≤g+1 by omega)
   omega
 have last:(E+2)-1+g0*(b-M-E-1)+(b-M-1)≤v:=by
   have q:=Nat.mul_le_mul_right (b-M-E-1) gg
   omega
 have vv:v0≤v:=by unfold v0;exact max_le bulk (max_le ex last)
 have b0:(a-3)*(b-M)+(E+2)≤v0:=le_max_left _ _
 have b1:M+1+(g0+1)*(c-b-E)≤v0:=le_trans (le_max_left _ _) (le_max_right _ _)
 have b2:(E+2)-1+g0*(b-M-E-1)+(b-M-1)≤v0:=le_trans (le_max_right _ _) (le_max_right _ _)
 change Cert a b c r T M E sig0 A0 S0 g0 z v0
 exact ⟨ha,hb,hc,rfl,hd,rfl,le_rfl,goodA,cap,small,by omega,by omega,fewz,le_rfl,b0,b1,b2,by omega⟩

theorem original_native_cert_iff_exactly_two_canonical_offsets_dec27 {a b c r:ℕ} :
 (∃ t m D sig A S g w v, Cert a b c r t m D sig A S g w v) ↔ canonicalCertTwoOffsetsDec27 a b c r :=by
 constructor
 · rintro ⟨t,m,D,sig,A,S,g,w,v,old⟩
   have q:=old
   obtain ⟨ha,hb,hc,hm,hd,hs,hS,hA,cap,small,gstep,room,few,quot,bulk,extra,long,cash⟩:=q
   have me:m=r/a:=hm.symm
   have de:D=2*(r/a)-b:=by omega
   have pa:0<a:=by omega
   by_cases z:w=0
   · left
     exact minimizeAtOffsetDec27 old (by omega) (by simp[z]) (by omega)
   · right
     let w1:=(D-1)/a
     have le:w≤w1:=by unfold w1;rw[Nat.le_div_iff_mul_le pa];rw[Nat.mul_comm];omega
     have f:a*w1<D:=by
       have x:=Nat.div_mul_le_self (D-1) a
       change w1*a≤D-1 at x
       rw[Nat.mul_comm] at x
       omega
     have n:w1≠0:=by omega
     have nz:w=0 ↔ w1=0:=by simp[z,n]
     have ans:=minimizeAtOffsetDec27 old le nz f
     change canonicalCertAtOffsetDec27 a b c r ((D-1)/a) at ans
     rwa[de] at ans
 · intro h
   rcases h with h|h
   · unfold canonicalCertAtOffsetDec27 at h
     exact ⟨_,_,_,_,_,_,_,_,_,h⟩
   · unfold canonicalCertAtOffsetDec27 at h
     exact ⟨_,_,_,_,_,_,_,_,_,h⟩
#check @original_native_cert_iff_exactly_two_canonical_offsets_dec27
#print axioms original_native_cert_iff_exactly_two_canonical_offsets_dec27
end RectangularH3.V24Central
namespace RectangularH3.Backwards107.YearEnd

theorem actual_old_G_nonhit_excludes_both_canonical_original_Cert_offsets_dec27 {a b c:ℕ}
 (h:RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c) :
 ¬V24Central.canonicalCertTwoOffsetsDec27 a b c (expected a b c) :=by
 intro p
 obtain ⟨t,m,D,sig,A,S,g,w,v,p⟩:=V24Central.original_native_cert_iff_exactly_two_canonical_offsets_dec27.mpr p
 exact h.2 (original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27 (V24Central.supply rfl p))
#print axioms actual_old_G_nonhit_excludes_both_canonical_original_Cert_offsets_dec27
end RectangularH3.Backwards107.YearEnd
