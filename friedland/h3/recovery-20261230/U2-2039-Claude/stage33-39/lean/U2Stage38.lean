import U2Stage37
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.ThirdV
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 50000
variable {a b c r d e l m w p : ℕ}

theorem scalar38 (hm:27≤m) (lo:m+1≤d) (hi:d≤m+2)
    (eq:e=l+d) (h:e+1=(m+1)*d ∨ e+2=(m+1)*d) (cost:c*e≤r*l) (rm:e*e≤r*min d l)
    (credit:11*(e*e)≤50*r) (wl:w<l) (wp:w≤p) (pe:p≤e)
    (cut:(1+r*w-c*p)+(m+2)*(l-w)*(p-w)≤p*(e-p)) :
    d=m+2 ∧ e+1=(m+1)*d ∧ p=l+1 ∧ p-w=d-1 ∧ w+1=m*(p-w) ∧ 1+r*w≤c*p := by
  let D:=1+r*w-c*p
  have low:1+r*w≤D+c*p:=by unfold D;omega
  rcases h with u|u
  · obtain ⟨md,g,small,dz⟩:=residual37 hm lo hi eq u cost rm credit wp pe wl low cut
    have z:=congrArg (fun x=>m*x) (show p-w+1=d by omega)
    have kl:m*d=l+1:=by nlinarith only [u,eq]
    have w0:m*(p-w)+m=l+1:=by nlinarith only [z,kl]
    exact ⟨md,u,by omega,g,small,by omega⟩
  have pr:e*e≤(m+2)*d*l:=by
    have pay:d*d≤2*l:=by
      nlinarith only [u,eq,hi,hm,lo,Nat.mul_le_mul_right d hi,
        Nat.mul_le_mul_right d hm]
    nlinarith only [pay,congrArg (fun x=>l*x) u,
      congrArg (fun x=>e*x) eq,congrArg (fun x=>d*x) eq]
  have v:=price724 (by omega) (by omega) eq rm cost wp pe wl.le low
  change D+_≤_ at cut
  exfalso
  nlinarith only [v,Nat.mul_le_mul_left (d*l) cut,Nat.mul_le_mul_right ((l-w)*(p-w)) pr]

theorem end38 (st:Strict a b c) (hb:501≤b) (big:2*b<3*a)
    (eq:deficit a b c=L a b+d) (hd:30≤d) (sm:15*d<L a b) (hi:d≤m+2) (lo:m+1≤d)
    (u:deficit a b c+1=(m+1)*d ∨ deficit a b c+2=(m+1)*d)
    (bad:¬GridSpan a b c (expected a b c)) :
    d=m+2 ∧ deficit a b c+1=(m+1)*d ∧
    ∃ w p, p=L a b+1 ∧ p-w=d-1 ∧ w+1=m*(p-w) ∧ 1+expected a b c*w≤c*p := by
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have hm:27≤m:=by omega
  have md : 27*d≤deficit a b c:=by
    have v:=Nat.mul_le_mul_right d (show 28≤m+1 by omega)
    omega
  have ep:834≤deficit a b c:=by omega
  have crd:11*(deficit a b c*deficit a b c)≤50*expected a b c:=by
    have sum:expected a b c+deficit a b c=a*b:=(Reduction980.volume (c:=c) st.first ab (by omega)).1
    zify at ab big ll sum eq md ep ⊢
    exact credit28 ab big ll sum eq md ep
  have sq:(m+1)*(m+1)+2≤deficit a b c+(m+1):=by
    have u0:(m+1)*d≤deficit a b c+2:=by omega
    have z:=Nat.mul_le_mul_left (m+1) lo
    omega
  have jb:13*(m+1)≤b:=by omega
  have ja:8*(m+1)≤a:=by omega
  have fit:=hall_iff.mp (feasible ja jb (by omega) (show b≤deficit a b c by omega) (by omega) sq)
  obtain ⟨vol,cost,_⟩:=Reduction980.volume (c:=c) st.first ab (by omega)
  have rm:deficit a b c*deficit a b c≤expected a b c*min d (L a b):=by
    have z:=Nat.mul_le_mul_left (expected a b c) (show 5≤min d (L a b) by omega)
    omega
  have wide:(m+1+1)*deficit a b c≤expected a b c:=by
    have t:=Nat.mul_le_mul_left (m+1+1) (show deficit a b c≤3*b by omega)
    have z:=Nat.mul_le_mul_right b (show (m+1+1)*3+3≤a by omega)
    nlinarith only [t,z,vol,show deficit a b c≤3*b by omega]
  have cr:c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (show L a b≤deficit a b c by omega)).trans cost
  have hr:0<expected a b c:=by have :=st.ordered₂;omega
  have rb:expected a b c≤a*b:=by omega
  have kr:m+1+1≤expected a b c:=by
    have :=Nat.mul_le_mul_left (m+1+1) (show 1≤deficit a b c by omega)
    omega
  have sz:deficit a b c≤2*((b-(m+1+1))+(a-(m+1+1))):=by omega
  have room:=rm.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  obtain ⟨w,p,wp,pe,wl,cut⟩:=cut36 hr rb cr (by omega) (by omega) (by omega) ab kr sz fit cost wide room bad
  obtain ⟨de,eu,pl,gw,small,low⟩:=scalar38 hm lo hi eq u cost rm crd wl wp pe cut
  exact ⟨de,eu,w,p,pl,gw,small,low⟩

#print axioms scalar38
#print axioms end38
end RectangularH3.U2Jan
