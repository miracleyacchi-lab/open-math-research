import U2Stage46
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.ThirdV
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 50000
variable {a b c r d e l j w p t : ℕ}

theorem paid47 (st:Strict a b c) (eq:deficit a b c=L a b+d) (dp:0<d)
    (hj:0<j) (ka:j+1<a) (kr:j+1+t≤expected a b c)
    (tr:t≤a-(j+1)) (sz:deficit a b c≤2*((b-(j+1))+(a-(j+1)-t)))
    (fit:Bank29.Feasible a b (deficit a b c+t) j)
    (wide:(j+1)*deficit a b c≤expected a b c)
    (rm:deficit a b c*deficit a b c≤expected a b c*min d (L a b))
    (pr:deficit a b c*deficit a b c≤(j+1)*d*L a b):
    GridSpan a b c (expected a b c):=by
  have ab:=st.ordered₁
  obtain ⟨vol,cost,_⟩:=Reduction980.volume (c:=c) st.first ab (by omega)
  have ll:0<L a b:=by have :=st.first;unfold L;omega
  have cr:c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ ll
    exact (Nat.mul_le_mul_left c (show L a b≤deficit a b c by omega)).trans cost
  have hr:0<expected a b c:=by omega
  have rb:expected a b c≤a*b:=by omega
  have room:=rm.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  by_contra bad
  obtain ⟨w,p,wp,pe,wl,cut⟩:=cut46 hr rb cr (by omega) hj ka ab kr tr sz fit cost wide room bad
  let D:=1+expected a b c*w-c*p
  have low:1+expected a b c*w≤D+c*p:=by unfold D;omega
  have pay:=price724 (by omega) (by omega) eq rm cost wp (show p≤deficit a b c from pe) wl.le low
  change D+(j+1)*(L a b-w)*(p-w)≤p*(deficit a b c-p) at cut
  nlinarith only [pay,Nat.mul_le_mul_left (d*L a b) cut,
    Nat.mul_le_mul_right ((L a b-w)*(p-w)) pr]

theorem middle47 (st:Strict a b c) (big:2*b<3*a)
    (eq:deficit a b c=L a b+d) (hd:30≤d) (sm:15*d<L a b)
    (u:deficit a b c+d+1=d*d) : GridSpan a b c (expected a b c) := by
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have sq:=Nat.mul_le_mul_right d hd
  have jb:13*d≤b:=by omega
  have ja:8*d≤a:=by omega
  have fit:=hall_iff.mp (feasible ja jb (by omega) (show b≤deficit a b c+3 by omega) (by omega) (by omega))
  obtain ⟨vol,_,_⟩:=Reduction980.volume (c:=c) st.first ab (by omega)
  have wide:(d+1)*deficit a b c≤expected a b c:=by
    have t:=Nat.mul_le_mul_left (d+1) (show deficit a b c≤3*b by omega)
    have z:=Nat.mul_le_mul_right b (show (d+1)*3+3≤a by omega)
    nlinarith only [t,z,vol,show deficit a b c≤3*b by omega]
  have pr:deficit a b c*deficit a b c≤(d+1)*d*L a b:=by
    nlinarith only [congrArg (fun x=>L a b*x) u,
      congrArg (fun x=>deficit a b c*x) eq,congrArg (fun x=>d*x) eq,u,eq,sm,Nat.mul_le_mul_right (L a b) hd]
  have rm:deficit a b c*deficit a b c≤expected a b c*min d (L a b):=by
    rw [Nat.min_eq_left (show d≤L a b by omega)]
    apply pr.trans
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (d+1) (show L a b≤deficit a b c by omega)).trans wide)
  have kr:d+1+3≤expected a b c:=by
    have :=Nat.mul_le_mul_left (d+1) (show 2≤deficit a b c by omega)
    omega
  exact paid47 st eq (by omega) (by omega) (by omega) kr (by omega) (by omega) fit wide rm pr

theorem formerlyBlocked47 : GridSpan 578 578 323095 332895 :=
  middle47 (d:=35) ⟨by decide,by decide,by decide,by decide⟩ (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
#print axioms paid47
#print axioms middle47
#print axioms formerlyBlocked47
end RectangularH3.U2Jan
