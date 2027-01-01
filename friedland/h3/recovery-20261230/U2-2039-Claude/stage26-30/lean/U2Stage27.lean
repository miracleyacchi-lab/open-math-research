import U2Stage26
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.PaperPencil RectangularH3.ThirdV
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 7600000
set_option maxRecDepth 55000
variable {a b c r d e l m j w p D B : ℕ}

/-- The same cost estimate works with either the full mark count
    or the partial return of cells certified by the cycle construction. -/
theorem noPeak27 (hd:0<d) (hl:0<l) (eq:e=l+d) (rm:e*e≤r*min d l)
    (cost:c*e≤r*l) (wp:w≤p) (pe:p≤e) (wl:w≤l)
    (low:1+r*w≤D+c*p) (fee:5*(e*e)≤(5*j+1)*d*l)
    (pay:(w+1)*e < B ∨ (5*j+1)*(l-w) ≤ 5*B)
    (cut:D+B*(p-w)≤p*(e-p)) : False := by
  have price:=price724 hd hl eq rm cost wp pe wl low
  rcases pay with tiny|net
  · by_cases same:p=w
    · rw [same,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at cut
      rw [same,Nat.sub_self,Nat.mul_zero,Nat.mul_zero,Nat.add_zero] at price
      exact (not_lt_of_ge (Nat.mul_le_mul_left (d*l) cut)) price
    have g:0<p-w:=by omega
    have cap : p≤(w+1)*(p-w):= by
      have :=Nat.mul_le_mul_left w g
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have u:=Nat.mul_le_mul cap (Nat.sub_le e p)
    have v:=Nat.mul_lt_mul_of_pos_right tiny g
    nlinarith only [cut,u,v,Nat.zero_le D]
  have q : e*e*(l-w) ≤ d*l*B := by
    nlinarith only [Nat.mul_le_mul_right (l-w) fee,Nat.mul_le_mul_left (d*l) net]
  nlinarith only [price,Nat.mul_le_mul_left (d*l) cut,Nat.mul_le_mul_right (p-w) q]

#print axioms noPeak27
theorem cycleGrid27 (st:Strict a b c) (edge:L a b+5≤c)
    (big:2*b<3*a) (hb:501≤b) (eq:deficit a b c=L a b+d) (sm:15*d<L a b)
    (hm:27≤m) (md:m*d≤deficit a b c) (ub:deficit a b c<(m+1)*d)
    (gap:m+2≤d) (side:m+3≤d ∨ 8*deficit a b c≤8*m*d+d) :
    GridSpan a b c (expected a b c) := by
  classical
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  obtain ⟨j,minJ,maxJ,ja,jb,sq,fee⟩:=marks26 ab big hb ll eq sm hm md ub gap side
  have fit:=hall_iff.mp (feasible ja jb (by omega) (show b≤deficit a b c by omega) (by omega) sq)
  obtain ⟨vol,cost,_⟩:=Reduction980.volume (c:=c) st.first ab (by omega)
  have pr : deficit a b c*deficit a b c ≤ (j+1)*d*L a b := by
    nlinarith only [fee,Nat.zero_le (d*L a b)]
  have jk : (j+1)*L a b ≤ expected a b c := by
    have t := Nat.mul_le_mul_left (j+1) (show L a b ≤ 2*b by omega)
    have q := Nat.mul_le_mul_right b (show (j+1)*2+3 ≤ a by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at q
    omega
  have rm : deficit a b c*deficit a b c ≤ expected a b c * min d (L a b) := by
    rw [Nat.min_eq_left (show d≤L a b by omega)]
    rw [Nat.mul_right_comm (j+1) d (L a b)] at pr
    exact pr.trans (Nat.mul_le_mul_right d jk)
  have mass : deficit a b c ≤ (j+1)*(L a b-(j+1)+1) := by
    have t := Nat.mul_le_mul_right (L a b-(j+1)+1) (show 6≤j+1 by omega)
    omega
  have room : deficit a b c+(j+1+1)≤expected a b c := by
    have t := Nat.mul_le_mul_right (L a b) (show 6≤j+1 by omega)
    omega
  have cr:c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (show L a b≤deficit a b c by omega)).trans cost
  have hr:0<expected a b c:=by omega
  have rb:expected a b c≤a*b:=by omega
  have E0:0<a*b-expected a b c:=by omega
  have ka:j+1≤a:=by omega
  have kb:j+1≤b:=by omega
  have base:a+b-2≤a*b-expected a b c:=by omega
  let mark:=Fin.castLEEmb (by omega:j+1≤expected a b c)
  have bank:=Bank29.real89 (by omega:0<j) (by omega:j+1<a) ab rb fit mark (Fin (expected a b c-c))
  by_contra bad
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ubx,att,_⟩ :=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=j) hr rb cr E0 ka kb bad mark bank
  have pe' : p≤deficit a b c:=pe
  let D:=1+expected a b c*w-c*p
  have lb:1+expected a b c*w≤D+c*p:=by dsimp [D];omega
  have contradict {B:ℕ} (wl:w≤L a b) (pay:(w+1)*deficit a b c<B ∨ (5*j+1)*(L a b-w)≤5*B)
      (cut:D+B*(p-w)≤p*(deficit a b c-p)) : False :=
    noPeak27 (by omega) (by omega) eq rm cost wp pe' wl lb fee pay cut
  by_cases high : 2*j≤w
  · obtain ⟨wl,_,s50⟩:=paper724_both_strong_49_50_on_the_genuine_expanded_plane_at_two_h1730
      (τ:=j+1) (h:=j) hr rb cr (by omega) (by omega) (by omega) ka kb le_rfl
      (by omega) ka kb base mass (by omega) room bad mx pc wp pe fix cap peak ubx att
      (by omega) cost E0 rfl (by omega) ab edge high mark bank
    have q: (5*j+1)*(L a b-w) ≤ 5*((j+1)*(L a b-w)) := by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right (L a b-w) (by omega)
    exact contradict wl.le (.inr q) s50
  have short : w<2*j :=by omega
  have len : 2*(j+1)-3+j≤L a b:=by omega
  have best := cycle704 (h:=j) hr rb cr (by omega) ka kb bad mx pc wp pe fix cap peak ubx att E0
    rfl (by omega) ab edge short len mark bank
  exact contradict (by omega) (regain26 hm gap md eq minJ maxJ short) best

#print axioms cycleGrid27
end RectangularH3.U2Jan
