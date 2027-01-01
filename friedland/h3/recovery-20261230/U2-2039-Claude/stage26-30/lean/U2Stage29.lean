import U2Stage28
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.PaperPencil RectangularH3.ThirdV
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 55000
variable {a b c r d e l m j w p D B : ℕ}

theorem little29 (hb:501≤b) (ab:a≤b) (aspect:2*b<3*a)
    (hl:l+2=a+b) (sum:r+e=a*b) (eq:e=l+d) (cost:c*e≤r*l)
    (hm:27≤m) (md:m*d≤e) (ub:e+3≤(m+1)*d) (lo:m+1≤d) (hi:d≤m+2)
    (wp:w<p) (pe:p≤e) (ww:w<2*(m+1)) (low:1+r*w≤D+c*p)
    (cut:D+((m+1)+1)*(l-w-((m+1)-Bank29.count30 (m+1) (w/2)))*(p-w)≤p*(e-p)) :
    False := by
  let t:=Bank29.count30 (m+1) (w/2)
  have parity: (m+1+1)%2*((w/2)%2)≤1*1 := Nat.mul_le_mul (by omega) (by omega)
  have back : w≤2*t+3 ∧ t≤m+1 := by unfold t Bank29.count30;omega
  have ep:834≤e:=by omega
  have enough:27*d≤e:=(Nat.mul_le_mul_right d hm).trans md
  have sq : m*m+m≤e:=by nlinarith only [md,Nat.mul_le_mul_left m lo]
  have room: 3*m+5≤l:=by have :=Nat.mul_le_mul_right m hm;omega
  change D+((m+1)+1)*(l-w-((m+1)-t))*(p-w)≤p*(e-p) at cut
  zify [wp.le,pe,back.2,show w≤l by omega,show m+1-t≤l-w by omega] at hb ab aspect hl sum eq cost hm md ub lo hi wp pe ww low cut back ep enough sq
  let g:ℤ:=(p:ℤ)-w
  let u:ℤ:=((m:ℤ)+1)*d-e
  have pos:1≤g:=by unfold g;omega
  have pg:(p:ℤ)=(w:ℤ)+g:=by unfold g;omega
  have base:(l:ℤ)=(m:ℤ)*d-u:=by unfold u;nlinarith only [eq]
  have tiny:3≤u:=by unfold u;omega
  have up:u≤d:=by unfold u;nlinarith only [md]
  have credit:=credit28 ab aspect hl sum eq enough ep
  rw [pg] at low cut
  have bill:=bill28 (by omega) eq cost credit (by omega:0≤(w:ℤ)+g) (Int.natCast_nonneg D) low
  have fail:2*(D:ℤ)≤unpaid m l e g w:=by
    unfold unpaid
    nlinarith only [cut,mul_nonneg (show 0≤2*(t:ℤ)+3-w by omega)
        (mul_nonneg (show 0≤(m:ℤ)+2 by omega) (show 0≤g by omega))]
  rcases (show g=1 ∨ g=2 ∨ 3≤g by omega) with h|h|h
  · rw [h] at bill fail
    exact one28 hm sq eq base lo hi tiny up (by omega) (by omega) (by omega) bill fail
  · rw [h] at bill fail
    exact two28 hm sq eq base lo hi tiny up (by omega) (by omega) (by omega) bill fail
  exact large28 hm sq eq hi (by omega) (by omega) h (by omega) fail

#print axioms little29

theorem cycleGrid29 (st:Strict a b c) (edge:L a b+5≤c)
    (big:2*b<3*a) (hb:501≤b) (eq:deficit a b c=L a b+d) (sm:15*d<L a b)
    (hm:27≤m) (md:m*d≤deficit a b c) (ub:deficit a b c+3≤(m+1)*d)
    (lo:m+1≤d) (hi:d≤m+2) (rank:m*m+m+2≤deficit a b c) :
    GridSpan a b c (expected a b c) := by
  classical
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  let j:=m+1
  have sq : j*j+2≤deficit a b c+j:=by unfold j;nlinarith only [rank]
  have jb : 13*j≤b := by
    by_contra! bad
    have :=Nat.mul_le_mul_right j (show 39≤j by omega)
    omega
  have ja : 8*j≤a := by omega
  have fit:=hall_iff.mp (feasible ja jb (by omega) (show b≤deficit a b c by omega) (by omega) sq)
  obtain ⟨vol,cost,_⟩:=Reduction980.volume (c:=c) st.first ab (by omega)
  have pr : deficit a b c*deficit a b c ≤ (j+1)*d*L a b := by
    have z:(d-3)*d≤L a b:=by
      have y:=Nat.mul_le_mul_right d (show d≤m+2 by omega)
      have x:=Nat.sub_add_cancel (show 3≤d by omega)
      nlinarith only [md,eq,y,congrArg (fun a=>a*d) x]
    have t:=Nat.mul_le_mul_right (L a b) ub
    have k:=Nat.mul_le_mul_right d (show 6≤d by omega)
    rw [Nat.sub_mul] at z
    have span:d*d≤2*L a b:=by omega
    unfold j
    nlinarith only [t,span,congrArg (fun v=>deficit a b c*v) eq,congrArg (fun v=>d*v) eq]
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
  have reject {B:ℕ} (wl:w≤L a b) (budget: p=w ∨ B=(j+1)*(L a b-w))
      (cut:D+B*(p-w)≤p*(deficit a b c-p)) : False := by
    have v:=price724 (by omega) (by omega) eq rm cost wp pe' wl lb
    have cmp : B*(p-w)=(j+1)*(L a b-w)*(p-w) := by
      rcases budget with h|h
      · simp [h]
      rw [h]
    rw [cmp] at cut
    nlinarith only [v,Nat.mul_le_mul_left (d*L a b) cut,
      Nat.mul_le_mul_right ((L a b-w)*(p-w)) pr]
  by_cases high : 2*j≤w
  · obtain ⟨wl,_,s50⟩:=paper724_both_strong_49_50_on_the_genuine_expanded_plane_at_two_h1730
      (τ:=j+1) (h:=j) hr rb cr (by omega) (by omega) (by omega) ka kb le_rfl
      (by omega) ka kb base mass (by omega) room bad mx pc wp pe fix cap peak ubx att
      (by omega) cost E0 rfl (by omega) ab edge high mark bank
    exact reject wl.le (.inr rfl) s50
  have short : w<2*j :=by omega
  have len : 2*(j+1)-3+j≤L a b:=by omega
  have best := cycle704 (h:=j) hr rb cr (by omega) ka kb bad mx pc wp pe fix cap peak ubx att E0
    rfl (by omega) ab edge short len mark bank
  rcases wp.eq_or_lt with same|gt
  · exact reject (by omega) (.inl same.symm) best
  exact little29 hb ab big ll vol eq cost hm md ub lo hi gt pe' short lb best

#print axioms cycleGrid29
end RectangularH3.U2Jan
