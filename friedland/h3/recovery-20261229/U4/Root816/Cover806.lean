import Root800


namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 32000000
variable {a b c j : ℕ}



theorem cover806 {C E R : ℕ} (cC:c≤C) (rR:R≤expected a b c) (eE:deficit a b c≤E) (ha : 19≤a) (ab : 7≤b) (kb : j+1≤b) (price : c*deficit a b c≤expected a b c*L a b) (edge : L a b+5≤c)
    (big : 2*L a b≤deficit a b c) (hj : 2≤j) (ka : j+1<a)
    (len : 2*(j+1)-3+j≤L a b)
    (room : deficit a b c+(j+2)≤expected a b c)
    (mark : Fin (j+1) ↪ Fin (expected a b c))
    (bank : Paper721ActualWholeAliasedBank1753 a b (expected a b c)
      (Fin (expected a b c-c)) (Fin (j+1)) (Fin (a-(j+1))) (Fin (b-(j+1))) mark)
    (pay : pay700 (L a b) (deficit a b c) c j)
    (small : scan717 (L a b) E C R j=true) :
    GridSpan a b c (expected a b c) := by
  classical
  by_contra bad
  have ll : L a b+2=a+b := by unfold L;omega
  have lo : L a b<c := by omega
  have eq : expected a b c+deficit a b c=a*b := by unfold deficit at *;omega
  have cr : c≤expected a b c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (by omega : L a b≤deficit a b c)).trans price
  have hr : 0<expected a b c := by omega
  have rb : expected a b c≤a*b := by omega
  have E0 : 0<a*b-expected a b c := by omega
  have br:=budget692_both (by omega : 7≤a) ab edge
  have base : a+b-2≤a*b-expected a b c := by unfold deficit at big;omega
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,_⟩ :=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=j) hr rb cr E0 ka.le kb bad mark bank
  obtain ⟨mass,hb,ha',hc,h98⟩:=pay
  have pe' : p≤deficit a b c:=pe
  have Eeq : deficit a b c=a*b-expected a b c:=rfl
  by_cases high : 2*j≤w
  · obtain ⟨wl,s49,s50⟩:=paper724_both_strong_49_50_on_the_genuine_expanded_plane_at_two_h1730_both
      (τ:=j+1) (h:=j) hr rb cr (by omega) (by omega) (by omega) ka.le kb le_rfl
      (by omega) ka.le kb base mass (by omega) room
      bad mx pc wp pe fix cap peak ub att (by omega) price E0 rfl (by omega) ab edge high mark bank
    have lim := restrict673 (k:=j+1) (t:=j+1) (D:=1+expected a b c*w-c*p)
      (by omega) big lo price wl.le wp pe' (by omega) le_rfl ha' (by simpa using hb)
      (by simpa using hc) h98 (by omega) (fun _=>s49) (s50.trans (Nat.le_add_right _ _))
    omega
  have thin (pw:0<w) : 3≤w ∧ p≤w+j*(w-2):=
    fresh716_both (j:=j) hr rb cr (by omega) ka.le kb mass (by omega) room bad mx fix cap peak ub att
      rfl (by omega) ab edge pw
  have cover:=read717 small (show w<2*j by omega)
  rcases cover with dead|dead|test
  · have :=thin (by omega);omega
  · have :=thin (by omega);omega
  have right : p≤(if w=0 then E else min E (w+j*(w-2))) := by
    split
    · omega
    exact le_min (pe'.trans eE) (thin (by omega)).2
  have short:=bounded_sound (B:=charge705 (L a b) j w) (lo:=w) (by omega:0<C) wp (pe'.trans eE) test wp right
  have best := cycle704_both (h:=j) hr rb cr (by omega) ka.le kb bad mx pc wp pe fix cap peak ub att E0
    rfl (by omega) ab edge (by omega) len mark bank
  have dn:=Nat.mul_le_mul_right w rR
  have dl:=Nat.mul_le_mul_right p cC
  have up:=Nat.mul_le_mul_left p (Nat.sub_le_sub_right eE p)
  have u:1+R*w-C*p≤1+expected a b c*w-c*p:=by omega
  exact (not_lt_of_ge ((Nat.add_le_add u (le_refl (charge705 (L a b) j w*(p-w)))).trans (best.trans up))) short

theorem interval806 {C E R : ℕ} (cC:c≤C) (rR:R≤expected a b c) (eE:deficit a b c≤E)
    (ha:19≤a) (hb:7≤b) (kb:j+1≤b) (price:c*deficit a b c≤expected a b c*L a b)
    (edge:L a b+5≤c) (big:2*L a b≤deficit a b c) (hj:2≤j) (ka:j+1<a)
    (len:2*(j+1)-3+j≤L a b) (room:deficit a b c+(j+2)≤expected a b c)
    (fit:Windows.funded a b (deficit a b c) j)
    (pay:pay700 (L a b) (deficit a b c) c j) (small:scan717 (L a b) E C R j=true) :
    GridSpan a b c (expected a b c) := by
  have rr:expected a b c≤a*b:=by unfold deficit at big;omega
  let mark:=Fin.castLEEmb (show j+1≤expected a b c by omega)
  obtain ⟨q,qt,qp,plan⟩:=fit
  have bank:=bank729 (j:=j) (by omega) ka kb rr q qt qp plan mark (Fin (expected a b c-c))
  exact cover806 cC rR eE ha hb kb price edge big hj ka len room mark bank pay small
#print axioms interval806
end RectangularH3.Upper.Ridge
