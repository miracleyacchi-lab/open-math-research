import Sharp699
import Peak684
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 32000000
variable {a b c j : ℕ}

/-- The numerical part for the 2j threshold, independent of the
    choice of the physical recipe for the mark supply. -/
def pay700 (l e c j : ℕ) :=
  let k:=j+1
  e≤k*(l-k+1) ∧ e≤j*l ∧ e*e≤k*l*(e-l) ∧
  l*l≤(j*l-e)*(c-l) ∧ l*l≤(e-l)*(c-l)

instance (l e c j : ℕ) : Decidable (pay700 l e c j) := by
  unfold pay700;dsimp only;infer_instance

theorem cuts700 (ha : 19≤a) (ab : a≤b) (edge : L a b+5≤c)
    (big : 2*L a b≤deficit a b c) (hj : 2≤j) (ka : j+1<a)
    (len : 2*(j+1)-3+j≤L a b)
    (room : deficit a b c+(j+2)≤expected a b c)
    (mark : Fin (j+1) ↪ Fin (expected a b c))
    (bank : Paper721ActualWholeAliasedBank1753 a b (expected a b c)
      (Fin (expected a b c-c)) (Fin (j+1)) (Fin (a-(j+1))) (Fin (b-(j+1))) mark)
    (pay : pay700 (L a b) (deficit a b c) c j)
    (small : short674 (L a b) (deficit a b c) c (expected a b c) (j+1)) :
    GridSpan a b c (expected a b c) := by
  classical
  by_contra bad
  have ll : L a b+2=a+b := by unfold L;omega
  have lo : L a b<c := by omega
  have eq : expected a b c+deficit a b c=a*b := by unfold deficit at *;omega
  have price : c*deficit a b c≤expected a b c*L a b := by
    nlinarith only [(rawVolume ha ab lo.le).1,congrArg (fun i=>c*i) eq]
  have cr : c≤expected a b c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (by omega : L a b≤deficit a b c)).trans price
  have hr : 0<expected a b c := by omega
  have rb : expected a b c≤a*b := by omega
  have E0 : 0<a*b-expected a b c := by omega
  have kb := ka.le.trans ab
  have base : a+b-2≤a*b-expected a b c := by unfold deficit at big;omega
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,weak⟩ :=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=j) hr rb cr E0 ka.le kb bad mark bank
  obtain ⟨mass,hb,ha',hc,h98⟩:=pay
  have pe' : p≤deficit a b c:=pe
  have Eeq : deficit a b c=a*b-expected a b c:=rfl
  by_cases high : 2*j≤w
  · obtain ⟨wl,s49,s50⟩:=paper724_both_strong_49_50_on_the_genuine_expanded_plane_at_two_h1730
      (τ:=j+1) (h:=j) hr rb cr (by omega) (by omega) (by omega) ka.le kb le_rfl
      (by omega) ka.le kb base mass (by omega) room
      bad mx pc wp pe fix cap peak ub att (by omega) price E0 rfl (by omega) ab edge high mark bank
    have lim := restrict673 (k:=j+1) (t:=j+1) (D:=1+expected a b c*w-c*p)
      (by omega) big lo price wl.le wp pe' (by omega) le_rfl ha' (by simpa using hb)
      (by simpa using hc) h98 (by omega) (fun _=>s49) (s50.trans (Nat.le_add_right _ _))
    omega
  have short := (exactTwo (by omega : 0<c) (wp.trans pe')).mp (small w (by omega)) p wp pe'
  rw [Nat.add_sub_cancel] at short
  have cost : (j+1)*(L a b-w-j)*(p-w)+(j+1)*j*(p-w)=(j+1)*(L a b-w)*(p-w) := by
    rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have lost := weak (by omega)
  change 1+expected a b c*w-c*p+(j+1)*(L a b-w)*(p-w)≤p*(deficit a b c-p)+(j+1)*j*(p-w) at lost
  omega

theorem plan700 (ha : 19≤a) (ab : a≤b) (edge : L a b+5≤c)
    (big : 2*L a b≤deficit a b c) (hj : 2≤j) (ka : j+1<a)
    (len : 2*(j+1)-3+j≤L a b)
    (room : deficit a b c+(j+2)≤expected a b c)
    (fit : ∃ q : Fin b→ℕ, (∑ i,q i)=deficit a b c+(j+1) ∧ (∀ i,0<q i) ∧ Plan a b j q)
    (pay : pay700 (L a b) (deficit a b c) c j)
    (small : short674 (L a b) (deficit a b c) c (expected a b c) (j+1)) :
    GridSpan a b c (expected a b c) := by
  have ll : L a b+2=a+b := by unfold L;omega
  have rr : expected a b c≤a*b := by unfold deficit at big;omega
  let mark := Fin.castLEEmb (by omega : j+1≤expected a b c)
  obtain ⟨q,eq,pos,h⟩:=fit
  have provider : offer Paper721ActualWholeAliasedBank1753 := Bank29.offer91
  exact cuts700 ha ab edge big hj ka len room mark (provider (by omega) ka ab rr q eq pos h mark _) pay small

theorem grid700 (edge : L a b+5≤c) (ok : ready679 a b c j)
    (small : short674 (L a b) (deficit a b c) c (expected a b c) (j+1)) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨ha,ab,_,big,_,_,room,ticket,test⟩:=ok
  unfold test678 at test
  dsimp only at test
  obtain ⟨lt,droom,mass,hb,ha',hc,h98,_⟩:=test
  have len := Nat.le_of_mul_le_mul_left droom (by omega)
  rw [Nat.add_sub_cancel] at hb hc
  exact plan700 (by omega) ab edge (by omega) ticket.1 ticket.2.1 (by omega) room (spend654 ticket)
    ⟨mass,hb,ha',hc,h98⟩ small
#print axioms cuts700
#print axioms plan700
#print axioms grid700
end RectangularH3.Upper.Ridge
