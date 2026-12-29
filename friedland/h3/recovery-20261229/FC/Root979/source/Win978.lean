import Move977
import Cut967
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 137000
variable {a b c j u:ℕ}

theorem last978 (_ha:19≤a) (ab:7≤b) (kb:j+1≤b)
    (price:c*deficit a b c≤expected a b c*L a b) (edge:L a b+5≤c)
    (big:2*L a b≤deficit a b c) (_hj:2≤j) (ka:j+1<a)
    (len:2*(j+1)-3+j≤L a b)
    (room:deficit a b c+(j+2)≤expected a b c)
    (mark:Fin (j+1) ↪ Fin (expected a b c))
    (bank:Paper721ActualWholeAliasedBank1753 a b (expected a b c)
      (Fin (expected a b c-c)) (Fin (j+1)) (Fin (a-(j+1))) (Fin (b-(j+1))) mark)
    (_hu:2≤u) (uj:u≤j)
    (cover:deficit a b c≤(u+1)*(L a b-(u+1)+1))
    (mass:deficit a b c≤(j+1)*(L a b-(j+1)+1))
    (low:Mini.Exact.small (L a b) (deficit a b c) c (expected a b c) j u=true)
    (a0:a=27)(b0:b=193)(c0:c=433)(j0:j=9)(e0:deficit a b c=1745)(r0:expected a b c=3466) :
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
  have pe' : p≤deficit a b c:=pe
  have Eeq : deficit a b c=a*b-expected a b c:=rfl
  by_cases high : 2*j≤w
  · obtain ⟨wl,s49,s50⟩:=paper724_both_strong_49_50_on_the_genuine_expanded_plane_at_two_h1730_both
      (τ:=j+1) (h:=j) hr rb cr (by omega) (by omega) (by omega) ka.le kb le_rfl
      (by omega) ka.le kb base mass (by omega) room
      bad mx pc wp pe fix cap peak ub att (by omega) price E0 rfl (by omega) ab edge high mark bank
    have l0:a+b-2=218:=by omega
    have en:a*b-expected a b c=1745:=e0
    have W:w=216 ∧ p=1727:=by
      have z49:1+expected a b c*w-c*p+(p-w)*(a+b-2-w)≤w*(a*b-expected a b c-p):=s49
      have z50:1+expected a b c*w-c*p+(j+1)*(a+b-2-w)*(p-w)≤p*(a*b-expected a b c-p):=s50
      rw [en,l0,r0,c0] at z49
      rw [en,l0,r0,c0,j0] at z50
      exact only967 (by omega) (by omega) wp (by omega) z49 z50
    have amount : a*b-expected a b c≤9*(a+b-2-9+1):=by omega
    exact edge977 hr rb cr (by omega) (by omega) (by omega) amount (by omega) bad mx fix cap peak ub att
      rfl (by omega) (by omega) (by omega) r0 en c0 l0 W.2 W.1
  have thin (pw:0<w) : 3≤w ∧ p≤w+u*(w-2):=
    fresh716_both (j:=u) hr rb cr (by omega) (by omega) (by omega) cover (by omega) (by omega)
     bad mx fix cap peak ub att rfl (by omega) ab edge pw
  have best := cycle704_both (h:=j) hr rb cr (by omega) ka.le kb bad mx pc wp pe fix cap peak ub att E0
    rfl (by omega) ab edge (by omega) len mark bank
  exact small868 (by omega) (not_le.mp high) wp pe' thin best low

#print axioms last978
theorem lastFC : GridSpan 27 193 433 3466 := by
  have er:expected 27 193 433=3466:=by decide
  let mark:=Fin.castLEEmb (show 9+1≤expected 27 193 433 by decide)
  have bank:=Bank29.real89 (j:=9) (by decide) (by decide) (by decide:27≤193)
    (by decide:expected 27 193 433≤27*193) (FC.monotoneFeas (by decide:0<193) le_rfl le_rfl rfl (by decide +kernel)) mark (Fin (expected 27 193 433-433))
  rw [←er]
  apply last978 (j:=9) (u:=9) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) mark bank (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) rfl rfl rfl rfl (by decide) er
#print axioms lastFC
end RectangularH3.Upper.Ridge.Fine
