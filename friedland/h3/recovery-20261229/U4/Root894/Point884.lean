import Both881
import Stair882
import Paper869
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 137000
variable {a b c j u:ℕ}

theorem step884 (w n:ℕ) : Mini.Stair.step w n=staircase877 w n := by
  induction n with
  | zero => simp [Mini.Stair.step,staircase877]
  | succ n ih =>
    unfold staircase877 at ih ⊢
    rw [Mini.Stair.step,Finset.sum_range_succ,ih]

theorem geometry884 (ha:19≤a) (ab:7≤b) (kb:j+1≤b)
    (price:c*deficit a b c≤expected a b c*L a b) (edge:L a b+5≤c)
    (big:2*L a b≤deficit a b c) (hj:2≤j) (ka:j+1<a)
    (len:2*(j+1)-3+j≤L a b)
    (room:deficit a b c+(j+2)≤expected a b c)
    (mark:Fin (j+1) ↪ Fin (expected a b c))
    (bank:Paper721ActualWholeAliasedBank1753 a b (expected a b c)
      (Fin (expected a b c-c)) (Fin (j+1)) (Fin (a-(j+1))) (Fin (b-(j+1))) mark)
    (_hu:2≤u) (uj:u≤j)
    (cover:deficit a b c≤(u+1)*(L a b-(u+1)+1))
    (mass:deficit a b c≤(j+1)*(L a b-(j+1)+1))
    (low:Mini.Stair.small (L a b) (deficit a b c) c (expected a b c) j u=true)
    (top:Mini.Exact.classic (L a b) (deficit a b c) c j ∨
        Mini.Exact.large (L a b) (deficit a b c) c (expected a b c) j=true) :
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
    rcases top with ⟨hb,ha',hc,h98⟩|v
    · have lim := restrict673 (k:=j+1) (t:=j+1) (D:=1+expected a b c*w-c*p)
        (by omega) big lo price wl.le wp pe' (by omega) le_rfl ha' (by simpa using hb)
        (by simpa using hc) h98 (by omega) (fun _=>s49) (s50.trans (Nat.le_add_right _ _))
      omega
    exact large868 (by omega) lo high wl wp pe' s49 s50 v
  have thin (pw:0<w) : 3≤w ∧ p≤w+u*(w-2):=
    fresh716_both (j:=u) hr rb cr (by omega) (by omega) (by omega) cover (by omega) (by omega)
     bad mx fix cap peak ub att rfl (by omega) ab edge pw
  have best := cycle704_both (h:=j) hr rb cr (by omega) ka.le kb bad mx pc wp pe fix cap peak ub att E0
    rfl (by omega) ab edge (by omega) len mark bank
  have thin2 (pw:0<w) : 3≤w ∧ p≤staircase877 w (u+1):=
    growth881 (j:=u) hr rb cr (by omega) (by omega) (by omega) cover (by omega) (by omega)
     bad mx fix cap peak ub att rfl (by omega) ab edge pw
  unfold Mini.Stair.small at low
  have t:=List.all_eq_true.mp low w (List.mem_range.mpr (not_le.mp high))
  rw [Bool.or_eq_true,decide_eq_true_eq,step884] at t
  rcases t with h|h
  · have:=thin (by omega);omega
  have up:p≤(if w=0 then deficit a b c else
      min (min (deficit a b c) (w+u*(w-2))) (staircase877 w (u+1))):=by
    split
    · exact pe'
    exact le_min (le_min pe' (thin (by omega)).2) (thin2 (by omega)).2
  exact (not_lt_of_ge best) (point868 (by omega) wp pe' h wp up)

theorem point884 (ok:Mini.Stair.test a b c j u=true) :
    GridSpan a b c (expected a b c) := by
  have z:(a*b*c+(a+b+c-2)-1)/(a+b+c-2)=expected a b c:=by
    unfold expected;rw [Nat.ceilDiv_eq_add_pred_div]
  simp only [Mini.Stair.test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,z] at ok
  obtain ⟨⟨⟨⟨ha,hb,edge,big,room,price,hj,jt,hu,uj,cover,mass⟩,f⟩,low⟩,high⟩:=ok
  have ll:L a b+2=a+b:=by unfold L;omega
  change 8*L a b<deficit a b c at big
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  change deficit a b c+(j+2)≤expected a b c at room
  obtain ⟨q,qt,qp,plan⟩:=funded859 ha hb hj jt le_rfl le_rfl f
  let mark:=Fin.castLEEmb (show j+1≤expected a b c by omega)
  have bank:=bank729 (j:=j) (by omega) (by omega) (by omega) (show expected a b c≤a*b by omega)
    q qt qp plan mark (Fin (expected a b c-c))
  exact geometry884 (by omega) (by omega) (by omega) price edge (by omega) (by omega) (by omega)
    (by omega) room mark bank hu uj cover mass low high
#print axioms geometry884
#print axioms point884
end RectangularH3.Upper.Ridge.Fine
