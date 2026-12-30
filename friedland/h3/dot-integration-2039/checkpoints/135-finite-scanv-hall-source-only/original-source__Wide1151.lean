import Wide1149
namespace RectangularH3.Upper.Ridge.WideV24
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2 Reduction980
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 120000
variable {a b c r w p j l e : ℕ}

def branchV (l e c r j t w:ℕ) : Bool :=
  if 2*j≤w then
    let P:=w*(e+l-w)
    cut e c r w ((j+1)*(l-w)) (max w ((1+r*w-P+(c-l-1))/(c-l)))
      (min (min e (P/l)) (w+t*(w-2)))
  else decide (w=1 ∨ w=2) || cut e c r w (charge705 l j w) w
    (if w=0 then e else min e (w+t*(w-2)))
def scanV (l e c r j t:ℕ) : Bool := (List.range l).all (branchV l e c r j t)

theorem allCutsV (ha : 7≤a) (ab : a≤b) (edge : L a b+5≤c)
    (big : L a b≤deficit a b c) (hj : 2≤j) (ka : j+1<a)
    (len : 2*(j+1)-3+j≤L a b)
    (room : deficit a b c+(j+2)≤expected a b c)
    (mark : Fin (j+1) ↪ Fin (expected a b c))
    (bank : Paper721ActualWholeAliasedBank1753 a b (expected a b c)
      (Fin (expected a b c-c)) (Fin (j+1)) (Fin (a-(j+1))) (Fin (b-(j+1))) mark)
    (mass : deficit a b c≤(j+1)*(L a b-(j+1)+1))
    {t:ℕ} (tj:t≤j) (terminal:deficit a b c≤(t+1)*(L a b-(t+1)+1))
    (screen : scanV (L a b) (deficit a b c) c (expected a b c) j t=true) :
    GridSpan a b c (expected a b c) := by
  classical
  by_contra bad
  have ll : L a b+2=a+b := by unfold L;omega
  have lo : L a b<c := by omega
  have eq : expected a b c+deficit a b c=a*b := by unfold deficit at *;omega
  have price : c*deficit a b c≤expected a b c*L a b := by
    exact (volume (a:=a) (b:=b) (c:=c) (by omega) ab (by omega)).2.1
  have cr : c≤expected a b c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (by omega : L a b≤deficit a b c)).trans price
  have hr : 0<expected a b c := by omega
  have rb : expected a b c≤a*b := by omega
  have E0 : 0<a*b-expected a b c := by omega
  have kb := ka.le.trans ab
  have base : a+b-2≤a*b-expected a b c := by unfold deficit at big;omega
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,_⟩ :=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=j) hr rb cr E0 ka.le kb bad mark bank
  have pe' : p≤deficit a b c:=pe
  have Eeq : deficit a b c=a*b-expected a b c:=rfl
  have thin (pw:0<w) : 3≤w ∧ p≤w+t*(w-2):=
    fresh716 (j:=t) hr rb cr (by omega) (by omega) (by omega) terminal (by omega) (by omega) bad mx fix cap peak ub att
      rfl (by omega) ab edge pw
  by_cases high : 2*j≤w
  · obtain ⟨wl,s49,s50⟩:=paper724_both_strong_49_50_on_the_genuine_expanded_plane_at_two_h1730
      (τ:=j+1) (h:=j) hr rb cr (by omega) (by omega) (by omega) ka.le kb le_rfl
      (by omega) ka.le kb base mass (by omega) room
      bad mx pc wp pe fix cap peak ub att (by omega) price E0 rfl (by omega) ab edge high mark bank
    have ok:=List.all_eq_true.mp screen w (List.mem_range.mpr wl)
    simp only [branchV,if_pos high] at ok
    obtain ⟨low,highp⟩:=window (by omega:0<L a b) lo wl.le wp pe' s49
    have right:=le_min highp (thin (by omega)).2
    exact (not_lt_of_ge s50) (checked (by omega:0<c) wp pe' ok low right)
  have low:w<2*j:=by omega
  have wl:w<L a b:=by omega
  have ok:=List.all_eq_true.mp screen w (List.mem_range.mpr wl)
  simp only [branchV,if_neg high,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with dead|test
  · have :=thin (by omega);omega
  have right : p≤(if w=0 then deficit a b c else min (deficit a b c) (w+t*(w-2))) := by
    split
    · exact pe'
    exact le_min pe' (thin (by omega)).2
  have short:=checked (by omega:0<c) wp pe' test wp right
  have best := cycle704 (h:=j) hr rb cr (by omega) ka.le kb bad mx pc wp pe fix cap peak ub att E0
    rfl (by omega) ab edge (by omega) len mark bank
  exact (not_lt_of_ge best) short

theorem allPlanV (ha : 7≤a) (ab : a≤b) (edge : L a b+5≤c)
    (big : L a b≤deficit a b c) (hj : 2≤j) (ka : j+1<a)
    (len : 2*(j+1)-3+j≤L a b)
    (room : deficit a b c+(j+2)≤expected a b c)
    (fit : ∃ q : Fin b→ℕ, (∑ i,q i)=deficit a b c+(j+1) ∧ (∀ i,0<q i) ∧ Plan a b j q)
    (mass : deficit a b c≤(j+1)*(L a b-(j+1)+1))
    {t:ℕ} (tj:t≤j) (terminal:deficit a b c≤(t+1)*(L a b-(t+1)+1))
    (screen : scanV (L a b) (deficit a b c) c (expected a b c) j t=true) :
    GridSpan a b c (expected a b c) := by
  have ll : L a b+2=a+b := by unfold L;omega
  have rr : expected a b c≤a*b := by unfold deficit at big;omega
  let mark := Fin.castLEEmb (by omega : j+1≤expected a b c)
  obtain ⟨q,eq,pos,h⟩:=fit
  have provider : offer Paper721ActualWholeAliasedBank1753 := Bank29.offer91
  exact allCutsV ha ab edge big hj ka len room mark (provider (by omega) ka ab rr q eq pos h mark _) mass tj terminal screen

noncomputable def acceptsV (a b c j t:ℕ):Bool :=
  let l:=L a b
  let e:=deficit a b c
  let r:=expected a b c
  decide (7≤a ∧ a≤b ∧ l+5≤c ∧ l≤e ∧ 2≤j ∧ j+1<a ∧ 2*(j+1)-3+j≤l ∧ e+(j+2)≤r ∧
    e≤(j+1)*(l-(j+1)+1) ∧ t≤j ∧ e≤(t+1)*(l-(t+1)+1)) &&
    (Bank29.check101 a b e j || check103 a b e j) && scanV l e c r j t

theorem gridV {a b c j t:ℕ} (test:acceptsV a b c j t=true) :
    GridSpan a b c (expected a b c) := by
  unfold acceptsV at test
  dsimp only at test
  obtain ⟨left,screen⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨raw,marks⟩:=Bool.and_eq_true_iff.mp left
  obtain ⟨ha,ab,edge,big,hj,ka,len,room,mass,tj,terminal⟩:=of_decide_eq_true raw
  have ll:L a b+2=a+b:=by unfold L;omega
  have rr:expected a b c≤a*b:=by unfold deficit at big;omega
  rcases Bool.or_eq_true_iff.mp marks with one|two
  · let mark:=Fin.castLEEmb (show j+1≤expected a b c by omega)
    exact allCutsV ha ab edge big hj ka len room mark
      (Bank29.real89 (by omega) ka ab rr (Bank29.use101 one) mark _) mass tj terminal screen
  exact allPlanV ha ab edge big hj ka len room (use103 (by omega) (by omega) ka two) mass tj terminal screen

#print axioms gridV
#print axioms allCutsV
#print axioms allPlanV
end RectangularH3.Upper.Ridge.WideV24
