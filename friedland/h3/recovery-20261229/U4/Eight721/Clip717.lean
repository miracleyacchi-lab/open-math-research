import Peak716
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 32000000
variable {a b c j : ℕ}



/-- Keep both restrictions on the original profile: w=0 or 3≤w, and
    for positive w the expanded dimension is at most w+j(w−2). -/
def clip717 (l e c r j w : ℕ) : Prop :=
  w=1 ∨ w=2 ∨ Paper89.bounded e c r w (charge705 l j w) w
    (if w=0 then e else min e (w+j*(w-2)))
instance (l e c r j w : ℕ) : Decidable (clip717 l e c r j w) := by
  unfold clip717;infer_instance

def scan717 (l e c r j : ℕ) : Bool :=
  (List.range (2*j)).all fun w=>decide (clip717 l e c r j w)
theorem read717 {l e c r j w : ℕ} (h:scan717 l e c r j=true) (hw:w<2*j) :
    clip717 l e c r j w := of_decide_eq_true (List.all_eq_true.mp h w (List.mem_range.mpr hw))

theorem cuts717 (ha : 19≤a) (ab : a≤b) (edge : L a b+5≤c)
    (big : 2*L a b≤deficit a b c) (hj : 2≤j) (ka : j+1<a)
    (len : 2*(j+1)-3+j≤L a b)
    (room : deficit a b c+(j+2)≤expected a b c)
    (mark : Fin (j+1) ↪ Fin (expected a b c))
    (bank : Paper721ActualWholeAliasedBank1753 a b (expected a b c)
      (Fin (expected a b c-c)) (Fin (j+1)) (Fin (a-(j+1))) (Fin (b-(j+1))) mark)
    (pay : pay700 (L a b) (deficit a b c) c j)
    (small : scan717 (L a b) (deficit a b c) c (expected a b c) j=true) :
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
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,_⟩ :=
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
  have thin (pw:0<w) : 3≤w ∧ p≤w+j*(w-2):=
    fresh716 (j:=j) hr rb cr (by omega) ka.le kb mass (by omega) room bad mx fix cap peak ub att
      rfl (by omega) ab edge pw
  have cover:=read717 small (show w<2*j by omega)
  rcases cover with dead|dead|test
  · have :=thin (by omega);omega
  · have :=thin (by omega);omega
  have right : p≤(if w=0 then deficit a b c else min (deficit a b c) (w+j*(w-2))) := by
    split
    · exact pe'
    exact le_min pe' (thin (by omega)).2
  have short:=bounded_sound (B:=charge705 (L a b) j w) (lo:=w) (by omega:0<c) wp pe' test wp right
  have best := cycle704 (h:=j) hr rb cr (by omega) ka.le kb bad mx pc wp pe fix cap peak ub att E0
    rfl (by omega) ab edge (by omega) len mark bank
  exact (not_lt_of_ge best) short

theorem plan717 (ha : 19≤a) (ab : a≤b) (edge : L a b+5≤c)
    (big : 2*L a b≤deficit a b c) (hj : 2≤j) (ka : j+1<a)
    (len : 2*(j+1)-3+j≤L a b)
    (room : deficit a b c+(j+2)≤expected a b c)
    (fit : ∃ q : Fin b→ℕ, (∑ i,q i)=deficit a b c+(j+1) ∧ (∀ i,0<q i) ∧ Plan a b j q)
    (pay : pay700 (L a b) (deficit a b c) c j)
    (small : scan717 (L a b) (deficit a b c) c (expected a b c) j=true) :
    GridSpan a b c (expected a b c) := by
  have ll : L a b+2=a+b := by unfold L;omega
  have rr : expected a b c≤a*b := by unfold deficit at big;omega
  let mark := Fin.castLEEmb (by omega : j+1≤expected a b c)
  obtain ⟨q,eq,pos,h⟩:=fit
  have provider : offer Paper721ActualWholeAliasedBank1753 := Bank29.offer91
  exact cuts717 ha ab edge big hj ka len room mark (provider (by omega) ka ab rr q eq pos h mark _) pay small


def rapid717 (a b c j : ℕ) : Prop :=
  48≤a ∧ a≤b ∧ L a b+5≤c ∧ 2*L a b≤deficit a b c ∧ 2*(j+1)-3+j≤L a b ∧
  deficit a b c+(j+2)≤expected a b c ∧ ticket654 a b (deficit a b c) j ∧
  pay700 (L a b) (deficit a b c) c j ∧ scan717 (L a b) (deficit a b c) c (expected a b c) j=true

instance (a b c j : ℕ) : Decidable (rapid717 a b c j) := by unfold rapid717;infer_instance
theorem grid717 (h:rapid717 a b c j) : GridSpan a b c (expected a b c) := by
  obtain ⟨ha,ab,lo,big,len,room,tick,pay,scan⟩:=h
  exact plan717 (by omega) ab lo big tick.1 tick.2.1 len room (spend654 tick) pay scan
#print axioms cuts717
#print axioms grid717
end RectangularH3.Upper.Ridge
