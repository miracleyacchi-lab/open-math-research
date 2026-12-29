import Actual683
import Middle682
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange PaperPencil MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 140000
local instance (a b r : ℕ) : Fintype (SharedSpine.MarkPairArm a b r) := by
  unfold SharedSpine.MarkPairArm
  infer_instance

/-- An actual maximum of the raw pair problem, its simultaneous subset ranks
    and its expanded dimension. The same p,w will be used throughout. -/
def realized684 (a b c r w p : ℕ) : Prop :=
  ∃ (mu p0 : ℕ) (mx : Fin (r+1) → ℕ),
    (∀ u : PaperRawPairVars1716 a b r (Fin (r-c)) → ℂ,
      ((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank ≤ mu) ∧
    HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w ∧
    p0 ≤ c ∧ w ≤ p ∧ p ≤ a*b-r ∧ p=a*b-r+r*w+r-mx 0 ∧
    (∀ u F, paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F →
      ∀ (t : Fin (r+1)) (s : Fin t.val ↪ Fin r),
        ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank ≤ mx t) ∧
    (∃ u F, paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀ (t : Fin (r+1)) (s : Fin t.val ↪ Fin r),
        ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank = mx t)

theorem extract684 {a b c j : ℕ} (ok : ready679 a b c j)
    (bad : ¬GridSpan a b c (expected a b c)) :
    ∃ w p, realized684 a b c (expected a b c) w p ∧
      old682 a (L a b) (deficit a b c) c (expected a b c) j w p := by
  classical
  have available := (physical681 Paper721ActualWholeAliasedBank1753 Bank29.offer91 ok).1
  obtain ⟨ha,ab,lo,big,hj,_,room,pay,test⟩:=ok
  have ja : j+1<a := pay.2.1
  have ll : L a b+2=a+b := by unfold L;omega
  have eq : expected a b c+deficit a b c=a*b := by unfold deficit at *;omega
  have price : c*deficit a b c≤expected a b c*L a b := by
    nlinarith only [(rawVolume (by omega) ab lo.le).1,congrArg (fun i=>c*i) eq]
  have cr : c≤expected a b c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (by omega : L a b≤deficit a b c)).trans price
  have hr : 0<expected a b c := by omega
  have rb : expected a b c≤a*b := by omega
  have E0 : 0<a*b-expected a b c := by omega
  have ka := ja.le
  have kb := ka.trans ab
  let mark : Fin (j+1) ↪ Fin (expected a b c) := Fin.castLEEmb (by omega)
  have bank := available mark (Fin (expected a b c-c))
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,weak⟩ :=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=j) hr rb cr E0 ka kb bad mark bank
  refine ⟨w,p,⟨mu,p0,mx,cap,peak,pc,wp,pe,fix,ub,att⟩,?_⟩
  unfold test678 at test
  dsimp only at test
  obtain ⟨_,_,mass,_⟩:=test
  unfold deficit at price room mass big
  unfold L at price mass big
  have strong := paper_any_k_same_expanded_original_profile_gives_both_strong_bounds
    (τ:=j+1) (h:=j) hr rb cr (by omega) (by omega) (by omega) ka kb le_rfl
    (by omega) ka kb (by omega) mass (by omega) room bad mx pc wp pe fix cap peak ub att
    (by omega) price E0
  have wl : w≤a+b-2 := by
    by_cases mix : j+(a-1)≤w
    · exact (strong mix mark bank).1.le
    omega
  exact ⟨wl,wp,pe,weak wl,fun mix=>(strong mix mark bank).2⟩

theorem peak684 (x : Record655) (hx : x∈Table680.table)
    (bad : ¬GridSpan x.a x.b x.c (expected x.a x.b x.c)) :
    ∃ w p, realized684 x.a x.b x.c (expected x.a x.b x.c) w p ∧
      old682 x.a (L x.a x.b) (deficit x.a x.b x.c) x.c (expected x.a x.b x.c) x.j w p ∧
      2*x.j≤w ∧ w<x.j+(x.a-1) := by
  obtain ⟨w,p,real,old⟩ := extract684 (Table680.checked x hx) bad
  exact ⟨w,p,real,old,middle682 x hx old⟩
#print axioms extract684
#print axioms peak684
end RectangularH3.Upper.Ridge
