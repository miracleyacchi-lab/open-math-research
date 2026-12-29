import Paper869
import Map871
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange YearEnd
set_option Elab.async false
set_option maxHeartbeats 16500000
set_option maxRecDepth 135000
variable {a b c s l e : ℕ}

theorem gate873 (ha:48≤a) (ab:a≤b) (edge:L a b+5≤c)
    (big:8*L a b<deficit a b c) (cc:2*L a b<c+54)
    (ok:Mini.Exact.gate a b (L a b) (deficit a b c) c (expected a b c) s=true) :
    GridSpan a b c (expected a b c) := by
  simp only [Mini.Exact.gate,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  rcases ok with (((h|h)|h)|h)|⟨i,_,h⟩
  · exact Outside.Batch.hits (by omega) ab h
  · have ll:L a b+2=a+b:=by unfold L;omega
    exact doneGrid ha ab (by omega) h
  · exact stage869 ha ab edge big cc h
  · exact stage869 ha ab edge big cc h
  exact ShiftRoute.grid (s:=i+1) h

theorem highest873 (ha:48≤a) (ab:a≤b) (_edge:L a b+5≤c)
    (_big:8*L a b<deficit a b c) (ct:c≤318)
    (top:c=smallRankHigh0225 a b (expected a b c)) :
    c=expected a b c*L a b/deficit a b c := by
  have ll:L a b+2=a+b:=by unfold L;omega
  have lt:c<Upper a b-1:=by
    have t:=Nat.mul_le_mul (show 47≤a-1 by omega) (show 47≤b-1 by omega)
    unfold Upper;omega
  unfold smallRankHigh0225 at top
  unfold deficit
  omega

theorem unpaid873 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (hard:CurrentP71.hard a b c (expected a b c))
    (box:box865 a b c) (top:c=smallRankHigh0225 a b (expected a b c))
    (bad:¬GridSpan a b c (expected a b c))
    (ll:L a b=l) (ee:deficit a b c=e) :
    let r:=a*b-e
    let C:=r*l/e
    c=C ∧ ¬((e+1)*(l+C)≤a*b*l ∨ e%a=0 ∨ e%b=0) ∧
      (∀ s:ℕ,Mini.Exact.gate a b l e C r s≠true) ∧ e≤a*b*l/(3*l-53) := by
  obtain ⟨_,_,_,ct,cc,big,_,_⟩:=box
  have ab:=st.ordered₁
  have z:L a b+2=a+b:=by unfold L;omega
  have eq:expected a b c+e=a*b:=by unfold deficit at ee big;omega
  have val:=highest873 ha ab edge big ct top
  dsimp only
  rw [show a*b-e=expected a b c by omega,←ll,←ee,←val]
  refine ⟨rfl,?_,fun s t=>bad (gate873 ha ab edge big cc t),?_⟩
  · intro h
    rcases h with u|v|v
    · have w:=(rawVolume (by omega) ab (show L a b≤c by omega)).2
      rw [←ee] at eq
      nlinarith only [u,w,congrArg (fun t=>t*(L a b+c)) eq]
    · exact hard (.inl v)
    exact hard (.inr (.inl v))
  have w:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  apply (Nat.le_div_iff_mul_le (by omega:0<3*L a b-53)).mpr
  have u:=Nat.mul_le_mul_left (deficit a b c) (show 3*L a b-53≤c+L a b by omega)
  rw [←ee] at eq
  nlinarith only [w,u,congrArg (fun t=>t*(c+L a b)) eq]
#print axioms gate873
#print axioms unpaid873
end RectangularH3.Upper.Ridge.Fine
