import Box720
import Rate719
import All718
import Seven709
namespace RectangularH3.Upper.Ridge.Eight
open Move Link Backwards107 Backwards107.YearEnd CrossRange
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 140000
variable {a b c e : ℕ}

theorem lookup721 (ha : 48≤a) (ab : a≤b) (hb : b≤119)
    (big : 7*L a b<e) (hi : e≤8*L a b) :
    (ticket654 a b e 9 ∧ cost (L a b) e (endAt a b (L a b) e)) ∨ point a b (L a b) e=true := by
  let l:=L a b
  let p:=(7*l+10)/b+1
  let d:=(e+9)/b+1
  have x:=all718 a ha (by omega)
  have y:=List.all_eq_true.mp x (b-a) (List.mem_range.mpr (by omega))
  dsimp only at y
  rw [show a+(b-a)=b by omega] at y
  have pd : p≤d:=Nat.add_le_add_right (Nat.div_le_div_right (show 7*l+10≤e+9 by omega)) 1
  have dp : (e+9)/b≤(8*l+9)/b := Nat.div_le_div_right (by omega)
  have z:=List.all_eq_true.mp y (d-p) (List.mem_range.mpr (by dsimp only [d,p,l] at *;omega))
  change test a b l (p+(d-p))=true at z
  rw [show p+(d-p)=d by omega] at z
  have lx:low b l d≤e:=by
    have h:=Nat.mul_div_le (e+9) b
    unfold low;dsimp only [d];rw [Nat.add_sub_cancel];omega
  have hx:e≤upper b l d:=by
    have h:=(Nat.div_lt_iff_lt_mul (by omega : 0<b)).mp (Nat.lt_succ_self ((e+9)/b))
    rw [Nat.mul_comm] at h
    have hh:e+9<b*d:=h;unfold upper;omega
  rcases Bool.or_eq_true_iff.mp z with h|h
  · obtain ⟨f,g⟩:=Bool.and_eq_true_iff.mp h
    exact .inl ⟨box720 ha ab lx hx rfl (of_decide_eq_true f),
      cost719 hx rfl (by omega) (of_decide_eq_true g)⟩
  have t:=List.all_eq_true.mp h (e-low b l d) (List.mem_range.mpr (by omega))
  rw [show low b l d+(e-low b l d)=e by omega] at t
  exact .inr t

theorem top721 (ha:48≤a) (ab:a≤b) (hb:b≤119) (lo:L a b<c)
    (big:7*L a b<deficit a b c) (hi:deficit a b c≤8*L a b)
    (top:c=expected a b c*L a b/deficit a b c) :
    GridSpan a b c (expected a b c) ∨ (a,b,c)∈pending := by
  have ll:L a b+2=a+b:=by unfold L;omega
  have hl:94≤L a b:=by omega
  obtain ⟨hc,eq,price⟩:=beforeEight ha ab lo (by omega) hi
  have r2:2*deficit a b c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    nlinarith only [Nat.mul_le_mul_right (deficit a b c) hc,price]
  have er:a*b-deficit a b c=expected a b c:=by omega
  have ec:endAt a b (L a b) (deficit a b c)=c:=by unfold endAt;rw [er];exact top.symm
  have t10 (ticket:ticket654 a b (deficit a b c) 9)
      (good:cost (L a b) (deficit a b c) c ∨
        scan717 (L a b) (deficit a b c) c (expected a b c) 9=true) : GridSpan a b c (expected a b c) := by
    have pay:=strong719 hl big.le hi hc
    rcases good with x|x
    · exact plan705 (j:=9) (by omega) ab (by omega) (by omega) (by decide) (by omega)
        (by omega) (by omega) (spend654 ticket) pay (rate719 hl big.le hi lo price x)
    exact plan717 (j:=9) (by omega) ab (by omega) (by omega) (by decide) (by omega)
      (by omega) (by omega) (spend654 ticket) pay x
  rcases lookup721 ha ab hb big hi with ⟨f,g⟩|t
  · rw [ec] at g;exact .inl (t10 f (.inl g))
  simp only [point,ec,er,Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq] at t
  rcases t with ((h|⟨u,v⟩)|⟨⟨u,v⟩,s⟩)|h
  · have y :=(rawVolume (by omega) ab lo.le).2
    have z:=congrArg (fun x=>x*(L a b+c)) eq
    exfalso
    nlinarith only [y,z,h]
  · exact .inl (t10 u v)
  · exact .inl (plan717 (j:=8) (by omega) ab (by omega) (by omega) (by decide) (by omega)
      (by omega) (by omega) (spend654 u) v s)
  exact .inr h

def final721 (P : Scope) : Scope := fun a b c =>
  final709 P a b c ∧ ((a,b,c)∈pending ∨ 8*L a b<deficit a b c)

theorem reduced721 (P : Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final721 P) := by
  refine (reduced709 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  have big:=p.1.2
  rcases le_or_gt (deficit a b c) (8*L a b) with hi|hi
  · have z : still P a b c:=p.1.1.1.1.1.1.1.1
    have v:=z.2.2
    have ab:=st.ordered₁
    have area :47*47 ≤ Upper a b:=by unfold Upper;exact Nat.mul_le_mul (by omega) (by omega)
    have top:=p.2
    unfold smallRankHigh0225 at top
    have en:c=expected a b c*L a b/deficit a b c:=by unfold deficit;omega
    rcases top721 ha ab (by omega) (by omega) big hi en with paid|left
    · exact paid
    exact w st ⟨⟨p.1,.inl left⟩,p.2⟩ lo gap ha nh hard
  exact w st ⟨⟨p.1,.inr hi⟩,p.2⟩ lo gap ha nh hard
#print axioms top721
#print axioms reduced721
end RectangularH3.Upper.Ridge.Eight
