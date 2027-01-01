import U2Stage31
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
variable {a b c e j w p d l r : ℕ}

/-- A necessary bound derived from the first Hall inequality of the actual bank. -/
theorem hallCap32 (hb:0<b) (ok:Bank29.Feasible a b e j) : j*j ≤ e+j := by
  let D := (e+j)/b+1
  let x := (e+j)%b
  let y := b-(x+1)
  have h:= (hall_iff.mpr ok).2.2.2.2.1
  change j*j≤x*Hall19.P a j D D+y*Hall19.P a j D (D-1) at h
  have rough:j*j≤x*D+y*(D-1) := by
    refine h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_left _ ?_)) <;>
      unfold Hall19.P <;> omega
  have xy:x+y+1=b:=by have hx:x<b:=Nat.mod_lt _ hb;unfold y;omega
  have total:x+(D-1)*b=e+j:=by
    dsimp only [D,x]
    rw [Nat.add_sub_cancel,Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have pos:0<D:=Nat.succ_pos _
  have pay:x*D+y*(D-1)+D=e+j+1:=by
    have dx:=Nat.sub_add_cancel (show 1≤D by omega)
    have slide:=congrArg (fun z => (D-1)*z) xy
    have rise:=congrArg (fun z => x*z) dx
    grind
  omega

/-- These are only scalar necessary tests in the present proof. They say
    nothing about the existence of the kernel, Z or the actual arm matrices. -/
def cuts32 (l e c r j w p : ℕ) : Prop :=
  let D:=1+r*w-c*p
  D+(p-w)*(l-w)≤w*(e-p) ∧
  D+(j+1)*(l-w-(j-Bank29.count30 j (w/2)))*(p-w)≤p*(e-p) ∧
  (2*j≤w → D+(j+1)*(l-w)*(p-w)≤p*(e-p))

theorem allMarks32 (hb:0<b) (bound:e+(w+2)<(w+2)*(w+2))
    (first:1+r*w-c*p+(p-w)*(l-w)≤w*(e-p))
    (full:1+r*w-c*p+(w+1)*(l-w)*(p-w)≤p*(e-p))
    (last:1+r*w-c*p+(w+2)*(l-w-((w+1)-Bank29.count30 (w+1) (w/2)))*(p-w)≤p*(e-p))
    (ok:Bank29.Feasible a b e j) : cuts32 l e c r j w p := by
  have q:=hallCap32 hb ok
  have cap:j≤w+1:=by
    by_contra! z
    have hi:=(Nat.mul_le_mul_left j (show w+2≤j by omega))
    have lo:=(Nat.mul_le_mul_right (w+1) (show w+2≤j by omega))
    nlinarith only [q,bound,hi,lo]
  rcases lt_or_eq_of_le cap with small|rfl
  · have all := Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right (p-w) (Nat.mul_le_mul_right (l-w)
        (show j+1≤w+1 by omega))) (1+r*w-c*p)) full
    exact ⟨first,Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _) all,fun _=>all⟩
  exact ⟨first,last,by omega⟩

def example32 (a b c e d w:ℕ) : Prop :=
  let r:=expected a b c
  let l:=L a b
  let p:=w+1
  Strict a b c ∧ c=smallRankHigh0225 a b r ∧ deficit a b c=e ∧
    l+d=e ∧ w=e/d ∧ 501≤b ∧ b≤3499 ∧ 2*b<3*a ∧ 15*d<l ∧ l+5≤c ∧
    three31 b e d ∧ w<l ∧ p≤e ∧
    Bank29.Feasible a b e (w+1) ∧
    (∀ j, Bank29.Feasible a b e j → cuts32 l e c r j w p) ∧
    p*(e-p)<1+r*w-c*p+(w+2)*(l-w)*(p-w)

theorem example32_1 : example32 595 596 343290 1224 35 34 := by
  refine ⟨⟨by decide,by decide,by decide,by decide⟩, by decide +kernel, by decide +kernel,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by unfold three31;decide,by decide,by decide,?_,?_,by decide +kernel⟩
  · exact hall_iff.mp (feasible (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  intro j ok
  exact allMarks32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by unfold Bank29.count30;decide +kernel) ok
#print axioms example32_1

theorem example32_2 : example32 578 578 323095 1189 35 33 := by
  refine ⟨⟨by decide,by decide,by decide,by decide⟩, by decide +kernel, by decide +kernel,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by unfold three31;decide,by decide,by decide,?_,?_,by decide +kernel⟩
  · exact hall_iff.mp (feasible (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  intro j ok
  exact allMarks32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by unfold Bank29.count30;decide +kernel) ok
#print axioms example32_2

theorem example32_3 : example32 560 595 322230 1188 35 33 := by
  refine ⟨⟨by decide,by decide,by decide,by decide⟩, by decide +kernel, by decide +kernel,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by unfold three31;decide,by decide,by decide,?_,?_,by decide +kernel⟩
  · exact hall_iff.mp (feasible (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  intro j ok
  exact allMarks32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by unfold Bank29.count30;decide +kernel) ok
#print axioms example32_3
#print axioms hallCap32
#print axioms allMarks32
#check target31
#print axioms target31
end RectangularH3.U2Jan
