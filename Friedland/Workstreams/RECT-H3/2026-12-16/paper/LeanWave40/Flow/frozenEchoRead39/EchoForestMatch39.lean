import EchoForestTolls39
import EchoForestFields39

/-! Every one of the retained integer rows is proved to be a scalar
multiple of a real equation; any repetition would violate the inverse
guard independently. -/
namespace RectangularH3.Wide29.Forest39.Raster.Sheet
noncomputable section
variable {j t k q n den : ℕ} [NeZero q] [NeZero t] [NeZero k] [NeZero j]
    {B : Sheet j t k q n} {A : ℕ → ℕ → ℕ} {L : Plan}

theorem selected (a : B.basic) (ok : B.clear den=true) (o : Fin n)
    (w : B.matchesRow den A L o.val=true) :
    ∃ y, EqRow B.frame B.address 0 0 y ∧ LiftRow (lhs A o) y := by
  let r := fit j (L.first o.val)
  let m := fit j (L.arg o.val)
  let e := fit t (L.arg o.val)
  let h : ZMod q := L.arg o.val
  let z := L.bit o.val
  change (if L.kind o.val=0 then run n fun i => A o.val i=B.line r.val e.val i
    else if L.kind o.val=1 then
      (run k fun b => B.c b≠L.arg o.val%q) && (run n fun i => A o.val i=B.wind r.val (L.arg o.val%q) i)
    else if L.kind o.val=2 then
      decide (m.val≠r.val) && (run n fun i => A o.val i=B.multi den r.val m.val z i)
    else run n fun i => A o.val i=B.star 0 false 0 i)=true at w
  split at w
  · refine ⟨_,.sums r e,row_map (m:=1) w ?_⟩
    intro i
    rw [one_mul,line_eq]
  split at w
  · rw [Bool.and_eq_true] at w
    have H : h.val=L.arg o.val%q := ZMod.val_natCast _ _
    have ne (b : Fin k) : B.frame.C b≠h := by
      intro e
      exact read w.1 b (by rw [←c_eq,e,H])
    refine ⟨_,.hole r h ne,row_map (m:=1) w.2 ?_⟩
    intro i
    rw [one_mul,←H,wind_eq]
  split at w
  · rw [Bool.and_eq_true] at w
    have ne : m≠r := fun e => of_decide_eq_true w.1 (congrArg Fin.val e)
    exact ⟨_,.mixed r m z ne,row_map w.2 (multi_eq a ok r m z)⟩
  exact ⟨_,.corner,row_map w (star_eq a 0 false 0)⟩

theorem entries [NeZero n] (a : B.basic) (ok : B.clear den=true)
    (w : run (n-1) (fun u => B.matchesRow den A L u)=true)
    (o : Fin n) (ne : o≠aux n) :
    ∃ y, EqRow B.frame B.address 0 0 y ∧ LiftRow (lhs A o) y := by
  have lt : o.val<n-1 := by
    have u : o.val≠n-1 := fun z => ne (Fin.ext z)
    omega
  exact selected a ok o (read w ⟨o.val,lt⟩)

#print axioms selected
#print axioms entries
end
end RectangularH3.Wide29.Forest39.Raster.Sheet
