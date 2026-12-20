import SixOneActualAllExteriorNumerator
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

theorem actualD1AllExteriorNumerator_eval {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U=6 ∨ U=7) (i : Fin 3) (side : Bool)
    {P : Type} (ev : P → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (rate : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ)
    (p : D1PhysicalVar k s U → ℂ)
    (hO : eval (p ∘ Sum.inl)
      (rawOwnerFrame (B:=Fin (3*k+s)) (d1ActualPacketTarget (i,side))).det ≠ 0)
    (hT : eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) (d1ActualPacketTarget (i,side))
      (actualD1ThirdFrameIndex hk hs hU (d1ActualPacketTarget (i,side)))
      (actualD1RemovedEmbed k s (d1ActualPacketTarget (i,side)))).det ≠ 0) :
    let g := d1ActualPacketTarget (i,side)
    let u := actualD1EvenOwner i
    let x := p ∘ Sum.inl
    let E := actualD1ThirdFrameIndex hk hs hU g
    let F := (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E (actualD1RemovedEmbed k s g)).map (eval p)
    let a := eval x (rawOwnerFrame (B:=Fin (3*k+s)) g).det
    let b := eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E (actualD1RemovedEmbed k s g)).det
    let z := fun l t => p (Sum.inr (Sum.inl (l,t)))
    let R := fun l t => (F⁻¹.mulVec (z l)) (E.symm (Sum.inr t))
    let Q := fun v (r : Fin (d1ActualK k s g)) (l : ActualD1Label k s) =>
      ((((rawOwnerFrame g).map (eval x))⁻¹ * (rawOwnerFrame v).map (eval x)) :
        Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (actualD1OwnerRow hk g r) (actualD1OwnerMarkPos hk l)
    let A := sourceOnlyPhysicalMatrix (fun r j => Q u r (actualD1SourceLabelEmbed k s i j))
      (fun j => R (actualD1SourceLabelEmbed k s i j)) ev
      (fun d j => actualD1SourceOmission hk hs i (ev d) (some j)) rate
      (fun d j => eval x (actualD1LiteralRawWeight hk hs i (ev d) j))
    let B := Matrix.of fun r j =>
      Q j.1.val r.1 (actualD1ExteriorOtherEmbed k s g u j) *
        R (actualD1ExteriorOtherEmbed k s g u j) r.2
    (actualD1AllExteriorNumerator hk hs hU i side ev rate).map (eval p) =
      (a*b) • Matrix.fromCols A B := by
  classical
  dsimp only
  let g := d1ActualPacketTarget (i,side)
  let u := actualD1EvenOwner i
  let J := Fin (d1ActualM k s u)
  let T := Fin (U - (if g.val%2=0 then 1 else 0))
  let x := p ∘ Sum.inl
  let E := actualD1ThirdFrameIndex hk hs hU g
  let rm := actualD1RemovedEmbed k s g
  let src := actualD1SourceLabelEmbed k s i
  let F := (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).map (eval p)
  let a := eval x (rawOwnerFrame (B:=Fin (3*k+s)) g).det
  let b := eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).det
  let z := fun l t => p (Sum.inr (Sum.inl (l,t)))
  let Z (j : J) (t : T) := (F⁻¹.mulVec (z (src j))) (E.symm (Sum.inr t))
  let Y := fun (r : Fin (d1ActualK k s g)) j =>
      ((((rawOwnerFrame g).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) :
        Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
        (actualD1OwnerRow hk g r) (actualD1OwnerMarkPos hk (src j))
  let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
  let ww := fun d j => actualD1LiteralRawWeight hk hs i (ev d) j
  let w := fun d j => eval x (ww d j)
  let M := actualD1SourceOnlyRawMatrix (T:=T) hk hs i g ev rate
  let A := sourceOnlyPhysicalMatrix Y Z ev nb rate w
  let q := Sum.elim x (fun r : J × T => b * Z r.1 r.2)
  have hleft : (M.map (sourceSharedSubst g E rm src)).map (eval p) = M.map (eval q) := by
    ext r c
    change eval p (sourceSharedSubst g E rm src (M r c)) = eval q (M r c)
    rw [sourceSharedSubst_eval_eq g E rm src p]
    have he : (Sum.elim (fun v => p (Sum.inl v)) (fun r : J × T =>
        MvPolynomial.eval p (sourceSharedThirdNumerator g E rm (src r.1) r.2))) = q := by
      funext r
      cases r with
      | inl v => rfl
      | inr jt =>
        exact sourceSharedThirdNumerator_readback g E rm p (src jt.1) jt.2 hT
    rw [he]
  have hM : M.map (eval q) = (a*b) • A := by
    change (sourceOnlyMinorMatrix u g (actualD1OwnerRow hk g)
      (fun j => actualD1OwnerMarkPos hk (src j)) ev nb rate ww).map (eval q) = _
    rw [sourceOnlyMinorMatrix_readback u g (actualD1OwnerRow hk g)
      (fun j => actualD1OwnerMarkPos hk (src j)) x (fun j t => b * Z j t)
      ev nb rate ww w (fun _ => 1) (fun d j => (one_mul _).symm) hO]
    ext r c
    rcases c with j|d
    · change a * 1 * (Y r.1 j * (b * Z j r.2)) = (a*b) * (Y r.1 j * Z j r.2)
      ring
    · change a * 1 * ((∑ j, Y r.1 (nb d j) * rate d j * w d j) * (b * Z (ev d) r.2)) =
        (a*b) * ((∑ j, Y r.1 (nb d j) * rate d j * w d j) * Z (ev d) r.2)
      ring
  have hR := actualD1OtherOrdinaryNumerator_eval hk hs hU g u p hO hT
  ext r c
  cases c with
  | inl j =>
    change ((M.map (sourceSharedSubst g E rm src)).map (eval p)) r j = ((a*b) • A) r j
    rw [hleft,hM]
  | inr j =>
    exact congrFun (congrFun hR r) j
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1AllExteriorNumerator_eval
