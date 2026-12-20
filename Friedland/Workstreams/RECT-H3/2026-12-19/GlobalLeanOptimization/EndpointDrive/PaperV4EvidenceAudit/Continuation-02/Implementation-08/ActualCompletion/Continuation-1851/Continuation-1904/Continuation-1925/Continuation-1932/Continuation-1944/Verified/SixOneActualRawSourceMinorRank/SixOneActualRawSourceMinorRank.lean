import SixOneActualASharedSourceMinor
import Mathlib.LinearAlgebra.Matrix.Rank
import SixOneRawOwnerPairNumerator
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module Function MvPolynomial
open scoped BigOperators
noncomputable section

theorem actualD1_raw_source_minor_rank {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3) (side : Bool) {P : Type} [Fintype P]
    (ev : P → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (rate : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ)
    (r : ℕ)
    (rows : Fin r ↪ Fin (d1ActualK k s (d1ActualPacketTarget (i,side))) ×
      Fin (d1ActualThirdWidth U (d1ActualPacketTarget (i,side))))
    (cols : Fin r ↪ Fin (d1ActualM k s (actualD1EvenOwner i)) ⊕ P)
    (p : SourceSharedVar (Fin 6) (Fin (3*k+s)) (ActualD1Label k s) (Fin (2*(3*k+s)+U-1)) → ℂ)
    (howner : eval (p ∘ Sum.inl)
      (rawOwnerFrame (B:=Fin (3*k+s)) (d1ActualPacketTarget (i,side))).det ≠ 0)
    (hthird : eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) (d1ActualPacketTarget (i,side))
      (actualD1ThirdFrameIndex hk hs hU (d1ActualPacketTarget (i,side)))
      (actualD1RemovedEmbed k s (d1ActualPacketTarget (i,side)))).det ≠ 0)
    (hminor : eval p (sourceSharedSubst (d1ActualPacketTarget (i,side))
      (actualD1ThirdFrameIndex hk hs hU (d1ActualPacketTarget (i,side)))
      (actualD1RemovedEmbed k s (d1ActualPacketTarget (i,side))) (actualD1SourceLabelEmbed k s i)
      ((Matrix.submatrix (actualD1SourceOnlyRawMatrix hk hs i
        (d1ActualPacketTarget (i,side)) ev rate) rows cols).det)) ≠ 0) :
    let g := d1ActualPacketTarget (i,side)
    let u := actualD1EvenOwner i
    let x := p ∘ Sum.inl
    let E := actualD1ThirdFrameIndex hk hs hU g
    let F := (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E (actualD1RemovedEmbed k s g)).map (eval p)
    let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
    let Q := rawOwnerProjection x g (actualD1OwnerRow hk g)
    let Y := fun k' j => Q (((rawOwnerFrame u).map (eval x)).col
      (actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s))) k'
    let Z := fun j t => (F⁻¹.mulVec (z (actualD1SourceLabelEmbed k s i j))) (E.symm (Sum.inr t))
    let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
    let w := fun d j => eval x (actualD1LiteralRawWeight hk hs i (ev d) j)
    r ≤ finrank ℂ (LinearMap.range (sourceOnlyPhysicalMatrix Y Z ev nb rate w).mulVecLin) := by
  classical
  dsimp only
  let g := d1ActualPacketTarget (i,side)
  let u := actualD1EvenOwner i
  let T := Fin (U - (if g.val % 2=0 then 1 else 0))
  let x := p ∘ Sum.inl
  let E := actualD1ThirdFrameIndex hk hs hU g
  let rm := actualD1RemovedEmbed k s g
  let F := (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).map (eval p)
  let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
  let Q := rawOwnerProjection x g (actualD1OwnerRow hk g)
  let pos (j : Fin (d1ActualM k s u)) := actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s)
  let Y := fun k j => Q (((rawOwnerFrame u).map (eval x)).col (pos j)) k
  let Z := fun j t => (F⁻¹.mulVec (z (actualD1SourceLabelEmbed k s i j))) (E.symm (Sum.inr t))
  let a := eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).det
  let b := eval x (rawOwnerFrame (B:=Fin (3*k+s)) g).det
  let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
  let ww := fun d j => actualD1LiteralRawWeight hk hs i (ev d) j
  let w := fun d j => eval x (ww d j)
  let M := actualD1SourceOnlyRawMatrix (T:=T) hk hs i g ev rate
  let A := sourceOnlyPhysicalMatrix Y Z ev nb rate w
  have hz (j) (t : T) :
      eval p (sourceSharedThirdNumerator g E rm (actualD1SourceLabelEmbed k s i j) t) = a * Z j t :=
    sourceSharedThirdNumerator_readback _ _ _ _ _ _ hthird
  change eval p (sourceSharedSubst g E rm (actualD1SourceLabelEmbed k s i)
    (M.submatrix rows cols).det) ≠ 0 at hminor
  have hsubst := sourceSharedSubst_eval_eq g E rm (actualD1SourceLabelEmbed k s i) p
    (M.submatrix rows cols).det
  rw [hsubst] at hminor
  have hefun : (Sum.elim (fun v => p (Sum.inl v)) (fun q =>
      MvPolynomial.eval p (sourceSharedThirdNumerator g E rm (actualD1SourceLabelEmbed k s i q.1) q.2))) =
      Sum.elim x (fun q : Fin (d1ActualM k s (actualD1EvenOwner i)) × T => a * Z q.1 q.2) := by
    funext q
    rcases q with v|⟨j,t⟩
    · rfl
    · exact hz j t
  rw [hefun] at hminor
  let q := Sum.elim x (fun q : Fin (d1ActualM k s (actualD1EvenOwner i)) × T => a * Z q.1 q.2)
  have heval : M.map (eval q) = (b*a) • A := by
    change (sourceOnlyMinorMatrix u g (actualD1OwnerRow hk g) pos ev nb rate ww).map (eval q) = _
    rw [sourceOnlyMinorMatrix_readback u g (actualD1OwnerRow hk g) pos x
      (fun j t => a * Z j t) ev nb rate ww w (fun _ => 1)
      (fun d j => (one_mul _).symm) howner]
    have hy : (fun r j => ((((rawOwnerFrame g).map (eval x))⁻¹ *
      (rawOwnerFrame u).map (eval x)) : Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
        (actualD1OwnerRow hk g r) (pos j)) = Y := rfl
    rw [hy]
    ext p c
    rcases c with j|d
    · change b * 1 * (Y p.1 j * (a * Z j p.2)) = (b*a) * (Y p.1 j * Z j p.2)
      ring
    · change b * 1 * ((∑ j, Y p.1 (nb d j) * rate d j * w d j) * (a * Z (ev d) p.2)) =
        (b*a) * ((∑ j, Y p.1 (nb d j) * rate d j * w d j) * Z (ev d) p.2)
      ring
  let rows' : Fin r → Fin (d1ActualK k s g) × T := rows
  change eval q (M.submatrix rows' cols).det ≠ 0 at hminor
  have hmap := Matrix.submatrix_map (MvPolynomial.eval q) rows' cols M
  have hsm : ((b*a) • A).submatrix rows' cols = (b*a) • A.submatrix rows' cols := rfl
  rw [RingHom.map_det,RingHom.mapMatrix_apply,← hmap,heval,hsm,Matrix.det_smul] at hminor
  have hd := (mul_ne_zero_iff.mp hminor).2
  change r ≤ A.rank
  exact calc
    r = (A.submatrix rows' cols).rank := by rw [Matrix.rank_of_det_ne_zero hd,Fintype.card_fin]
    _ ≤ A.rank := Matrix.rank_submatrix_le _ _ _
end
end RectangularH3.FirstAxes.SixOne
