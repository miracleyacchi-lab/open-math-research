import SixOneActualLiteralOwnerCofactor
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module Function MvPolynomial
open scoped BigOperators
noncomputable section

theorem actualD1_sourceOnly_raw_minor_witness {k s : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (i : Fin 3) (side : Bool)
    {P T R : Type*} [Fintype R] [DecidableEq R]
    (owner : P → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (rate : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ)
    (W : Fin (d1ActualM k s (actualD1EvenOwner i)) → ℂ) (hW : W ≠ 0) (hWs : ∑ j,W j=0)
    (Y : Matrix (Fin (d1ActualK k s (d1ActualPacketTarget (i,side))))
      (Fin (d1ActualM k s (actualD1EvenOwner i))) ℂ) (hY : Surjective Y.mulVec)
    (Z : Fin (d1ActualM k s (actualD1EvenOwner i)) → T → ℂ)
    (rows : R → Fin (d1ActualK k s (d1ActualPacketTarget (i,side))) × T)
    (cols : R → Fin (d1ActualM k s (actualD1EvenOwner i)) ⊕ P)
    (ha : ((sourceOnlyPhysicalMatrix Y Z owner
      (fun d j => actualD1SourceOmission hk hs i (owner d) (some j)) rate
      (fun d j => W (actualD1SourceOmission hk hs i (owner d) (some j)))).submatrix rows cols).det ≠ 0) :
    ∃ x : Fin 6 × Fin (3*k+s) × Fin (3*k+s) → ℂ,
      (∀ g', eval x (rawOwnerFrame (B:=Fin (3*k+s)) g').det ≠ 0) ∧
      eval (Sum.elim x (fun z => Z z.1 z.2))
        ((Matrix.submatrix (actualD1SourceOnlyRawMatrix hk hs i (d1ActualPacketTarget (i,side)) owner rate)
          rows cols).det) ≠ 0 := by
  classical
  obtain ⟨x,hdet,hY',hw⟩ := actualD1_raw_frames_with_literal_cofactor hk hs i side Y hY W hW hWs
  let u := actualD1EvenOwner i
  let g := d1ActualPacketTarget (i,side)
  let pos (j : Fin (d1ActualM k s u)) := actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s)
  let nb (d : P) j := actualD1SourceOmission hk hs i (owner d) (some j)
  let U d j := W (nb d j)
  choose c hc hcw using hw
  let M := actualD1SourceOnlyRawMatrix (T:=T) hk hs i g owner rate
  let A := sourceOnlyPhysicalMatrix Y Z owner nb rate U
  let p := Sum.elim x (fun z : Fin (d1ActualM k s u) × T => Z z.1 z.2)
  let a := eval x (rawOwnerFrame (B:=Fin (3*k+s)) g).det
  let sc (q : Fin (d1ActualM k s u) ⊕ P) := a * q.elim (fun _ => 1) (c ∘ owner)
  have he : M.map (eval p) = fun r q => sc q * A r q := by
    change (sourceOnlyMinorMatrix u g (actualD1OwnerRow hk g) pos owner nb rate
      (fun d => actualD1LiteralRawWeight hk hs i (owner d))).map (eval p) = _
    rw [sourceOnlyMinorMatrix_readback u g (actualD1OwnerRow hk g) pos x Z owner nb rate
      (fun d => actualD1LiteralRawWeight hk hs i (owner d)) U (c ∘ owner)
      (fun d j => hcw (owner d) j) (hdet g)]
    have hy' : (fun r l => ((((rawOwnerFrame g).map (eval x))⁻¹ *
      (rawOwnerFrame u).map (eval x)) : Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
        (actualD1OwnerRow hk g r) (pos l)) = Y := funext fun r => funext fun l => hY' r l
    rw [hy']
  have hsc (q) : sc q ≠ 0 := by
    cases q with
    | inl j => exact mul_ne_zero (hdet g) one_ne_zero
    | inr j => exact mul_ne_zero (hdet g) (hc (owner j))
  have heval : (M.submatrix rows cols).map (eval p) =
      A.submatrix rows cols * Matrix.diagonal (sc ∘ cols) := by
    ext r j
    rw [← Matrix.submatrix_map,he,Matrix.mul_diagonal]
    exact mul_comm _ _
  refine ⟨x,hdet,?_⟩
  change eval p (M.submatrix rows cols).det ≠ 0
  rw [RingHom.map_det,RingHom.mapMatrix_apply,heval,Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun j _ => hsc (cols j))
end
end RectangularH3.FirstAxes.SixOne
