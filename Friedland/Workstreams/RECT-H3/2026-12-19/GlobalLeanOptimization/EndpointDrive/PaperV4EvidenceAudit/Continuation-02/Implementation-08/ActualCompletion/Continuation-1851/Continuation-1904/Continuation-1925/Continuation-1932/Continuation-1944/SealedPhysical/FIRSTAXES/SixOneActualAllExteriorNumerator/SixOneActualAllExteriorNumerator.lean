import SixOneActualExteriorPartition
import SixOneActualASharedSourceMinor
import SixOneLiteralFrameReadback
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

abbrev D1PhysicalVar (k s U : ℕ) :=
  SourceSharedVar (Fin 6) (Fin (3*k+s)) (ActualD1Label k s) (Fin (2*(3*k+s)+U-1))

def actualD1OtherOrdinaryNumerator {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (g donor : Fin 6) :
    Matrix (Fin (d1ActualK k s g) × Fin (d1ActualThirdWidth U g))
      (ActualD1ExteriorOther k s g donor) (MvPolynomial (D1PhysicalVar k s U) ℂ) :=
  Matrix.of fun p j =>
    rename Sum.inl
      ((((rawOwnerFrame g).adjugate * rawOwnerFrame j.1.val) :
        Matrix (Fin (3*k+s)) (Fin (3*k+s)) (MvPolynomial (Fin 6 × Fin (3*k+s) × Fin (3*k+s)) ℂ))
        (actualD1OwnerRow hk g p.1) (actualD1OwnerMarkPos hk (actualD1ExteriorOtherEmbed k s g donor j))) *
      sourceSharedThirdNumerator g (actualD1ThirdFrameIndex hk hs hU g) (actualD1RemovedEmbed k s g)
        (actualD1ExteriorOtherEmbed k s g donor j) p.2

def actualD1AllExteriorNumerator {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3) (side : Bool) {P : Type}
    (ev : P → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (rate : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ) :
    let g := d1ActualPacketTarget (i,side)
    let u := actualD1EvenOwner i
    Matrix (Fin (d1ActualK k s g) × Fin (d1ActualThirdWidth U g))
      ((Fin (d1ActualM k s u) ⊕ P) ⊕ ActualD1ExteriorOther k s g u)
      (MvPolynomial (D1PhysicalVar k s U) ℂ) :=
  let g := d1ActualPacketTarget (i,side)
  Matrix.fromCols
    ((actualD1SourceOnlyRawMatrix hk hs i g ev rate).map
      (sourceSharedSubst g (actualD1ThirdFrameIndex hk hs hU g) (actualD1RemovedEmbed k s g)
        (actualD1SourceLabelEmbed k s i)))
    (actualD1OtherOrdinaryNumerator hk hs hU g (actualD1EvenOwner i))

theorem actualD1OtherOrdinaryNumerator_eval {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (g u : Fin 6) (p : D1PhysicalVar k s U → ℂ)
    (hO : eval (p ∘ Sum.inl) (rawOwnerFrame (B:=Fin (3*k+s)) g).det ≠ 0)
    (hT : eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) g
      (actualD1ThirdFrameIndex hk hs hU g) (actualD1RemovedEmbed k s g)).det ≠ 0) :
    let x := p ∘ Sum.inl
    let E := actualD1ThirdFrameIndex hk hs hU g
    let rm := actualD1RemovedEmbed k s g
    let F := (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).map (eval p)
    let a := eval x (rawOwnerFrame (B:=Fin (3*k+s)) g).det
    let b := eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).det
    ((actualD1OtherOrdinaryNumerator hk hs hU g u).map (eval p)) =
      (a*b) • Matrix.of fun r j =>
        ((((rawOwnerFrame g).map (eval x))⁻¹ *
          (rawOwnerFrame j.1.val).map (eval x)) : Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
          (actualD1OwnerRow hk g r.1) (actualD1OwnerMarkPos hk (actualD1ExteriorOtherEmbed k s g u j)) *
        (F⁻¹.mulVec (fun c => p (Sum.inr (Sum.inl (actualD1ExteriorOtherEmbed k s g u j,c)))))
          (E.symm (Sum.inr r.2)) := by
  classical
  dsimp only
  let x := p ∘ Sum.inl
  ext r j
  simp only [actualD1OtherOrdinaryNumerator,Matrix.map_apply,Matrix.of_apply,map_mul,eval_rename]
  let t : Fin (U - (if g.val%2=0 then 1 else 0)) := r.2
  have hth := sourceSharedThirdNumerator_readback g (actualD1ThirdFrameIndex hk hs hU g)
    (actualD1RemovedEmbed k s g) p (actualD1ExteriorOtherEmbed k s g u j) t hT
  rw [hth]
  let N : Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ :=
    (((rawOwnerFrame g).map (eval x))⁻¹ * (rawOwnerFrame j.1.val).map (eval x))
  have hn : ((((rawOwnerFrame g).adjugate * rawOwnerFrame j.1.val) :
      Matrix (Fin (3*k+s)) (Fin (3*k+s)) (MvPolynomial (Fin 6 × Fin (3*k+s) × Fin (3*k+s)) ℂ)).map
        (eval x)) = eval x (rawOwnerFrame (B:=Fin (3*k+s)) g).det • N := by
    rw [Matrix.map_mul,rawOwner_inv_numerator x g hO,Matrix.smul_mul]
  rw [show eval x (((rawOwnerFrame g).adjugate * rawOwnerFrame j.1.val :
      Matrix (Fin (3*k+s)) (Fin (3*k+s)) (MvPolynomial (Fin 6 × Fin (3*k+s) × Fin (3*k+s)) ℂ))
        (actualD1OwnerRow hk g r.1) (actualD1OwnerMarkPos hk (actualD1ExteriorOtherEmbed k s g u j))) =
      eval x (rawOwnerFrame (B:=Fin (3*k+s)) g).det *
        N (actualD1OwnerRow hk g r.1) (actualD1OwnerMarkPos hk (actualD1ExteriorOtherEmbed k s g u j))
      from congrFun (congrFun hn _) _]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
  ring
end
end RectangularH3.FirstAxes.SixOne
