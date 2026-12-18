import PairedJoint186
import SplitCommon154

namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46 RectangularH3.Centered.AmbientCharge
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ}

/-- At an arbitrary common raw point, a full-rank polynomial joint
matrix implies readiness once actual row membership and middle readback
have been established. No coordinate-third assumption occurs here. -/
def ready_of_paired_joint {I : Type} [Fintype I]
    (R : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (D : SplitAddress a r) (g : Fin a)
    (x : RawVar r b → ℂ) (q : RawVar r c → ℂ)
    (F : Matrix (Fin b) (Fin (b-M g)) ℂ)
    (G : Matrix (Fin c) (Fin (c-(M g+M (next.symm g)))) (MvPolynomial (RawVar r c) ℂ))
    (A : I → Matrix (Fin (b-M g)) (Fin (b-M g)) (MvPolynomial (RawVar r b) ℂ))
    (label : I → Fin (b-M g) → Fin r)
    (Y : I → Fin (b-M g) → Coords b)
    (hF : QuotientSplit (labelRows (fun i j => x (i,j)) (cyclicPivotLabel97 R g)) F)
    (hG : QuotientSplit (labelRows (fun i j => q (i,j)) (cyclicThirdLabel97 R next g))
      (G.map (eval q)))
    (hI : Function.Surjective (fun X : Fin (M (next.symm g)) → ℂ =>
      vecMul X (labelRows (fun i j => x (i,j)) (cyclicPivotLabel97 R (next.symm g))*F)))
    (hO : ∀ s j, box (axis g) (Y s j) (fun l => q (label s j,l)) ∈
      splitActual (cyclicPivotFirst97 R) (fun i j => x (i,j)) (fun i j => q (i,j))
        (cyclicPivotFull97 R next) D.center D.slope D.velocity)
    (hY : ∀ s j, vecMul (Y s j) F=((A s).map (eval x)).col j)
    (hR : Function.Surjective (((pairedJoint G A label).map (eval (Sum.elim x q))).mulVec)) :
    ReceiverReady R next D (fun i j => x (i,j)) (fun i j => q (i,j)) g where
  F := F
  G := G.map (eval q)
  middle := hF
  third := hG
  incoming := hI
  T := I × Fin (b-M g)
  Y := fun j => Y j.1 j.2
  Z := fun j k => q (label j.1 j.2,k)
  origins := fun j => hO j.1 j.2
  projected := by
    let B := (pairedJoint G A label).map (eval (Sum.elim x q))
    have hs : span ℂ (Set.range B.col)=⊤ := by
      rw [← Matrix.range_mulVecLin]
      exact LinearMap.range_eq_top.mpr hR
    have he := funext (fun j : I × Fin (b-M g) =>
      (paired_joint_col G A label x q j).trans
        (congrArg (fun y : Coords (b-M g) => pair y
          (vecMul (fun k => q (label j.1 j.2,k)) (G.map (eval q)))) (hY j.1 j.2).symm))
    rw [he] at hs
    exact hs

#print axioms ready_of_paired_joint
end
end RectangularH3.SmallWide.Paired186
