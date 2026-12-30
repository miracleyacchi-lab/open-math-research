import FAR5OriginalSystematicPartVR6MinB2039

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {a b r q k E d L : ℕ}
variable {X:Fin r→Fin a→K} {Y:Fin r→Fin b→K}
  {F:Matrix (Cell a b) (Fin E) K} {shared:Fin q↪Fin r} {dedicated:Fin k↪Fin r}

namespace ArmCharts
variable (C : ArmCharts (L:=L) (d:=d) (X:=X) (Y:=Y) F shared dedicated)

/-- Permit the exact historical row-reduced dedicated A_z, as a literal
field row mixture of selected original physical arm coordinates. No
inverse condition on the mixture is required for soundness: original
arm annihilation implies every such row mixture annihilates it. This
allows the original RREF pivot transcript to be reused if actual
coefficient products certify the literal same old matrix. -/
def mixedA (M:Fin k→Matrix (Fin L) (Fin L) K) (i:Fin k) : Matrix (Fin L) (Cell a b) K :=
  M i*C.A i

theorem zero_with_mix (M:Fin k→Matrix (Fin L) (Fin L) K)
    (γ:Matrix (Fin k) (Fin q) K) (f:Fin q→Cell a b→K)
    (rad : ∀j,∃w:Fin E→K,F.mulVec w=f j)
    (own : ∀j,(armRows X Y (shared j)).mulVec (f j)=0)
    (blend : ∀i,(armRows X Y (dedicated i)).mulVec (∑j,γ i j • f j)=0)
    (inj:Function.Injective (reducedCoupling F C.B (C.mixedA M) γ).mulVec) : ∀j,f j=0 := by
  apply reducedCoupling_zero F C.B (C.mixedA M) γ f (fun j=>C.sharedCover j (f j) (rad j) (own j))
  · intro i
    have he : (C.A i).mulVec (∑j,γ i j • f j)=0 := by
      funext l
      exact congrFun (blend i) (C.dedicatedSelection i l)
    unfold mixedA
    rw [←Matrix.mulVec_mulVec,he,Matrix.mulVec_zero]
  · exact inj

end ArmCharts
end

noncomputable section
variable {a b r q k p n0 W0 out E d L : ℕ} [Fact (Nat.Prime p)]

/-- Exact original Part bridge with the historical reduced A_z chosen
as literal row mixtures, verified at the actual modular coefficients.
No row-space comparison or inverse hypothesis is silently assumed. -/
theorem part_of_reduced_original_mixed (marks:(Fin q⊕Fin k)↪Fin r)
    (W:FACombo.ZRows k q) (x:FACombo.ZRows r a) (y:FACombo.ZRows r b)
    (radial : RestrictedRadialChart (n0:=n0) (W0:=W0) (out:=out) (e:=E)
      (castX (p:=p) x) (castY (p:=p) y))
    (arms : ArmCharts (L:=L) (d:=d) (X:=castX (p:=p) x) (Y:=castY (p:=p) y)
      radial.F (sharedMarks marks) (dedicatedMarks marks))
    (M:Fin k→Matrix (Fin L) (Fin L) (ZMod p))
    (inj:Function.Injective (reducedCoupling radial.F arms.B (arms.mixedA M) (gamma (p:=p) W)).mulVec) :
    FACombo.Part a b r (q+k) k := by
  apply FACombo.systematic (p:=p) marks W x y
  intro f rad own blend
  have hblend (i:Fin k) : (armRows (castX (p:=p) x) (castY (p:=p) y) (dedicatedMarks marks i)).mulVec
      (∑j:Fin q,gamma (p:=p) W i j • flat (f j))=0 := by
    rw [blendRead W f i]
    exact armRead x y (marks (.inr i)) (FACombo.blend W f i) (blend i)
  have z := arms.zero_with_mix M (gamma (p:=p) W) (fun j=>flat (f j))
    (fun j=>radial.cover (flat (f j)) (radRead x y (f j) (rad j)))
    (fun j=>armRead x y (marks (.inl j)) (f j) (own j)) hblend inj
  intro j
  funext u v
  exact congrFun (z j) (u,v)

#print axioms ArmCharts.zero_with_mix
#print axioms part_of_reduced_original_mixed
end
end FACombo.R5
