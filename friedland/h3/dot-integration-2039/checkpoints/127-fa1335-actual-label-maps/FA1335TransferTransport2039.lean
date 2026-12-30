import FA1335PhysicalTransfer2039
namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S RectangularH3 Matrix
noncomputable section

/-- Only a change of exact finite coordinate types, never a change of
physical mark or an independent projected space. -/
def castRecipe2039 {n k d n' k' d' : ℕ} (hn : n=n') (hk : k=k') (hd : d=d') :
    SlotRecipe2039 n k d → SlotRecipe2039 n' k' d' := by
  subst n';subst k';subst d'
  exact id

theorem castRecipe_cancel2039 {n k d n' k' d' : ℕ} (hn : n=n') (hk : k=k') (hd : d=d')
    (R : SlotRecipe2039 n k d) :
    castRecipe2039 hn.symm hk.symm hd.symm (castRecipe2039 hn hk hd R)=R := by
  subst n';subst k';subst d'
  rfl

theorem castRecipe_pivot2039 {n k d n' k' d' : ℕ} (hn : n=n') (hk : k=k') (hd : d=d')
    (R : SlotRecipe2039 n k d) :
    (castRecipe2039 hn hk hd R).pivot=Fin.cast hn R.pivot := by
  subst n';subst k';subst d'
  rfl

/-- The transfer theorem under equal literal owner sizes. These casts
only reindex exactly equal finite types; row equality is the physical
label map, not a geometric independence assertion. -/
theorem actualTransferBoxReindexed {n s d : ℕ} (p : Fin ntr)
    (hn : n=pm p) (hs : s=ps p) (hd : d=pd p)
    (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ)
    (U : Matrix (Fin n) (Fin b) ℂ) (V : Matrix (Fin s) (Fin b) ℂ)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ)
    (hU : ∀i,U i=sourceRows p Y (Fin.cast hn i))
    (hV : ∀i,V i=nextRows p Y (Fin.cast hs i))
    (quot : Packet.QuotientSplit V F)
    (Vr : Function.Surjective V.mulVec)
    (spark : Packet.Spark (U*F))
    (recipe : SlotRecipe2039 n (b-s) d)
    (hRecipe : castRecipe2039 hn (congrArg (fun x=>b-x) hs) hd recipe=trueRecipe p) :
    Packet.box (Packet.axis (dest p)) (Matrix.vecMul (recipe.row (U*F)) U)
      (Z (evalMark p))∈(actualT Y Z).mulVecLin.range := by
  subst n s d
  have eqU : U=sourceRows p Y := by funext i; exact hU i
  have eqV : V=nextRows p Y := by funext i; exact hV i
  subst U V
  change recipe=trueRecipe p at hRecipe
  rw [hRecipe]
  exact actualTransferBox p Y Z F quot Vr spark

#print axioms castRecipe_cancel2039
#print axioms castRecipe_pivot2039
#print axioms actualTransferBoxReindexed
end
end RectangularH3.FAActual13352039

namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S

/-- Transport exactly the same selected-coordinate equivalence,
terminal mask and selected pivot, across equal literal dimensions. -/
theorem transferRecipe_congr_cast2039 {n k d n' k' d' : ℕ}
    (hn : n=n') (hk : k=k') (hd : d=d')
    (e : Fin k⊕Fin d≃Fin n) (e' : Fin k'⊕Fin d'≃Fin n')
    (j : Fin d) (j' : Fin d') (kind : Bool)
    (mask : Fin n → Bool) (mask' : Fin n' → Bool)
    (he : ∀x,Fin.cast hn (e x)=e' (Sum.map (Fin.cast hk) (Fin.cast hd) x))
    (hj : Fin.cast hd j=j') (hm : ∀x,mask x=mask' (Fin.cast hn x)) :
    castRecipe2039 hn hk hd (transferRecipe2039 e j kind mask)=
      transferRecipe2039 e' j' kind mask' := by
  subst n' k' d'
  have eq : e=e' := by
    apply Equiv.ext
    intro x
    have h := he x
    cases x <;> exact h
  have hm' : mask=mask' := funext hm
  change j=j' at hj
  subst e' j' mask'
  rfl

#print axioms transferRecipe_congr_cast2039
end RectangularH3.FAActual13352039
