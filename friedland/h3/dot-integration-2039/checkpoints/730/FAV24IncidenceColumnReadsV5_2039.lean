import FAV24IncidenceColumnsV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : Nat} (P : IncPlan a b r)
@[simp] theorem incOwner_incPoint (i:Fin a) (h:Fin (P.M i)) : incOwner P (incPoint P i h)=i := by simp [incOwner,incPoint]
theorem incLocalF_read (Z:Fin r→Fin c→ℂ) (i:Fin a) (j:Fin (P.M i))
 (v:IncRows P i→ℂ) (g:Fin a) (k:Fin b) (w:Fin c) :
 (incLocalF P Z i j).mulVec v (g,k,w) =
 if hg:g∈P.full i then Z (incPoint P i j) w * v ⟨⟨g,hg⟩,k⟩ else 0 := by
  classical
  by_cases hg:g∈P.full i
  · let ix:IncRows P i:=⟨⟨g,hg⟩,k⟩
    rw [dif_pos hg]
    change (∑q:IncRows P i,incLocalF P Z i j (g,k,w) q*v q)=Z (incPoint P i j) w*v ix
    rw [Finset.sum_eq_single ix]
    · simp [incLocalF,ix]
    · intro q _ hne
      rcases q with ⟨s,u⟩
      have hn : ¬(g=s.val ∧ k=u) := by
        intro ht
        have hs:s=⟨g,hg⟩ := Subtype.ext ht.1.symm
        have hu:u=k := ht.2.symm
        apply hne
        cases hs; cases hu; rfl
      simp [incLocalF,hn]
    · simp
  · rw [dif_neg hg]
    change (∑q:IncRows P i,incLocalF P Z i j (g,k,w) q*v q)=0
    apply Finset.sum_eq_zero
    intro q _
    have hn:g≠q.1.val := by intro he;apply hg;rw [he];exact q.1.property
    simp [incLocalF,hn]
theorem incLocalF_mul_read (Z:Fin r→Fin c→ℂ) (i:Fin a) (j:Fin (P.M i))
 (A:Matrix (IncRows P i) (IncRows P i) ℂ) (g:Fin a) (k:Fin b) (w:Fin c) (col:IncRows P i) :
 (incLocalF P Z i j*A) (g,k,w) col = if hg:g∈P.full i then Z (incPoint P i j) w*A ⟨⟨g,hg⟩,k⟩ col else 0 :=
 incLocalF_read P Z i j (fun q=>A q col) g k w
private theorem incDotSingle {J:Type*} [Fintype J] [DecidableEq J] (x:J→ℂ) (q:J) :
 (∑p:J,x p*(if p=q then 1 else 0))=x q := by
  rw [Finset.sum_eq_single q]
  · simp
  · intro p _ hp; simp [hp]
  · simp
private theorem incTagRead (i:Fin a) (g:Fin a) (h:{h:Fin a//h∈P.full i}) (y z:ℂ) :
 (if hg:g∈P.full i then z*(if (⟨g,hg⟩:{h:Fin a//h∈P.full i})=h then y else 0) else 0)=if g=h.val then y*z else 0 := by
 classical
 by_cases he:g=h.val
 · subst g; simp [h.property,mul_comm]
 · by_cases hg:g∈P.full i
   · have hn:(⟨g,hg⟩:{h:Fin a//h∈P.full i})≠h := fun e=>he (congrArg Subtype.val e)
     simp [hg,hn,he]
   · simp [hg,he]
private theorem incOwnDot (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (h:{h:Fin a//h∈P.full i}) (u:Fin (P.M h.val))
 (g:Fin a) (k:Fin b) (w:Fin c) :
 (∑col:ArmIndex a b c r⊕IncQ P,incBase P Y Z (g,k,w) col*
  (match col with
  | .inl (t,.inr (.inr v))=>if t=incPoint P h.val u then Z (incPoint P i j) v else 0
  | _=>0)) = if g=h.val then Y (incPoint P h.val u) k*Z (incPoint P i j) w else 0 := by
  classical
  let col0:ArmIndex a b c r⊕IncQ P:=.inl (incPoint P h.val u,.inr (.inr w))
  rw [Finset.sum_eq_single col0]
  · by_cases hg:g=h.val
    · simp [col0,incBase,Matrix.fromCols,tangentMatrix,incBaseX,hg]
    · simp [col0,incBase,Matrix.fromCols,tangentMatrix,incBaseX,hg]
  · intro col _ hne
    rcases col with arm|q
    · rcases arm with ⟨t,arm⟩
      rcases arm with ar|ar
      · simp
      · rcases ar with bv|cw
        · simp
        · by_cases ht:t=incPoint P h.val u
          · subst t
            have hw:cw≠w := by intro he;subst cw;exact hne rfl
            simp [incBase,Matrix.fromCols,tangentMatrix,hw]
          · simp [ht]
    · simp
  · simp
theorem incLocalRead (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) (i:Fin a) (j:Fin (P.M i)) :
 incBase P Y Z * incLocalC P Z i j = incLocalF P Z i j * incLocalA P Y i j := by
  classical
  ext t col
  rcases t with ⟨g,k,w⟩
  rw [incLocalF_mul_read P Z i j (incLocalA P Y i j) g k w col]
  change (∑p:ArmIndex a b c r⊕IncQ P,incBase P Y Z (g,k,w) p*incLocalC P Z i j p col)=_
  simp only [incLocalC,incLocalA]
  generalize (P.piv i).symm col=key
  rcases key with h|⟨h,key⟩
  · rw [incDotSingle]
    by_cases hg:g∈P.full i <;> simp [incBase,Matrix.fromCols,incFullPairs,incL,incU,hg,mul_comm]
  · rcases key with uu|u
    · cases uu
      rw [incDotSingle,incTagRead]
      by_cases hg:g=h.val
      · simp [incBase,Matrix.fromCols,tangentMatrix,hg]
      · simp [incBase,Matrix.fromCols,tangentMatrix,hg,Ne.symm hg]
    · change (∑p:ArmIndex a b c r⊕IncQ P,incBase P Y Z (g,k,w) p*
        (match p with
        | .inl (t,.inr (.inr v))=>if t=incPoint P h.val u then Z (incPoint P i j) v else 0
        | _=>0)) =
        (if hg:g∈P.full i then Z (incPoint P i j) w *
          (if (⟨g,hg⟩:{h:Fin a//h∈P.full i})=h then Y (incPoint P h.val u) k else 0) else 0)
      exact (incOwnDot P Y Z i j h u g k w).trans
        (incTagRead P i g h (Y (incPoint P h.val u) k) (Z (incPoint P i j) w)).symm
theorem incTailRead (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) (i:Fin a) (j:Fin (P.M i)) (h:Fin (P.d i)) :
 (incBase P Y Z).mulVec (incTailVector P (c:=c) i j h) = (incLocalF P Z i j).mulVec (incTailLocal P Y i j h) := by
  classical
  funext t
  rcases t with ⟨g,k,w⟩
  rw [incLocalF_read]
  change (∑p:ArmIndex a b c r⊕IncQ P,incBase P Y Z (g,k,w) p*(if p=Sum.inr ⟨i,j,(P.split i j) (.inr h)⟩ then 1 else 0))=_
  rw [incDotSingle]
  by_cases hg:g∈P.full i <;> simp [incBase,Matrix.fromCols,incFullPairs,incL,incU,incTailLocal,hg,mul_comm]
#print axioms incLocalRead
#print axioms incTailRead
end
end RectangularH3.FA2039S
