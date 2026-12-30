import FAV24IncidenceAssemblyAV3_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : Nat} (P : IncPlan a b r)
@[simp] theorem incL_owner (q:IncQ P) : incOwner P (incL P q)=q.1 := by simp [incL]
@[simp] theorem incU_owner (q:IncQ P) : incOwner P (incU P q)=q.1 := by simp [incU]
theorem incNoFix (i:Fin a) : P.next i≠i := by
 intro he
 exact P.noSelf i (by simpa [he] using P.nextMem i)
@[simp] theorem incS_point (i:Fin a)(h:Fin (P.M i)) : incS P (incPoint P i h)=((h.val+1:Nat):ℂ) := by
 unfold incS incPoint
 rw [P.labels.symm_apply_apply]
theorem incS_sep (q:IncQ P) : incS P (incL P q)≠incS P (incU P q) := by
 rcases q with ⟨i,j,h⟩
 intro he
 change incS P (incPoint P i h.val)=incS P (incPoint P i j) at he
 simp only [incS_point] at he
 have eqn : h.val.val+1=j.val+1 := by exact_mod_cast he
 exact h.property (Fin.ext (Nat.add_right_cancel eqn))
theorem incLU_ne (q:IncQ P) : incL P q≠incU P q :=
 fun he=>incS_sep P q (congrArg (incS P) he)
private theorem incRatio (θ:ℂ) (q:IncQ P) (g:Fin a) :
 (incV P θ (incL P q) g-incV P θ (incU P q) g)/(incS P (incL P q)-incS P (incU P q)) =
 (if g∈P.full q.1 then 1 else 0)+(if 0<P.d q.1 ∧ g=P.special q.1 then θ else 0) := by
 simp only [incV,incL_owner,incU_owner]
 rw [←sub_mul]
 have hs:=sub_ne_zero.mpr (incS_sep P q)
 field_simp [hs]

private theorem incPairScalar (θ:ℂ) (i g:Fin a) (u v:ℂ) :
 (if g=P.next i then u*v else 0) +
   (if g=i ∨ g=P.next i then 0 else
     ((if g∈P.full i then 1 else 0)+(if 0<P.d i ∧ g=P.special i then θ else 0))*u*v) =
 (if g∈P.full i then u*v else 0)+θ*(if 0<P.d i ∧ g=P.special i then u*v else 0) := by
 classical
 by_cases ho:g=i
 · have hn:g≠P.next i := fun he=>incNoFix P i (he.symm.trans ho)
   have hf:g∉P.full i := by simpa [ho] using P.noSelf i
   have hs:¬(0<P.d i ∧ g=P.special i) := fun h=>(P.spAway i h.1).1 (h.2.symm.trans ho)
   simp only [if_neg hn,if_pos (Or.inl ho : g=i ∨ g=P.next i),if_neg hf,if_neg hs]
   ring
 · by_cases hn:g=P.next i
   · have hf:g∈P.full i := by simpa [hn] using P.nextMem i
     have hs:¬(0<P.d i ∧ g=P.special i) := fun h=>(P.spAway i h.1).2 (by simpa [h.2] using hf)
     simp only [if_pos hn,if_pos (Or.inr hn : g=i ∨ g=P.next i),if_pos hf,if_neg hs]
     ring
   · have hor:¬(g=i∨g=P.next i) := fun h=>h.elim ho hn
     simp only [if_neg hn,if_neg hor]
     by_cases hf:g∈P.full i
     · by_cases hs:0<P.d i ∧ g=P.special i
       · simp only [if_pos hf,if_pos hs];ring
       · simp only [if_pos hf,if_neg hs];ring
     · by_cases hs:0<P.d i ∧ g=P.special i
       · simp only [if_neg hf,if_pos hs];ring
       · simp only [if_neg hf,if_neg hs];ring
theorem incPairRead (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) (θ:ℂ)
 (t:TensorIndex a b c) (q:IncQ P) :
 (div0 (incOwner P) P.next (incL P) (incU P) Y Z +
  div1 (incOwner P) P.next (incL P) (incU P) (incS P) (incV P θ) Y Z) t q =
 incFullPairs P Y Z t q+θ*incSpecialPairs P Y Z t q := by
 rcases t with ⟨g,k,w⟩
 simp only [Matrix.add_apply,div0,div1,incFullPairs,incSpecialPairs,incL_owner,incLU_ne P q,false_or]
 rw [incRatio P θ q g]
 exact incPairScalar P θ q.1 g (Y (incL P q) k) (Z (incU P q) w)

theorem incLeadingEq (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) (θ:ℂ) :
 incBase P Y Z+θ • incPerturb P Y Z =
 (tangentMatrix (chartX (incOwner P) P.next (incS P) (incV P θ) 0 1) Y Z).fromCols
  (div0 (incOwner P) P.next (incL P) (incU P) Y Z +
   (1:ℂ) • div1 (incOwner P) P.next (incL P) (incU P) (incS P) (incV P θ) Y Z) := by
 have hx:chartX (incOwner P) P.next (incS P) (incV P θ) 0 1=incBaseX P:=by
   funext t g
   unfold chartX incBaseX
   split <;> simp
 rw [hx,one_smul]
 ext t col
 rcases col with ar|q
 · simp [incBase,incPerturb,Matrix.fromCols]
 · simpa [incBase,incPerturb,Matrix.fromCols,smul_eq_mul] using (incPairRead P Y Z θ t q).symm

theorem grid_of_incidence_common (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (hn:∀i j,(incLocalA P Y i j).det≠0)
 (fill:Function.Surjective (incIdeal P Y Z).mulVec) : GridSpan a b c r := by
 obtain ⟨θ,_,hθ⟩:=affine41FA2039 (incBase P Y Z) (incPerturb P Y Z) (incKernelMatrix P Y Z)
   (incKernelMatrix_cancel P Y Z) (incAugSurj P Y Z hn fill)
 rw [incLeadingEq P Y Z θ] at hθ
 exact grid_of_divided2039 (incOwner P) P.next (incNoFix P) (incL P) (incU P)
   (fun q=>by simp) (incS P) (fun q _=>incS_sep P q) (incV P θ) Y Z 1 hθ
#print axioms incPairRead
#print axioms incLeadingEq
#print axioms grid_of_incidence_common
end
end RectangularH3.FA2039S
