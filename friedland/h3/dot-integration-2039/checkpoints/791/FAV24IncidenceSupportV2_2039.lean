import FAV24IncidenceAssemblyBV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : Nat} (P : IncPlan a b r)

def incIdealTag : ((ArmIndex a b c r⊕IncF P)⊕IncK P)→Fin a
| .inl (.inl (_t,.inl i))=>i
| .inl (.inl (t,.inr _))=>incOwner P t
| .inl (.inr p)=>p.2.2.1.val
| .inr p=>P.special p.1

private theorem incLocalC_pair_away (Z:Fin r→Fin c→ℂ) (i:Fin a) (j:Fin (P.M i))
 (q:IncQ P) (hn:q.1≠i) (k:IncRows P i) : incLocalC P Z i j (.inr q) k=0 := by
 classical
 unfold incLocalC
 generalize (P.piv i).symm k=key
 rcases key with h|⟨g,tag⟩
 · have he:(Sum.inr q:ArmIndex a b c r⊕IncQ P)≠.inr ⟨i,j,(P.split i j) (.inl h)⟩ := by
     intro e
     exact hn (congrArg (fun x:IncQ P=>x.1) (Sum.inr.inj e))
   change (if (Sum.inr q:ArmIndex a b c r⊕IncQ P)=.inr ⟨i,j,(P.split i j) (.inl h)⟩ then 1 else 0)=0
   rw [if_neg he]
 · rcases tag with uu|u
   · cases uu
     change (if (Sum.inr q:ArmIndex a b c r⊕IncQ P)=.inl (incPoint P i j,.inl g.val) then 1 else 0)=0
     simp
   · rfl

private theorem incTailK_pair_away (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (h:Fin (P.d i)) (q:IncQ P) (hn:q.1≠i) :
 incTailK P Y Z i j h (.inr q)=0 := by
 classical
 have he:(Sum.inr q:ArmIndex a b c r⊕IncQ P)≠.inr ⟨i,j,(P.split i j) (.inr h)⟩ := by
   intro e
   exact hn (congrArg (fun x:IncQ P=>x.1) (Sum.inr.inj e))
 have hsum : (incLocalC P Z i j).mulVec
     ((incLocalA P Y i j).adjugate.mulVec (incTailLocal P Y i j h)) (.inr q)=0 := by
   change (∑k:IncRows P i,incLocalC P Z i j (.inr q) k *
     ((incLocalA P Y i j).adjugate.mulVec (incTailLocal P Y i j h)) k)=0
   apply Finset.sum_eq_zero
   intro k _
   rw [incLocalC_pair_away P Z i j q hn k,zero_mul]
 change (incLocalA P Y i j).det *
   (if (Sum.inr q:ArmIndex a b c r⊕IncQ P)=.inr ⟨i,j,(P.split i j) (.inr h)⟩ then 1 else 0) -
    (incLocalC P Z i j).mulVec
      ((incLocalA P Y i j).adjugate.mulVec (incTailLocal P Y i j h)) (.inr q)=0
 rw [if_neg he,hsum,mul_zero,sub_zero]

theorem incSpecialSupport (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (g:Fin a)(k:Fin b)(w:Fin c) (p:IncK P) (hn:g≠P.special p.1) :
 incSpecialCols P Y Z (g,k,w) p=0 := by
 classical
 rcases p with ⟨i,j,h⟩
 change (∑col:ArmIndex a b c r⊕IncQ P,incPerturb P Y Z (g,k,w) col*
   incTailK P Y Z i j h col)=0
 apply Finset.sum_eq_zero
 intro col _
 rcases col with ar|q
 · change (0:ℂ)*incTailK P Y Z i j h (.inl ar)=0
   exact zero_mul _
 · by_cases he:q.1=i
   · have htag:¬(0<P.d q.1 ∧ g=P.special q.1) := by
       intro hq
       exact hn (by simpa only [he] using hq.2)
     change (if 0<P.d q.1 ∧ g=P.special q.1 then
       Y (incL P q) k*Z (incU P q) w else 0) * incTailK P Y Z i j h (.inr q)=0
     rw [if_neg htag,zero_mul]
   · rw [incTailK_pair_away P Y Z i j h q he,mul_zero]

theorem incIdeal_support (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) :
 ∀ (g:Fin a) (kw:Fin b×Fin c) (col:(ArmIndex a b c r⊕IncF P)⊕IncK P),
 incIdealTag P col≠g → incIdeal P Y Z (g,kw) col=0 := by
 classical
 intro g kw col hn
 rcases kw with ⟨k,w⟩
 rcases col with (ar|p)|sp
 · rcases ar with ⟨t,arm⟩
   rcases arm with u|v
   · have he:u≠g := hn
     change tangentMatrix (incBaseX P) Y Z (g,k,w) (t,.inl u)=0
     simp [tangentMatrix,he]
   · have he:g≠incOwner P t := Ne.symm hn
     rcases v with x|x
     · change tangentMatrix (incBaseX P) Y Z (g,k,w) (t,.inr (.inl x))=0
       simp [tangentMatrix,incBaseX,he]
     · change tangentMatrix (incBaseX P) Y Z (g,k,w) (t,.inr (.inr x))=0
       simp [tangentMatrix,incBaseX,he]
 · have he:g≠p.2.2.1.val := Ne.symm hn
   change incLocalF P Z p.1 p.2.1 (g,k,w) p.2.2=0
   simp [incLocalF,he]
 · exact incSpecialSupport P Y Z g k w sp (Ne.symm hn)

#print axioms incSpecialSupport
#print axioms incIdeal_support
end
end RectangularH3.FA2039S
