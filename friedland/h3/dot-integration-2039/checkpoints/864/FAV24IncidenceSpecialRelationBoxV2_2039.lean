import FAV24IncidencePerturbRead2039
import FAV24ReceiverRank2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r:Nat} (P:IncPlan a b r)

theorem incPerturbRelation_read (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (α:Fin (P.M i)→ℂ)
 (γ:∀g:{g:Fin a//g∈P.full i},Fin (P.M g.val)→ℂ)
 (t:TensorIndex a b c) :
 (incPerturb P Y Z).mulVec ((incLocalC P Z i j).mulVec (incRelationCoeff P i j α γ)+
   (incLocalTailD P (c:=c) i j).mulVec (incRelationTail P i j α)) t =
 (∑h:Fin (P.f i), incSpecialPairs P Y Z t ⟨i,j,(P.split i j) (.inl h)⟩ *
   α ((P.split i j) (.inl h)).val)+
 (∑h:Fin (P.d i), incSpecialPairs P Y Z t ⟨i,j,(P.split i j) (.inr h)⟩ *
   α ((P.split i j) (.inr h)).val) := by
 rw [Matrix.mulVec_add]
 change (incPerturb P Y Z).mulVec ((incLocalC P Z i j).mulVec (incRelationCoeff P i j α γ)) t +
    (incPerturb P Y Z).mulVec ((incLocalTailD P (c:=c) i j).mulVec (incRelationTail P i j α)) t = _
 rw [incPerturbC_action,incPerturbD_action]
 simp only [incRelationCoeff,Equiv.symm_apply_apply,incRelationTail]

#print axioms incPerturbRelation_read

private theorem incSpecialOrdinary (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (t:Fin r) (g:Fin a) :
 Packet.box (Packet.axis g) (Y t) (Z t)∈(incIdeal P Y Z).mulVecLin.range := by
 classical
 let T:=incIdeal P Y Z
 let j:((ArmIndex a b c r⊕IncF P)⊕IncK P):=.inl (.inl (t,.inl g))
 have he:Packet.box (Packet.axis g) (Y t) (Z t)=fun i=>T i j := by
   ext i
   rcases i with ⟨i,k,w⟩
   change (if g=i then 1 else 0)*(Y t k*Z t w)=(if g=i then Y t k*Z t w else 0)
   split <;> simp
 rw [he]
 refine ⟨Pi.single j 1,?_⟩
 ext i
 simp [Matrix.mulVec, T]

theorem incSpecialRelationBox (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (α:Fin (P.M i)→ℂ)
 (γ:∀g:{g:Fin a//g∈P.full i},Fin (P.M g.val)→ℂ)
 (hd:0<P.d i) (hn:(incLocalA P Y i j).det≠0)
 (hRel:∀g:{g:Fin a//g∈P.full i},∀k:Fin b,
   (∑h:Fin (P.M i),Y (incPoint P i h) k*α h)+
     (∑u:Fin (P.M g.val),Y (incPoint P g.val u) k*γ g u)=0) :
 Packet.box (Packet.axis (P.special i))
   (fun k=>∑h:Fin (P.M i),Y (incPoint P i h) k*α h)
   (Z (incPoint P i j))∈(incIdeal P Y Z).mulVecLin.range := by
 classical
 let x:=incRelationCoeff P i j α γ
 let w:=incRelationTail P i j α
 let T:=incIdeal P Y Z
 have hCancel:=incRelationCancel P Y i j α γ hRel
 have hbank:=incLocalTailBank_span P Y Z i j x w hn hCancel
 have hm:=incLocalSpecialCombination_mem P Y Z i j ((incLocalA P Y i j).det⁻¹ • w)
 rw [hbank] at hm
 have hj:=incSpecialOrdinary P Y Z (incPoint P i j) (P.special i)
 have ht:=Submodule.add_mem T.mulVecLin.range hm (Submodule.smul_mem _ (α j) hj)
 have he:(incPerturb P Y Z).mulVec ((incLocalC P Z i j).mulVec x+
     (incLocalTailD P (c:=c) i j).mulVec w)+
     α j • Packet.box (Packet.axis (P.special i)) (Y (incPoint P i j)) (Z (incPoint P i j))=
   Packet.box (Packet.axis (P.special i))
      (fun k=>∑h:Fin (P.M i),Y (incPoint P i h) k*α h) (Z (incPoint P i j)) := by
   funext t
   rcases t with ⟨g,k,v⟩
   change (incPerturb P Y Z).mulVec ((incLocalC P Z i j).mulVec (incRelationCoeff P i j α γ)+
        (incLocalTailD P (c:=c) i j).mulVec (incRelationTail P i j α)) (g,k,v)+
     α j*((if P.special i=g then 1 else 0)*(Y (incPoint P i j) k*Z (incPoint P i j) v)) =
     (if P.special i=g then 1 else 0)*((∑h:Fin (P.M i),Y (incPoint P i h) k*α h)*Z (incPoint P i j) v)
   rw [incPerturbRelation_read]
   by_cases hg:g=P.special i
   · have hs:P.special i=g:=hg.symm
     have htag : 0 < P.d i ∧ g=P.special i := ⟨hd,hg⟩
     simp only [incSpecialPairs,if_pos htag,if_pos hs,one_mul,incL,incU]
     simp_rw [mul_right_comm _ (Z (incPoint P i j) v) _]
     rw [←Finset.sum_mul,←Finset.sum_mul]
     calc
       _=((∑h:Fin (P.f i),Y (incPoint P i ((P.split i j) (.inl h)).val) k*α ((P.split i j) (.inl h)).val)+
          (∑h:Fin (P.d i),Y (incPoint P i ((P.split i j) (.inr h)).val) k*α ((P.split i j) (.inr h)).val)+
          Y (incPoint P i j) k*α j)*Z (incPoint P i j) v := by ring
       _=_:=by rw [incSplit_sum P i j (fun h=>Y (incPoint P i h) k*α h)]
   · have hs:P.special i≠g:=Ne.symm hg
     have htag : ¬(0<P.d i ∧ g=P.special i) := fun h=>hg h.2
     simp [incSpecialPairs,htag,hs]
 rw [he] at ht
 exact ht

#print axioms incSpecialRelationBox
end
end RectangularH3.FA2039S
