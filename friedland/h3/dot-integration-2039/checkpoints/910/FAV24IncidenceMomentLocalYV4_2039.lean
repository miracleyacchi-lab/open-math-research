import FAV24IncidenceMomentReadersV7_2039
import FAV24IncidenceMomentDetV3_2039
import FAV24IncidenceSpecialMomentAxisV2_2039
import FAV24IncidenceFullMomentSelectorsV2_2039
import FAV24IncidenceGraphColorRowsV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

theorem incOwnCoordinateRows {b k M:Nat} (eB:Fin k↪Fin b) (mass:M+k=b) :
 ∃U:Fin M→Fin b→ℂ,∀u:Fin b,u∉Set.range eB→∃h,U h=Packet.axis u := by
 classical
 let W:={u:Fin b//u∉Set.range eB}
 have hW:Fintype.card W=M:=by
   dsimp [W]
   rw [Fintype.card_subtype_compl (fun u:Fin b=>u∈Set.range eB),Fintype.card_range]
   simp only [Fintype.card_fin]
   omega
 let E:Fin M≃W:=(Fintype.equivFinOfCardEq hW).symm
 refine ⟨fun h=>Packet.axis (E h).val,?_⟩
 intro u hu
 refine ⟨E.symm ⟨u,hu⟩,?_⟩
 change Packet.axis (E (E.symm ⟨u,hu⟩)).val=Packet.axis u
 rw [Equiv.apply_symm_apply]

variable {a b c r k:Nat} (P:IncPlan a b r)

theorem incMomentLocalY
 (i g:Fin a) (hg:P.special i=g) (hd:0<P.d i)
 (p0:Fin k) (hp0:p0.val=0)
 (hm:P.M i≤b) (hgMass:P.M g+k=b)
 (mass:P.f i+P.d i+1=P.M i)
 (dk:P.d i+1≤k) (fk:k-P.d i-1≤P.f i) (low:k-P.d i≤b-P.M i)
 (hM:∀h:IncDFull P i,P.M h.val<b)
 (fit:∀h:IncDFull P i,k≤P.M h.val)
 (hpart:Fintype.card (Σh:IncDFull P i,Fin (b-P.M h.val-1))=P.f i)
 (O:Finset (Fin a)) (away:∀h∈O,h≠g ∧ h≠i)
 (color:(Σh:{h:Fin a//h∈O},Fin (P.M h.val))→Fin k)
 (pins:∀h:IncDFull P i,∀ho:h.val∈O,∀p:Fin k,
   color ⟨⟨h.val,ho⟩,Fin.castLEEmb (fit h) p⟩=p) :
 ∃Y:Fin r→Fin b→ℂ,∃eB:Fin k↪Fin b,
    (∀u:Fin b,u∉Set.range eB→∃h:Fin (P.M g),Y (incPoint P g h)=Packet.axis u) ∧
    (∀x:(Σh:{h:Fin a//h∈O},Fin (P.M h.val)),∀j:Fin k,
       Y (incPoint P x.1.val x.2) (eB j)=if color x=j then 1 else 0) ∧
    (∀j:Fin (P.M i),Y (incPoint P i j) (eB p0)=1) ∧
    (∀(Z:Fin r→Fin c→ℂ) (j:Fin (P.M i)) (p:Fin k),0<p.val→p.val≤P.d i→
       Packet.box (Packet.axis g) (Packet.axis (eB p)) (Z (incPoint P i j))∈
       (incIdeal P Y Z).mulVecLin.range) := by
 classical
 have gi:g≠i:=by rw [←hg];exact (P.spAway i hd).1
 have gn:g∉P.full i:=by rw [←hg];exact (P.spAway i hd).2
 have fbound:P.f i<b:=by omega
 let eB:=incMomentTarget hm mass dk fk
 obtain ⟨U,hU⟩:=incOwnCoordinateRows eB hgMass
 obtain ⟨sel,selEarly,selZero,selPow⟩:=incFullMomentSelectors P i fbound hM hpart
 let G (h:IncDFull P i):IncGraph b (b-P.M h.val):=
    incMomentGraph hm mass low (sel h) (selEarly h)
 let fc (h:IncDFull P i)(u:Fin (P.M h.val)):Fin k:=
   if ho:h.val∈O then color ⟨⟨h.val,ho⟩,u⟩
   else if hu:u.val<k then ⟨u.val,hu⟩ else p0
 have fpin (h:IncDFull P i)(p:Fin k):fc h (Fin.castLEEmb (fit h) p)=p:=by
   by_cases ho:h.val∈O
   · change (if ho:h.val∈O then color ⟨⟨h.val,ho⟩,Fin.castLEEmb (fit h) p⟩
       else if hu:(Fin.castLEEmb (fit h) p).val<k then ⟨(Fin.castLEEmb (fit h) p).val,hu⟩ else p0)=p
     rw [dif_pos ho]
     exact pins h ho p
   · have hp:(Fin.castLEEmb (fit h) p).val<k:=p.isLt
     dsimp only [fc]
     rw [dif_neg ho,dif_pos hp]
     rfl
 have rows (h:IncDFull P i):
   ∃V:Fin (P.M h.val)→Fin b→ℂ,
    (∀u,Matrix.vecMul (V u) (incGraphQ (G h))=0) ∧
    (∀v,Matrix.vecMul v (incGraphQ (G h))=0→∃α:Fin (P.M h.val)→ℂ,(∑u,α u•V u)=v) ∧
    (∀α:Fin (P.M h.val)→ℂ,(∑u,α u•V u)=0→α=0) ∧
    (∀u j,V u (eB j)=if fc h u=j then 1 else 0):=by
   have hrow:=incGraphColorRows (G h) eB
       (incMomentGraphPivot hm mass dk fk low (sel h) (selEarly h))
       (incMomentGraphPivot_read hm mass dk fk low (sel h) (selEarly h))
       (show P.M h.val+(b-P.M h.val)=b by have hh:=hM h;omega)
       (fit h) (fc h) (fpin h)
   exact hrow
 choose V hV using rows
 have hkill (h:IncDFull P i):=(hV h).1
 have hspan (h:IncDFull P i):=(hV h).2.1
 have hind (h:IncDFull P i):=(hV h).2.2.1
 have hread (h:IncDFull P i):=(hV h).2.2.2
 let s:Fin (P.M i)→ℂ:=fun h=>((h.val+1:Nat):ℂ)
 have hs:Function.Injective s:=by
   intro x y he
   apply Fin.ext
   change ((x.val+1:Nat):ℂ)=((y.val+1:Nat):ℂ) at he
   have h:x.val+1=y.val+1:=by exact_mod_cast he
   omega
 let YA (p:Σh:Fin a,Fin (P.M h)):Fin b→ℂ:=
   if he:p.1=g then U (Fin.cast (congrArg P.M he) p.2)
   else if he:p.1=i then incMomentY s (Fin.cast (congrArg P.M he) p.2)
   else if hf:p.1∈P.full i then V ⟨p.1,hf⟩ p.2
   else if ho:p.1∈O then Packet.axis (eB (color ⟨⟨p.1,ho⟩,p.2⟩))
   else 0
 let Y:Fin r→Fin b→ℂ:=fun t=>YA (P.labels.symm t)
 have Ysource (h:Fin (P.M i)):Y (incPoint P i h)=incMomentY s h:=by
   change YA (P.labels.symm (P.labels ⟨i,h⟩))=_
   rw [P.labels.symm_apply_apply]
   simp [YA,Ne.symm gi]
 have Yown (h:Fin (P.M g)):Y (incPoint P g h)=U h:=by
   change YA (P.labels.symm (P.labels ⟨g,h⟩))=_
   rw [P.labels.symm_apply_apply]
   simp [YA]
 have Yfull (h:IncDFull P i)(u:Fin (P.M h.val)):Y (incPoint P h.val u)=V h u:=by
   have h1:h.val≠g:=by intro he;exact gn (by simpa [he] using h.property)
   have h2:h.val≠i:=by intro he;exact P.noSelf i (by simpa [he] using h.property)
   change YA (P.labels.symm (P.labels ⟨h.val,u⟩))=_
   rw [P.labels.symm_apply_apply]
   simp [YA,h1,h2,h.property]
 have Yord (x:(Σh:{h:Fin a//h∈O},Fin (P.M h.val)))(j:Fin k):
     Y (incPoint P x.1.val x.2) (eB j)=if color x=j then 1 else 0:=by
   rcases x with ⟨h,u⟩
   by_cases hf:h.val∈P.full i
   · rw [Yfull ⟨h.val,hf⟩ u,hread]
     simp [fc,h.property]
   · have h1: h.val≠g:=(away h.val h.property).1
     have h2: h.val≠i:=(away h.val h.property).2
     change YA (P.labels.symm (P.labels ⟨h.val,u⟩)) (eB j)=_
     rw [P.labels.symm_apply_apply]
     simp only [YA,dif_neg h1,dif_neg h2,dif_neg hf,dif_pos h.property]
     by_cases he:color ⟨h,u⟩=j
     · simp [Packet.axis,he]
     · have hn:eB (color ⟨h,u⟩)≠eB j:=fun h=>he (eB.injective h)
       simp [Packet.axis,he,hn]
 choose z0 hz0 using selZero
 choose H z1 hz1 using selPow
 let L0 (h:IncDFull P i): (Fin b→ℂ)→ₗ[ℂ]ℂ:=incGraphReader (G h) (z0 h)
 let L1 (t:Fin (P.f i)): (Fin b→ℂ)→ₗ[ℂ]ℂ:=incGraphReader (G (H t)) (z1 t)
 have Aunit (j:Fin (P.M i)):(incLocalA P Y i j).det≠0:=by
   apply incMomentA_nonzero P Y i j s hs H L0 L1
   · intro h u
     rw [Ysource]
     change incGraphReader (G h) (z0 h) (incMomentY s u)=1
     rw [incMomentGraphReader_source hm mass low (sel h) (selEarly h),hz0 h,pow_zero]
   · intro t u
     rw [Ysource]
     change incGraphReader (G (H t)) (z1 t) (incMomentY s u)=_
     rw [incMomentGraphReader_source hm mass low (sel (H t)) (selEarly (H t)),hz1 t]
   · intro h u
     rw [Yfull]
     change incGraphReader (G h) (z0 h) (V h u)=0
     rw [incGraphReader_eq,hkill h u]
     rfl
   · intro t u
     rw [Yfull]
     change incGraphReader (G (H t)) (z1 t) (V (H t) u)=0
     rw [incGraphReader_eq,hkill (H t) u]
     rfl
   · intro h α hα
     apply hind h α
     simpa only [Yfull] using hα
 refine ⟨Y,eB,?_,Yord,?_,?_⟩
 · intro u hu
   obtain ⟨h,hh⟩:=hU u hu
   exact ⟨h,(Yown h).trans hh⟩
 · intro j
   rw [Ysource]
   have he: (eB p0).val=0:=incMomentTarget_zero hm mass dk fk p0 hp0
   have hlt:(eB p0).val<P.M i:=incMomentTarget_lt hm mass dk fk p0
   rw [he] at hlt
   have hn:P.M i≠0:=by omega
   simp [incMomentY,he,hn]
 · intro Z j p hp hd'
   have hlt:(eB p).val<P.M i:=incMomentTarget_lt hm mass dk fk p
   have hh:P.f i<(eB p).val:=incMomentTarget_high hm mass dk fk p hp hd'
   have hspan' (h:IncDFull P i):∃γ:Fin (P.M h.val)→ℂ,
       (∑u,γ u • Y (incPoint P h.val u))= -(Packet.axis (eB p)):=by
     have hk:Matrix.vecMul (-(Packet.axis (eB p))) (incGraphQ (G h))=0:=
       incMomentGraphHigh_axis hm mass low (sel h) (selEarly h) (eB p) hh hlt
     obtain ⟨γ,hγ⟩:=hspan h _ hk
     refine ⟨γ,?_⟩
     simpa only [Yfull] using hγ
   have hbox:=incSpecialMomentAxis P Y i s hs Ysource (eB p) hlt hd hspan' Aunit Z j
   simpa only [hg] using hbox

#print axioms incOwnCoordinateRows
#print axioms incMomentLocalY
end
end RectangularH3.FA2039S
