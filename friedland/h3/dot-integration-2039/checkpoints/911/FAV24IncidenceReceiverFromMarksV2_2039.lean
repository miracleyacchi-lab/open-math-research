import FAV24IncidenceActualReceiverV3_2039
import FAV24IncidenceOrdinarySeats2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r k T e m d:Nat} (P:IncPlan a b r)

theorem incReceiver_from_marks
 (Y:Fin r→Fin b→ℂ) (g:Fin a) (eB:Fin k↪Fin b) (p0:Fin k) (hp0:p0.val=0)
 (ce:T+e=c) (me:m≤e)
 (fixed:Fin T↪Fin r) (sp:Fin m↪Fin r) (ord:IncOrdCell e k m d↪Fin r)
 (sf:∀j h,sp j≠fixed h) (of:∀x h,ord x≠fixed h) (os:∀x h,ord x≠sp h)
 (own:∀u:Fin b,u∉Set.range eB→∃h:Fin (P.M g),Y (incPoint P g h)=Packet.axis u)
 (fixOwner:∀j, (∃h:Fin (P.M g),fixed j=incPoint P g h) ∨
   (∃i:Fin a,∃h:Fin (P.M i),g∈P.full i ∧ fixed j=incPoint P i h))
 (ordRead:∀x j,Y (ord x) (eB j)=if x.val.2=j then 1 else 0)
 (spRead:∀h,Y (sp h) (eB p0)=1)
 (spBox:∀(Z:Fin r→Fin c→ℂ) (j:Fin m) (p:Fin k),0<p.val→p.val≤d→
   Packet.box (Packet.axis g) (Packet.axis (eB p)) (Z (sp j))∈
     (incIdeal P Y Z).mulVecLin.range) :
 ∃Z:Fin r→Fin c→ℂ,
   Function.Surjective (receiverBlock2039 (incIdeal P Y Z) (incIdealTag P) g).mulVec := by
 classical
 let eC:Fin e↪Fin c:=
   ⟨fun s=>⟨T+s.val,by have hs:=s.isLt;omega⟩,fun x y he=>Fin.ext (by
       have h:=congrArg Fin.val he;change T+x.val=T+y.val at h;omega)⟩
 let fx:Fin T→Fin c:=fun s=>⟨s.val,by have hs:=s.isLt;omega⟩
 let small:Fin m↪Fin e:=Fin.castLEEmb me
 let Z0:Fin r→Fin c→ℂ:=Function.extend fixed (fun j=>Packet.axis (fx j)) (fun _=>0)
 let Z1:Fin r→Fin c→ℂ:=Function.extend sp (fun j=>Packet.axis (eC (small j))) Z0
 let Z:Fin r→Fin c→ℂ:=Function.extend ord (fun x=>Packet.axis (eC x.val.1)) Z1
 have zf (j:Fin T):Z (fixed j)=Packet.axis (fx j):=by
   have ho:fixed j∉Set.range ord:=by rintro ⟨x,h⟩;exact of x j h
   have hs:fixed j∉Set.range sp:=by rintro ⟨x,h⟩;exact sf x j h
   change Function.extend ord (fun x=>Packet.axis (eC x.val.1)) Z1 (fixed j)=_
   rw [Function.extend_apply' _ _ _ ho]
   change Function.extend sp (fun x=>Packet.axis (eC (small x))) Z0 (fixed j)=_
   rw [Function.extend_apply' _ _ _ hs]
   exact fixed.injective.extend_apply _ _ _
 have zs (j:Fin m):Z (sp j)=Packet.axis (eC (small j)):=by
   have ho:sp j∉Set.range ord:=by rintro ⟨x,h⟩;exact os x j h
   change Function.extend ord (fun x=>Packet.axis (eC x.val.1)) Z1 (sp j)=_
   rw [Function.extend_apply' _ _ _ ho]
   exact sp.injective.extend_apply _ _ _
 have zo (x:IncOrdCell e k m d):Z (ord x)=Packet.axis (eC x.val.1):=
   ord.injective.extend_apply _ _ _
 have fixAll (u:Fin c)(hu:u∉Set.range eC):
    (∃h:Fin (P.M g),Z (incPoint P g h)=Packet.axis u) ∨
    (∃i:Fin a,∃h:Fin (P.M i),g∈P.full i ∧ Z (incPoint P i h)=Packet.axis u):=by
   have hlt:u.val<T:=by
     by_contra h
     have hu0:=u.isLt
     let j:Fin e:=⟨u.val-T,by omega⟩
     have he:eC j=u:=Fin.ext (by change T+(u.val-T)=u.val;omega)
     exact hu ⟨j,he⟩
   let j:Fin T:=⟨u.val,hlt⟩
   have hj:fx j=u:=Fin.ext rfl
   have zz:=zf j
   rw [hj] at zz
   rcases fixOwner j with h|h
   · obtain ⟨x,hx⟩:=h
     exact Or.inl ⟨x,by simpa only [hx] using zz⟩
   · obtain ⟨i,x,hg,hx⟩:=h
     exact Or.inr ⟨i,x,hg,by simpa only [hx] using zz⟩
 let isSp (s:Fin e)(p:Fin k):Prop:=s.val<m ∧ p.val<d+1
 let mark (s:Fin e)(p:Fin k):Fin r:=
   if h:isSp s p then sp ⟨s.val,h.1⟩ else ord ⟨(s,p),h⟩
 let V (s:Fin e):Matrix (Fin k) (Fin b) ℂ:=fun p=>
   if h:isSp s p then if p=p0 then Y (sp ⟨s.val,h.1⟩) else Packet.axis (eB p)
   else Y (ord ⟨(s,p),h⟩)
 have markZ (s:Fin e)(p:Fin k):Z (mark s p)=Packet.axis (eC s):=by
   by_cases h:isSp s p
   · change Z (if h:isSp s p then sp ⟨s.val,h.1⟩ else ord ⟨(s,p),h⟩)=_
     rw [dif_pos h,zs]
     have he:small ⟨s.val,h.1⟩=s:=Fin.ext rfl
     rw [he]
   · change Z (if h:isSp s p then sp ⟨s.val,h.1⟩ else ord ⟨(s,p),h⟩)=_
     rw [dif_neg h,zo]
 have diag (s:Fin e):V s p0 (eB p0)=1:=by
   by_cases h:isSp s p0
   · simp only [V,dif_pos h,if_pos rfl]
     exact spRead ⟨s.val,h.1⟩
   · simp only [V,dif_neg h]
     simpa using ordRead ⟨(s,p0),h⟩ p0
 have other (s:Fin e)(p:Fin k)(hp:p≠p0)(j:Fin k):
     V s p (eB j)=if j=p then 1 else 0:=by
   by_cases h:isSp s p
   · simp only [V,dif_pos h,if_neg hp]
     by_cases he:j=p
     · subst j; simp [Packet.axis]
     · have hn:eB p≠eB j:=fun h=>he ((eB.injective h).symm)
       simp [Packet.axis,hn,he]
   · simp only [V,dif_neg h]
     have hh:=ordRead ⟨(s,p),h⟩ j
     simpa [eq_comm] using hh
 have actual (s:Fin e)(p:Fin k):Packet.box (Packet.axis g) (V s p) (Z (mark s p))∈
     (incIdeal P Y Z).mulVecLin.range:=by
   by_cases h:isSp s p
   · simp only [V,mark,dif_pos h]
     by_cases hp:p=p0
     · simp only [if_pos hp]
       exact incOrdinary P Y Z (sp ⟨s.val,h.1⟩) g
     · simp only [if_neg hp]
       have hpv:0<p.val:=by
         by_contra hn
         apply hp
         apply Fin.ext
         omega
       exact spBox Z ⟨s.val,h.1⟩ p hpv (by have hh:=h.2;omega)
   · simp only [V,mark,dif_neg h]
     exact incOrdinary P Y Z (ord ⟨(s,p),h⟩) g
 exact ⟨Z,incCoordinateReceiver P Y Z g eB eC p0 own fixAll V mark markZ diag other actual⟩

#print axioms incReceiver_from_marks
end
end RectangularH3.FA2039S
