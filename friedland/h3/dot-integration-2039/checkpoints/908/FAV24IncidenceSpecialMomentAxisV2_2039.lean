import FAV24IncidenceMomentCoordinatesV3_2039
import FAV24IncidenceSpecialRelationBoxV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r:Nat} (P:IncPlan a b r)

theorem incSpecialMomentAxis (Y:Fin r→Fin b→ℂ) (i:Fin a)
 (s:Fin (P.M i)→ℂ) (hs:Function.Injective s)
 (source:∀h,Y (incPoint P i h)=incMomentY (b:=b) s h)
 (u:Fin b) (hu:u.val<P.M i) (hd:0<P.d i)
 (span:∀g:{g:Fin a//g∈P.full i},∃γ:Fin (P.M g.val)→ℂ,
   (∑v:Fin (P.M g.val),γ v • Y (incPoint P g.val v))= -(Packet.axis u))
 (det:∀j:Fin (P.M i),(incLocalA P Y i j).det≠0)
 (Z:Fin r→Fin c→ℂ) (j:Fin (P.M i)) :
 Packet.box (Packet.axis (P.special i)) (Packet.axis u) (Z (incPoint P i j))∈
   (incIdeal P Y Z).mulVecLin.range := by
 classical
 obtain ⟨α,hα⟩:=incMomentY_axis s hs u hu
 have ha:(fun k:Fin b=>∑h:Fin (P.M i),Y (incPoint P i h) k*α h)=Packet.axis u:=by
   funext k
   simpa only [source] using congrFun hα k
 choose γ hγ using span
 have hRel(g:{g:Fin a//g∈P.full i})(k:Fin b):
   (∑h:Fin (P.M i),Y (incPoint P i h) k*α h)+
     (∑v:Fin (P.M g.val),Y (incPoint P g.val v) k*γ g v)=0:=by
   have hb:=congrFun (hγ g) k
   simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply] at hb
   rw [congrFun ha k]
   rw [show (∑v:Fin (P.M g.val),Y (incPoint P g.val v) k*γ g v)=
       -(Packet.axis u k) by
     simpa only [mul_comm] using hb]
   exact add_neg_cancel _
 have hbox:=incSpecialRelationBox P Y Z i j α γ hd (det j) hRel
 rwa [ha] at hbox

#print axioms incSpecialMomentAxis
end
end RectangularH3.FA2039S
