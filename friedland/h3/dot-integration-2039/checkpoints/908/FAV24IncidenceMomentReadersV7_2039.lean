import FAV24IncidenceGraphColorRowsV2_2039
import FAV24IncidenceSpecialRelationBoxV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {b M f d k q:Nat}

def incGraphReader (G:IncGraph b q) (j:Fin q) : (Fin b→ℂ)→ₗ[ℂ]ℂ where
 toFun v:=v (G.sel j)-(match G.extra j with | none=>0 | some u=>v u)
 map_add' v w:=by
   cases he:G.extra j with
   | none => simp
   | some u => simp only [Pi.add_apply]; ring
 map_smul' s v:=by
   cases he:G.extra j with
   | none => simp
   | some u => simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem incGraphReader_eq (G:IncGraph b q) (v:Fin b→ℂ) (j:Fin q) :
 incGraphReader G j v=Matrix.vecMul v (incGraphQ G) j :=
 (incGraphQ_read G v j).symm

theorem incMomentGraphReader_source (hm:M≤b) (mass:f+d+1=M)
 (low:k-d≤b-M) (sel:Fin q↪Fin b) (hsel:∀u,(sel u).val≤f)
 (s:Fin M→ℂ) (h:Fin M) (j:Fin q) :
 incGraphReader (incMomentGraph hm mass low sel hsel) j (incMomentY (b:=b) s h)=
   (s h)^(sel j).val := by
 classical
 have hj:=hsel j
 have hs:(sel j).val<M:=by omega
 change incMomentY s h (sel j)-
   (match (incMomentGraph hm mass low sel hsel).extra j with
   | none=>0 | some u=>incMomentY s h u) = _
 by_cases he:(sel j).val<k-d
 · rw [incMomentGraphExtra_read hm mass low sel hsel j he]
   have hn:¬(incMomentGraphExtra hm low (sel j) he).val<M:=by
     change ¬M+(sel j).val<M
     omega
   simp [incMomentY,hs,hn]
 · have hh:(incMomentGraph hm mass low sel hsel).extra j=none:=by
     simp [incMomentGraph,he]
   rw [hh]
   simp [incMomentY,hs]

theorem incMomentGraphHigh_axis (hm:M≤b) (mass:f+d+1=M)
 (low:k-d≤b-M) (sel:Fin q↪Fin b) (hsel:∀u,(sel u).val≤f)
 (u:Fin b) (hlo:f<u.val) (hhi:u.val<M) :
 Matrix.vecMul (-(Packet.axis u)) (incGraphQ (incMomentGraph hm mass low sel hsel))=0 := by
 classical
 funext j
 rw [←incGraphReader_eq]
 have hs:u≠sel j:=by intro h;have he:=congrArg Fin.val h;have hj:=hsel j;omega
 change -(Packet.axis u (sel j))-
    (match (incMomentGraph hm mass low sel hsel).extra j with
    | none=>0 | some v=> -(Packet.axis u v))=0
 by_cases he:(sel j).val<k-d
 · rw [incMomentGraphExtra_read hm mass low sel hsel j he]
   have hn:u≠incMomentGraphExtra hm low (sel j) he:=by
     intro h
     have hh:=congrArg Fin.val h
     change u.val=M+(sel j).val at hh
     omega
   simp [Packet.axis,hs,hn]
 · have hh:(incMomentGraph hm mass low sel hsel).extra j=none:=by simp [incMomentGraph,he]
   rw [hh]
   simp [Packet.axis,hs]

#print axioms incGraphReader_eq
#print axioms incMomentGraphReader_source
#print axioms incMomentGraphHigh_axis
end
end RectangularH3.FA2039S
