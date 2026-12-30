import FAV24IncidenceRingMaps1_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

theorem incMatrixMulMap {I J K:Type*} [Fintype J] (f:R→+*S)
 (A:Matrix I J R) (B:Matrix J K R) : (A*B).map f=A.map f*B.map f := by
 ext i k
 change f (∑j:J,A i j*B j k)=∑j:J,f (A i j)*f (B j k)
 simp only [map_sum,map_mul]

theorem incFromColsMap {I J K:Type*} (f:R→+*S)
 (A:Matrix I J R) (B:Matrix I K R) :
 (A.fromCols B).map f=(A.map f).fromCols (B.map f) := by
 ext i col
 rcases col with j|k <;> rfl

theorem incMulVecMap {I J:Type*} [Fintype J] (f:R→+*S)
 (A:Matrix I J R) (v:J→R) :
 (fun i=>f (A.mulVec v i))=(A.map f).mulVec (fun j=>f (v j)) := by
 funext i
 change f (∑j:J,A i j*v j)=∑j:J,f (A i j)*f (v j)
 simp only [map_sum,map_mul]

theorem incKernelMap {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J]
 (f:R→+*S) (A:Matrix I I R) (C:Matrix J I R) (d:J→R) (v:I→R) :
 (fun j=>f (incKernel A C d v j))=
   incKernel (A.map f) (C.map f) (fun j=>f (d j)) (fun i=>f (v i)) := by
 funext j
 change f (A.det*d j-C.mulVec (A.adjugate.mulVec v) j)=
   (A.map f).det*f (d j)-(C.map f).mulVec ((A.map f).adjugate.mulVec (fun i=>f (v i))) j
 have hd : f A.det = (A.map f).det := f.map_det A
 have ha : A.adjugate.map f = (A.map f).adjugate := f.map_adjugate A
 rw [map_sub,map_mul,hd]
 have e:=congrFun (incMulVecMap f C (A.adjugate.mulVec v)) j
 rw [e,incMulVecMap f A.adjugate v,ha]

variable {a b c r:Nat} (P:IncPlan a b r)

theorem incTailKR_map (f:R→+*S) (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R)
 (i:Fin a) (j:Fin (P.M i)) (h:Fin (P.d i)) :
 (fun col=>f (incTailKR P Y Z i j h col)) =
 incTailKR P (fun t k=>f (Y t k)) (fun t k=>f (Z t k)) i j h := by
 unfold incTailKR
 rw [incKernelMap,incLocalAR_map,incLocalCR_map,incTailVectorR_map,incTailLocalR_map]

theorem incKernelMatrixR_map (f:R→+*S) (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R) :
 (incKernelMatrixR P Y Z).map f =
    incKernelMatrixR P (fun t k=>f (Y t k)) (fun t k=>f (Z t k)) := by
 ext col p
 exact congrFun (incTailKR_map P f Y Z p.1 p.2.1 p.2.2) col

theorem incPerturbR_map (f:R→+*S) (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R) :
 (incPerturbR P Y Z).map f=
    incPerturbR P (fun t k=>f (Y t k)) (fun t k=>f (Z t k)) := by
 unfold incPerturbR
 rw [incFromColsMap,incSpecialPairsR_map]
 have hz : (0:Matrix (TensorIndex a b c) (ArmIndex a b c r) R).map f=0 := by
   ext t ar
   exact map_zero f
 rw [hz]

theorem incSpecialColsR_map (f:R→+*S) (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R) :
 (incSpecialColsR P Y Z).map f=
    incSpecialColsR P (fun t k=>f (Y t k)) (fun t k=>f (Z t k)) := by
 unfold incSpecialColsR
 rw [incMatrixMulMap,incPerturbR_map,incKernelMatrixR_map]

theorem incIdealR_map (f:R→+*S) (Y:Fin r→Fin b→R) (Z:Fin r→Fin c→R) :
 (incIdealR P Y Z).map f=incIdealR P (fun t k=>f (Y t k)) (fun t k=>f (Z t k)) := by
 unfold incIdealR
 rw [incFromColsMap,incFromColsMap,incSpecialColsR_map,incFullColsR_map,tangentMatrix_map,incBaseXR_map]

#print axioms incKernelMap
#print axioms incIdealR_map
end
end RectangularH3.FA2039S
