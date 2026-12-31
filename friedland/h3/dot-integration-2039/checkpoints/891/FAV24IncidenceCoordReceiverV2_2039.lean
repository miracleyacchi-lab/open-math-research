import FAV24IncidenceBaselineBoxesV2_2039
import FAV24BaselineKernel2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

variable {n k:Nat}

def incCoordinateQ (e:Fin k↪Fin n) : Matrix (Fin n) (Fin k) ℂ :=
 fun u j=>if u=e j then 1 else 0

theorem incCoordinate_read (e:Fin k↪Fin n) (v:Fin n→ℂ) (j:Fin k) :
 Matrix.vecMul v (incCoordinateQ e) j=v (e j) := by
 classical
 change (∑u:Fin n,v u*(if u=e j then 1 else 0))=_
 rw [Finset.sum_eq_single (e j)]
 · simp
 · intro u _ h; simp [h]
 · simp

theorem incCoordinate_axis (e:Fin k↪Fin n) (j:Fin k) :
 Matrix.vecMul (Packet.axis (e j)) (incCoordinateQ e)=(1:Matrix (Fin k) (Fin k) ℂ) j := by
 funext i
 rw [incCoordinate_read]
 have h:(e j=e i)↔j=i:=e.injective.eq_iff
 simp [Packet.axis,h,Matrix.one_apply]

theorem incCoordinate_split (e:Fin k↪Fin n) :
 ∃L:Matrix (Fin k) (Fin n) ℂ,L*incCoordinateQ e=1 := by
 refine ⟨fun j=>Packet.axis (e j),?_⟩
 ext j i
 exact congrFun (incCoordinate_axis e j) i

/-- Actual complement coordinates span exactly the kernel of coordinate projection. -/
theorem incCoordinate_expand (e:Fin k↪Fin n) (v:Fin n→ℂ)
 (h:Matrix.vecMul v (incCoordinateQ e)=0) :
 Matrix.vecMul (fun u:{u:Fin n//u∉Set.range e}=>v u.val)
   (fun u=>Packet.axis u.val : Matrix {u:Fin n//u∉Set.range e} (Fin n) ℂ)=v := by
 classical
 funext x
 change (∑u:{u:Fin n//u∉Set.range e},v u.val*(if u.val=x then 1 else 0))=v x
 by_cases hx:x∈Set.range e
 · obtain ⟨j,rfl⟩:=hx
   have h0:v (e j)=0:=by
     have he:=congrFun h j
     rwa [incCoordinate_read] at he
   rw [h0]
   apply Finset.sum_eq_zero
   intro u _
   have hu:u.val≠e j:=fun eq=>u.property ⟨j,eq.symm⟩
   simp [hu]
 · let u0:{u:Fin n//u∉Set.range e}:=⟨x,hx⟩
   rw [Finset.sum_eq_single u0]
   · simp [u0]
   · intro u _ hu
     have hn:u.val≠x:=fun eq=>hu (Subtype.ext eq)
     simp [hn]
   · simp

theorem incCoordinate_arrow_onto (A:Matrix (Fin k) (Fin k) ℂ) (p:Fin k)
 (diag:A p p=1) (other:∀i:Fin k,i≠p→∀j:Fin k,A i j=if j=i then 1 else 0) :
 Function.Surjective A.mulVec := by
 classical
 intro y
 let v:Fin k→ℂ:=fun j=>if j=p then y p-∑l∈Finset.univ.erase p,A p l*y l else y j
 refine ⟨v,?_⟩
 funext i
 by_cases hi:i=p
 · subst i
   change (∑j:Fin k,A p j*v j)=y p
   rw [←Finset.sum_erase_add _ _ (Finset.mem_univ p)]
   have hs:(∑j∈Finset.univ.erase p,A p j*v j)=
      ∑j∈Finset.univ.erase p,A p j*y j := by
     apply Finset.sum_congr rfl
     intro j hj
     have hn:j≠p:=(Finset.mem_erase.mp hj).1
     simp [v,hn]
   rw [hs,diag]
   simp [v]
 · change (∑j:Fin k,A i j*v j)=y i
   simp only [other i hi]
   rw [Finset.sum_eq_single i]
   · simp [v,hi]
   · intro j _ hj; simp [hj]
   · simp

#print axioms incCoordinate_read
#print axioms incCoordinate_axis
#print axioms incCoordinate_split
#print axioms incCoordinate_expand
#print axioms incCoordinate_arrow_onto
end
end RectangularH3.FA2039S
