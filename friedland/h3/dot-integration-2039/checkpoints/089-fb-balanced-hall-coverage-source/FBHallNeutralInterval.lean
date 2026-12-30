import FBBalancedRowCounts
import FBHallRows
import Mathlib.Logic.Equiv.Fin.Basic

/- Source-only exact interval extension of a numeric HallRows certificate.
Real row equivalence, not replacement of original physical row count. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

variable {I J:Type*} [Fintype I] [Fintype J]

theorem balancedHallTest_reindex (e:I≃J) {m d j:ℕ} {u v:I→ℕ}
    (hit:balancedHallTest m d j u v) :
    balancedHallTest m d j (u ∘ e.symm) (v ∘ e.symm) := by
  intro s hs
  have ev:(∑t:J,v (e.symm t))=∑i:I,v i:=Equiv.sum_comp e.symm v
  have ea:(∑t:J,min (u (e.symm t)) (s-v (e.symm t)))=∑i:I,min (u i) (s-v i):=
    Equiv.sum_comp e.symm (fun i=>min (u i) (s-v i))
  have eb:(∑t:J,min (u (e.symm t)) s)=∑i:I,min (u i) s:=
    Equiv.sum_comp e.symm (fun i=>min (u i) s)
  dsimp only [Function.comp_apply]
  rw [ev,ea,eb]
  exact hit s hs

/-- Row bijections preserve the exact q/p mass, caps, and cardinality Hall gate. -/
theorem hallRows_reindex (e:I≃J) {a j E:ℕ} {o:I} {q p u v:I→ℕ}
    (hit:HallRows a j E o q p u v) :
    HallRows a j E (e o) (q ∘ e.symm) (p ∘ e.symm) (u ∘ e.symm) (v ∘ e.symm) := by
  obtain ⟨hm,hd,pos,top,po,uo,vo,total,count,fits,rows,gate⟩:=hit
  unfold HallRows
  dsimp only [Function.comp_apply]
  rw [e.symm_apply_apply]
  refine ⟨hm,hd,fun i=>pos _,fun i=>top _,po,uo,vo,?_,?_,fun i=>fits _,?_,balancedHallTest_reindex e gate⟩
  · rw [Equiv.sum_comp e.symm q];exact total
  · rw [Equiv.sum_comp e.symm p];exact count
  · intro i hi
    have ne:e.symm i≠o:=by
      intro h
      apply hi
      rw [←e.apply_symm_apply i,h]
    exact rows _ ne

/-- Exact smallest positive height satisfying the literal neutral-row rank
cap when d≥2 (not an asymptotic approximation). -/
def neutralLo (a d j:ℕ):ℕ := max 1 (j+1-(a-1)/(d-1))

theorem neutralLo_iff (a d j x:ℕ) (ha:1≤a) (hd:2≤d) :
    neutralLo a d j≤x ↔ 1≤x ∧ 1+(j+1-x)*(d-1)≤a := by
  have hp:0<d-1:=by omega
  constructor
  · intro h
    have h1:1≤x:=(le_max_left _ _).trans h
    have hlo:j+1-(a-1)/(d-1)≤x:=(le_max_right _ _).trans h
    have le:j+1-x≤(a-1)/(d-1):=by omega
    have mul: (j+1-x)*(d-1)≤a-1:=(Nat.le_div_iff_mul_le hp).mp le
    exact ⟨h1,by omega⟩
  · intro h
    have mul:(j+1-x)*(d-1)≤a-1:=by omega
    have le:j+1-x≤(a-1)/(d-1):=(Nat.le_div_iff_mul_le hp).mpr mul
    unfold neutralLo
    exact max_le h.1 (by omega)

/-- Append k genuine neutral rows, with all exact total height increments Δ
in the interval k*lo≤Δ≤k*q_o. The new distinguished row stays literally zero,
not an arbitrary relabeling ignored by the original byte/flag verifier. -/
theorem hallRows_neutral_interval {a b j E k Δ lo:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:HallRows a j E o q p u v) (o0:o.val=0)
    (hk:0<k) (hlo:1≤lo) (ha:q o≤a)
    (base:1+(j+1-lo)*(q o-1)≤a)
    (paylo:k*lo≤Δ) (payhi:Δ≤k*q o) :
    ∃ (o':Fin (b+k)) (Q P U V:Fin (b+k)→ℕ), o'.val=0 ∧ HallRows a j (E+Δ) o' Q P U V := by
  let qnew:=balancedSpread k Δ
  have ge (i:Fin k):lo≤qnew i:=balancedSpread_ge k Δ lo hk paylo i
  have le (i:Fin k):qnew i≤q o:=balancedSpread_le k Δ (q o) hk payhi i
  have pos (i:Fin k):0<qnew i:=lt_of_lt_of_le (by omega:0<lo) (ge i)
  have row (i:Fin k):1+(j+1-qnew i)*(q o-1)≤a:=by
    have h:=Nat.mul_le_mul_right (q o-1) (Nat.sub_le_sub_left (ge i) (j+1))
    omega
  have h:=hallRows_neutral hit qnew ha pos le row
  have mass:(∑i,qnew i)=Δ:=balancedSpread_sum k Δ hk
  rw [mass] at h
  let e:Fin b⊕Fin k≃Fin (b+k):=finSumFinEquiv
  have trans:=hallRows_reindex e h
  refine ⟨e (Sum.inl o),_,_,_,_,?_,trans⟩
  simpa [e] using o0
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.balancedHallTest_reindex
#print axioms RectangularH3.DotFBWeighted.hallRows_reindex
#print axioms RectangularH3.DotFBWeighted.neutralLo_iff
#print axioms RectangularH3.DotFBWeighted.hallRows_neutral_interval
