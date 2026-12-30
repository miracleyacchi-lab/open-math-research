import FBNatDigitEncode
import FBHallFirstPlanWitness
import SelectedActualFiniteCore2039

/- SOURCE candidate for exact symbolic inversion of the existing arithmetic
verifier. This consumes the actual accepted original F predicate declarations,
not a redefinition of verifies/works/checkPlan. No allPlanV geometry is needed. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators
local notation "sumV" => RectangularH3.Upper.Move.V24Integer.sum
local notation "countV" => RectangularH3.Upper.Move.V24Integer.count
local notation "worksV" => RectangularH3.Upper.Move.V24Integer.works
local notation "verifiesV" => RectangularH3.Upper.Move.V24Integer.verifies
local notation "firstV" => RectangularH3.Upper.Move.V24Integer.firstPlan
local notation "byteV" => RectangularH3.AppendixV.Table.byte
local notation "flagV" => RectangularH3.AppendixV.Table.flag

/-- Same exact original sum/count identities as Tables1154; only their actual
raw definitions are imported here, so reproduce the elementary proof. -/
theorem original_sum (n:ℕ) (f:ℕ→ℕ) : sumV f n=∑ i:Fin n,f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero=>rfl
  | succ n ih=>
    change sumV f n+f n=∑ x∈range (n+1),f x
    rw [ih,sum_range_succ]

theorem original_count (n:ℕ) (f:ℕ→Bool) :
    (univ.filter fun i:Fin n=>f i.val=true).card=countV n f := by
  unfold RectangularH3.Upper.Move.V24Integer.count
  rw [original_sum]
  simp only [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

/-- Exact reverse arithmetic implication: a real original firstPlan, with
positive heights and exact mass, is recognized by original verifies whenever
its finite q,p and physical U,V membership data are decoded correctly. -/
theorem verifies_of_decoded_firstPlan {a b E j:ℕ} {o:Fin b} {q p:Fin b→ℕ}
    {U V:Fin b→Finset (Fin (a-(j+1)))} {Q P:ℕ→ℕ} {C D:ℕ→ℕ→Bool}
    (o0:o.val=0) (first:firstV a b j o q p U V)
    (positive:∀i,0<q i) (total:(∑i,q i)=E+j+1)
    (qread:∀i:Fin b,Q i.val=q i) (pread:∀i:Fin b,P i.val=p i)
    (Uread:∀(i:Fin b)(t:Fin (a-(j+1))),C i.val t.val=true↔t∈U i)
    (Vread:∀(i:Fin b)(t:Fin (a-(j+1))),D i.val t.val=true↔t∈V i) :
    verifiesV a b E j Q P C D=true := by
  let m:=a-(j+1)
  unfold RectangularH3.Upper.Move.V24Integer.firstPlan at first
  obtain ⟨top,po,uo,vo,count,cols,ordinary⟩:=first
  have hb:0<b:=lt_of_le_of_lt (Nat.zero_le o.val) o.isLt
  have Q0:Q 0=q o:=by simpa [o0] using qread o
  have Qt:sumV Q b=E+j+1:=by rw [original_sum];simpa only [qread] using total
  have Pt:j*j≤sumV P b:=by rw [original_sum];simpa only [pread] using count
  have urow (i:Fin b):countV m (C i.val)=(U i).card:=by
    rw [←original_count]
    have eq:(univ.filter fun t:Fin m=>C i.val t.val=true)=U i:=by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact Uread i t
    rw [eq]
  have vrow (i:Fin b):countV m (D i.val)=(V i).card:=by
    rw [←original_count]
    have eq:(univ.filter fun t:Fin m=>D i.val t.val=true)=V i:=by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact Vread i t
    rw [eq]
  have ucol (t:Fin m):countV b (fun i=>C i t.val)=(univ.filter fun i:Fin b=>t∈U i).card:=by
    rw [←original_count]
    have eq:(univ.filter fun i:Fin b=>C i.val t.val=true)=univ.filter fun i:Fin b=>t∈U i:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact Uread i t
    rw [eq]
  have vcol (t:Fin m):countV b (fun i=>D i t.val)=(univ.filter fun i:Fin b=>t∈V i).card:=by
    rw [←original_count]
    have eq:(univ.filter fun i:Fin b=>D i.val t.val=true)=univ.filter fun i:Fin b=>t∈V i:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact Vread i t
    rw [eq]
  have hdis (i:Fin b):Disjoint (U i) (V i):=by
    by_cases h:i=o
    · rw [h,uo,vo];simp
    · exact (ordinary i h).1
  have hworks (i:Fin b):worksV a b j (Q 0) Q P C D i.val=true:=by
    unfold RectangularH3.Upper.Move.V24Integer.works
    dsimp only
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      rw [Q0,qread i,pread i,urow i,vrow i]
      refine ⟨positive i,top i,?_⟩
      by_cases hz:i.val=0
      · have e:i=o:=Fin.ext (hz.trans o0.symm)
        simp [hz,e,o0,po,uo,vo]
      · have ne:i≠o:=by intro e;exact hz (by rw [e,o0])
        simp only [if_neg hz]
        exact (ordinary i ne).2
    · apply List.all_eq_true.mpr
      intro t ht
      let T:Fin m:=⟨t,List.mem_range.mp ht⟩
      change !(C i.val T.val && D i.val T.val)=true
      by_cases hC:C i.val T.val=true
      · have hD:D i.val T.val=false:=by
          cases hd:D i.val T.val with
          | false=>rfl
          | true=>exact False.elim (Finset.disjoint_left.mp (hdis i) ((Uread i T).mp hC) ((Vread i T).mp hd))
        simp [hC,hD]
      · cases h:C i.val T.val with
        | false=>simp [h]
        | true=>exact False.elim (hC h)
  unfold RectangularH3.Upper.Move.V24Integer.verifies
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · exact decide_eq_true ⟨hb,Qt,Pt⟩
    · apply List.all_eq_true.mpr
      intro i hi
      exact hworks ⟨i,List.mem_range.mp hi⟩
  · apply List.all_eq_true.mpr
    intro t ht
    let T:Fin m:=⟨t,List.mem_range.mp ht⟩
    apply decide_eq_true
    change Q 0*(j-countV b (fun i=>D i T.val))≤countV b (fun i=>C i T.val)
    rw [Q0,vcol T,ucol T]
    exact cols T

/-- Original byte/flag encoders really witness the existing verifier, using
bound 256 exactly for bytes and row-major actual physical cells for bits. -/
theorem codes_of_firstPlan {a b E j:ℕ} {o:Fin b} {q p:Fin b→ℕ}
    {U V:Fin b→Finset (Fin (a-(j+1)))}
    (hm:0<a-(j+1)) (o0:o.val=0) (first:firstV a b j o q p U V)
    (positive:∀i,0<q i) (total:(∑i,q i)=E+j+1)
    (qbyte:∀i,q i<256) (pbyte:∀i,p i<256) :
    ∃ Q P C D:ℕ, verifiesV a b E j (byteV Q) (byteV P) (flagV (a-(j+1)) C) (flagV (a-(j+1)) D)=true := by
  let m:=a-(j+1)
  refine ⟨encodeBytes b q,encodeBytes b p,encodeBits b m U,encodeBits b m V,?_⟩
  apply verifies_of_decoded_firstPlan o0 first positive total
  · intro i
    unfold RectangularH3.AppendixV.Table.byte
    exact decode_bytes b q qbyte i
  · intro i
    unfold RectangularH3.AppendixV.Table.byte
    exact decode_bytes b p pbyte i
  · intro i t
    unfold RectangularH3.AppendixV.Table.flag
    rw [decode_bits b m U hm i t]
    by_cases h:t∈U i <;> simp [h]
  · intro i t
    unfold RectangularH3.AppendixV.Table.flag
    rw [decode_bits b m V hm i t]
    by_cases h:t∈V i <;> simp [h]

/-- Numeric Hall certificate yields an actual encoded witness in the old
verifies predicate. No physical-bank or GridSpan theorem is invoked. -/
theorem hallRows_verifies {a b E j:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:HallRows a j E o q p u v) (o0:o.val=0) (qd:q o<256) (jd:j<256) :
    ∃ Q P C D:ℕ, verifiesV a b E j (byteV Q) (byteV P) (flagV (a-(j+1)) C) (flagV (a-(j+1)) D)=true := by
  obtain ⟨U,V,first⟩:=exists_firstPlan_of_hall_rows hit
  obtain ⟨hm,hd,pos,top,po,uo,vo,total,count,fits,rows,gate⟩:=hit
  apply codes_of_firstPlan (by omega) o0 first pos total
  · intro i
    exact lt_of_le_of_lt (top i) qd
  · intro i
    by_cases h:i=o
    · rw [h,po];decide
    · exact lt_of_le_of_lt (rows i h).2.1 jd
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.original_sum
#print axioms RectangularH3.DotFBWeighted.original_count
#print axioms RectangularH3.DotFBWeighted.verifies_of_decoded_firstPlan
#print axioms RectangularH3.DotFBWeighted.codes_of_firstPlan
#print axioms RectangularH3.DotFBWeighted.hallRows_verifies
