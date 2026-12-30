import QRVertexCheck2039
import QExactReject2039
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- SOURCE ONLY. Exact constant-vertex arithmetic for the new native
cycle strong50 + SUMMED B2 cap. No rank or original FA membership.
For each w, (49) gives [loV,hiV]. Split at the qCost affine cutoff.
Each of the two margins is a convex quadratic on either piece. A
single clamped vertex with verified adjacent inequalities suffices.
No interval g sweep, no native_decide. -/
namespace FAHall2039
open RectangularH3.AppendixV
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def nativeCycleLoss2039 (k w:ℕ):ℕ :=
  if 2*(k-1)≤w then 0 else (k-1)-(w/2-(k%2)*((w/2)%2))
def summedOverlapCap2039 (k t g:ℕ):ℕ :=k*(k-1)*g*(t-2)/(t-1)
def qrNativeDelta2039 (b m t:ℕ):ℕ := t-2-(b-1-m)

def qrQuad2039 (A B C:ℤ) (g:ℕ):ℤ := A*(g:ℤ)^2+B*g+C

theorem qrQuadVertexPositive2039 {A B C:ℤ} {lo hi v:ℕ}
    (ha:0≤A) (ok:vertexOK2039 (qrQuad2039 A B C) lo hi v=true) :
    ∀i,lo≤i→i≤hi→0<qrQuad2039 A B C i := by
  unfold vertexOK2039 at ok
  rcases of_decide_eq_true ok with empty|⟨vl,vr,pos,left,right⟩
  · intro i il ir;omega
  intro i il ir
  have eq:qrQuad2039 A B C i-qrQuad2039 A B C v=
      ((i:ℤ)-(v:ℤ))*(A*((i:ℤ)+(v:ℤ))+B):=by unfold qrQuad2039;ring
  by_cases lt:i<v
  · have hv:1≤v:=by omega
    have cast:((v-1:ℕ):ℤ)=(v:ℤ)-1:=by simp [Nat.cast_sub hv]
    have d:0≤qrQuad2039 A B C (v-1)-qrQuad2039 A B C v:=sub_nonneg.mpr (left (by omega))
    have d' : qrQuad2039 A B C (v-1)-qrQuad2039 A B C v= -(A*(2*(v:ℤ)-1)+B):=by
      unfold qrQuad2039;rw [cast];ring
    rw [d'] at d
    have ii:(i:ℤ)+(v:ℤ)≤2*(v:ℤ)-1:=by omega
    have hm:=mul_le_mul_of_nonneg_left ii ha
    have coef:A*((i:ℤ)+(v:ℤ))+B≤0:=by linarith
    have prod:=mul_nonneg_of_nonpos_of_nonpos (show (i:ℤ)-(v:ℤ)≤0 by omega) coef
    rw [←eq] at prod
    linarith
  · by_cases same:i=v
    · rwa [same]
    have d:0≤qrQuad2039 A B C (v+1)-qrQuad2039 A B C v:=sub_nonneg.mpr (right (by omega))
    have d' : qrQuad2039 A B C (v+1)-qrQuad2039 A B C v=A*(2*(v:ℤ)+1)+B:=by
      unfold qrQuad2039;rw [Nat.cast_add,Nat.cast_one];ring
    rw [d'] at d
    have ii:2*(v:ℤ)+1≤(i:ℤ)+(v:ℤ):=by omega
    have hm:=mul_le_mul_of_nonneg_left ii ha
    have coef:0≤A*((i:ℤ)+(v:ℤ))+B:=by linarith
    have prod:=mul_nonneg (show 0≤(i:ℤ)-(v:ℤ) by omega) coef
    rw [←eq] at prod
    linarith

def qrBranchCut2039 (c r w:ℕ):ℕ := (1+(r-c)*w)/c

def qrBranchCoeffs2039 (l E c r t k w:ℕ) (pos summed:Bool):ℤ×ℤ×ℤ :=
  let U:ℕ:=1+(r-c)*w
  let m:=l-w
  let M:=if summed then m else m-nativeCycleLoss2039 k w
  let A:ℤ:=if summed then (t-1:ℕ) else 1
  let B:ℤ:=A*((k:ℤ)*M-((E:ℤ)-2*w)-(if pos then (c:ℤ) else 0))-
    (if summed then (k:ℤ)*(k-1:ℕ)*(t-2:ℕ) else 0)
  let C:ℤ:=A*((if pos then (U:ℤ) else 0)-(w:ℤ)*((E:ℤ)-w))
  (A,B,C)

def qrBranchFace2039 (l E c r t k w:ℕ) (pos summed:Bool) : ℕ→ℤ :=
  let coeff:=qrBranchCoeffs2039 l E c r t k w pos summed
  qrQuad2039 coeff.1 coeff.2.1 coeff.2.2

def qrClampVertex2039 (lo hi:ℕ) (v:ℤ):ℕ := max lo (min hi v.toNat)

def qrBranchOneOK2039 (l E c r t k w lo hi:ℕ) (pos summed:Bool):Bool :=
  let abc:=qrBranchCoeffs2039 l E c r t k w pos summed
  let z:=(-abc.2.1)/(2*abc.1)
  let f:=qrBranchFace2039 l E c r t k w pos summed
  vertexOK2039 f lo hi (qrClampVertex2039 lo hi z) ||
    vertexOK2039 f lo hi (qrClampVertex2039 lo hi (z+1))

def qrBranchBothOK2039 (l E c r t k w lo hi:ℕ) (pos:Bool):Bool :=
  qrBranchOneOK2039 l E c r t k w lo hi pos false ||
    qrBranchOneOK2039 l E c r t k w lo hi pos true

def qrNativeCycleSummedLocal2039 (b l E c r t k w:ℕ):Bool :=
  let lo:=loV l E c r w (qrNativeDelta2039 b (l-w) t)
  let hi:=hiV l E t w
  let cut:=qrBranchCut2039 c r w
  qrBranchBothOK2039 l E c r t k w lo (min hi cut) true &&
    qrBranchBothOK2039 l E c r t k w (max lo (cut+1)) hi false

def qrNativeCycleSummedScan2039 (b l E c r t k:ℕ):Bool :=
  (List.range (l-1)).all fun i=>qrNativeCycleSummedLocal2039 b l E c r t k (i+1)

theorem qrBranchOnePositive2039 {l E c r t k w lo hi:ℕ} {pos summed:Bool}
    (ok:qrBranchOneOK2039 l E c r t k w lo hi pos summed=true) :
    ∀g,lo≤g→g≤hi→0<qrBranchFace2039 l E c r t k w pos summed g := by
  unfold qrBranchOneOK2039 at ok
  dsimp only at ok
  have ha:0≤(qrBranchCoeffs2039 l E c r t k w pos summed).1 := by
    cases summed <;> simp [qrBranchCoeffs2039]
  rcases Bool.or_eq_true_iff.mp ok with a|b
  · exact qrQuadVertexPositive2039 ha a
  · exact qrQuadVertexPositive2039 ha b

theorem qrBranchBothPositive2039 {l E c r t k w lo hi:ℕ} {pos:Bool}
    (ok:qrBranchBothOK2039 l E c r t k w lo hi pos=true) :
    ∀g,lo≤g→g≤hi→∃summed:Bool,0<qrBranchFace2039 l E c r t k w pos summed g := by
  intro g gl gh
  rcases Bool.or_eq_true_iff.mp ok with a|b
  · exact ⟨false,qrBranchOnePositive2039 a g gl gh⟩
  · exact ⟨true,qrBranchOnePositive2039 b g gl gh⟩

/-- qCost is exactly one affine branch, not an approximation to the
    original dimension cost. -/
theorem qrBranchCost2039 {c r w g:ℕ} (hc:0<c) (hrc:c≤r) :
    ((qCost r c w g:ℕ):ℤ)=
      if g≤qrBranchCut2039 c r w then ((1+(r-c)*w:ℕ):ℤ)-(c:ℤ)*g else 0 := by
  let U:=1+(r-c)*w
  have split:(r-c)*w+c*w=r*w:=by rw [←Nat.add_mul,Nat.sub_add_cancel hrc]
  have eq:1+r*w=U+c*w:=by unfold U;omega
  have hq:qCost r c w g=U-c*g:=by unfold qCost;rw [eq,Nat.mul_add];omega
  unfold qrBranchCut2039
  change ((qCost r c w g:ℕ):ℤ)=if g≤U/c then (U:ℤ)-(c:ℤ)*g else 0
  by_cases h:g≤U/c
  · have h':g*c≤U:=(Nat.le_div_iff_mul_le hc).mp h
    rw [if_pos h,hq,Nat.cast_sub (by rwa [Nat.mul_comm]),Nat.cast_mul]
  · have h':U<g*c:=(Nat.div_lt_iff_lt_mul hc).mp (by omega)
    rw [if_neg h,hq,Nat.sub_eq_zero_of_le (by rw [Nat.mul_comm];omega),Nat.cast_zero]

/-- Either actual strong50 supplies nonpositivity of its own literal
    quadratic branch. For the summed cap multiply by t−1 exactly. -/
theorem qrBranchNecessaryNonpos2039 {l E c r t k w g D:ℕ} {pos summed:Bool}
    (ht:2≤t) (pe:w+g≤E) (cost:1+r*w≤D+c*(w+g))
    (dCost:((qCost r c w g:ℕ):ℤ)=if pos then ((1+(r-c)*w:ℕ):ℤ)-(c:ℤ)*g else 0)
    (h50Native:D+k*(l-w-nativeCycleLoss2039 k w)*g≤(w+g)*(E-(w+g)))
    (h50Sum:D+k*(l-w)*g≤(w+g)*(E-(w+g))+summedOverlapCap2039 k t g) :
    qrBranchFace2039 l E c r t k w pos summed g≤0 := by
  have cmin:qCost r c w g≤D:=by unfold qCost;omega
  have n0:qCost r c w g+k*(l-w-nativeCycleLoss2039 k w)*g≤(w+g)*(E-(w+g)):=by omega
  have n1:qCost r c w g+k*(l-w)*g≤(w+g)*(E-(w+g))+summedOverlapCap2039 k t g:=by omega
  have N0:((qCost r c w g:ℕ):ℤ)+(k:ℤ)*(l-w-nativeCycleLoss2039 k w:ℕ)*g≤
      ((w:ℤ)+g)*((E:ℤ)-((w:ℤ)+g)):=by
    have h:((qCost r c w g+k*(l-w-nativeCycleLoss2039 k w)*g:ℕ):ℤ)≤
        ((w+g)*(E-(w+g)):ℕ):=by exact_mod_cast n0
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub pe] using h
  have N1:((qCost r c w g:ℕ):ℤ)+(k:ℤ)*(l-w:ℕ)*g≤
      ((w:ℤ)+g)*((E:ℤ)-((w:ℤ)+g))+(summedOverlapCap2039 k t g:ℕ):=by
    have h:((qCost r c w g+k*(l-w)*g:ℕ):ℤ)≤
        ((w+g)*(E-(w+g))+summedOverlapCap2039 k t g:ℕ):=by exact_mod_cast n1
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub pe] using h
  have capNat:(t-1)*summedOverlapCap2039 k t g≤k*(k-1)*g*(t-2):=by
    unfold summedOverlapCap2039
    rw [Nat.mul_comm (t-1)]
    exact Nat.div_mul_le_self ..
  have hCap:((t-1:ℕ):ℤ)*(summedOverlapCap2039 k t g:ℕ)≤
      (k:ℤ)*(k-1:ℕ)*g*(t-2:ℕ):=by exact_mod_cast capNat
  cases summed with
  | false =>
    have formula:qrBranchFace2039 l E c r t k w pos false g=
        ((qCost r c w g:ℕ):ℤ)+(k:ℤ)*(l-w-nativeCycleLoss2039 k w:ℕ)*g-
          ((w:ℤ)+g)*((E:ℤ)-((w:ℤ)+g)) := by
      rw [dCost]
      cases pos <;> simp [qrBranchFace2039,qrBranchCoeffs2039,qrQuad2039] <;> ring
    rw [formula]
    exact sub_nonpos.mpr N0
  | true =>
    let A:ℤ:=(t-1:ℕ)
    have ap:0≤A:=by positivity
    have ns:=mul_le_mul_of_nonneg_left N1 ap
    have formula:qrBranchFace2039 l E c r t k w pos true g=
        A*(((qCost r c w g:ℕ):ℤ)+(k:ℤ)*(l-w:ℕ)*g-
          ((w:ℤ)+g)*((E:ℤ)-((w:ℤ)+g)))-(k:ℤ)*(k-1:ℕ)*g*(t-2:ℕ) := by
      rw [dCost]
      cases pos <;> simp [qrBranchFace2039,qrBranchCoeffs2039,qrQuad2039,A] <;> ring
    rw [formula]
    change A*(summedOverlapCap2039 k t g:ℕ)≤_ at hCap
    calc
      _ = A*(((qCost r c w g:ℕ):ℤ)+(k:ℤ)*(l-w:ℕ)*g) -
          (A*(((w:ℤ)+g)*((E:ℤ)-((w:ℤ)+g)))+A*(summedOverlapCap2039 k t g:ℕ))+
          (A*(summedOverlapCap2039 k t g:ℕ)-(k:ℤ)*(k-1:ℕ)*g*(t-2:ℕ)) := by ring
      _ ≤ 0 := by
        rw [mul_add] at ns
        exact add_nonpos (sub_nonpos.mpr ns) (sub_nonpos.mpr hCap)

theorem qrNativeCycleSummedReject2039 {b l E c r t k w g D:ℕ}
    (lc:l<c) (hrc:c≤r) (ht:2≤t) (hw:0<w) (wL:w<l) (hg:0<g)
    (pe:w+g≤E) (cost:1+r*w≤D+c*(w+g)) (dim:g≤E-l) (arm:g≤(t-1)*w)
    (h49:(D:ℤ)+g*((l:ℤ)-w-qrNativeDelta2039 b (l-w) t)≤w*((E:ℤ)-(w+g)))
    (h50Native:D+k*(l-w-nativeCycleLoss2039 k w)*g≤(w+g)*(E-(w+g)))
    (h50Sum:D+k*(l-w)*g≤(w+g)*(E-(w+g))+summedOverlapCap2039 k t g)
    (ok:qrNativeCycleSummedScan2039 b l E c r t k=true):False := by
  have lo:=lowerFrom49 lc hg cost h49
  have hi:g≤hiV l E t w:=le_min dim arm
  have row:=List.all_eq_true.mp ok (w-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hw] at row
  unfold qrNativeCycleSummedLocal2039 at row
  dsimp only at row
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp row
  have d:=qrBranchCost2039 (w:=w) (g:=g) (by omega:0<c) hrc
  by_cases cut:g≤qrBranchCut2039 c r w
  · obtain ⟨mode,positive⟩:=qrBranchBothPositive2039 a g lo (le_min hi cut)
    rw [if_pos cut] at d
    exact (not_lt_of_ge (qrBranchNecessaryNonpos2039 (pos:=true) (summed:=mode) ht pe cost (by simpa using d) h50Native h50Sum)) positive
  · obtain ⟨mode,positive⟩:=qrBranchBothPositive2039 b g (max_le lo (by omega)) hi
    rw [if_neg cut] at d
    exact (not_lt_of_ge (qrBranchNecessaryNonpos2039 (pos:=false) (summed:=mode) ht pe cost (by simpa using d) h50Native h50Sum)) positive

#print axioms qrQuadVertexPositive2039
#print axioms qrBranchOnePositive2039
#print axioms qrBranchBothPositive2039
#print axioms qrBranchCost2039
#print axioms qrBranchNecessaryNonpos2039
#print axioms qrNativeCycleSummedReject2039
end FAHall2039
