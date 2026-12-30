import FBSameMarkedLayout2039
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.ToLin

/- Exact single affine parameter family for the actual SAME marked
   source/receiver. The group's tail sum is built into the actual base
   X row. No independent source/receiver factors or quotient normals.
   The base variable on a marked row is its actual group sum. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {a n d:Nat}

abbrev SMVar (a n d:Nat):=Fin d⊕(Fin n×Fin a)
abbrev SMPol (a n d:Nat):=MvPolynomial (SMVar a n d) ℂ
abbrev SMRad (n:Nat):=Fin n⊕Unit
abbrev SMCorr (a n d:Nat):=(Fin n×Fin 4)⊕(Fin d×Fin a)

def smTailA (L:SameMarkedLayout a n d) (u:Fin (a-6)):Fin a:=
  ⟨6+u.val,by have h:=L.six_le;omega⟩
def smOrdB (u:Fin 3):Fin 4:=⟨u.val+1,by omega⟩
def smMarkA (L:SameMarkedLayout a n d):Fin a:=⟨0,by have h:=L.six_le;omega⟩

/-- All actual ordinary X coordinates. The real base row of each group
    is its marked sum minus the other actual rows, with tail sum zero. -/
noncomputable def smX (L:SameMarkedLayout a n d) (l:Fin n) (i:Fin a):SMPol a n d:=
  if l=L.base (L.group l) then
    (if i.val<6 then MvPolynomial.X (.inr (l,i)) else 0)-
      ∑u:SMFree a,if L.group (L.freeLabel u)=L.group l then
        MvPolynomial.X (.inr (L.freeLabel u,i)) else 0
  else MvPolynomial.X (.inr (l,i))

noncomputable def smYg (L:SameMarkedLayout a n d) (g:Fin d) (b:Fin 4):SMPol a n d:=
  if b=0 then MvPolynomial.X (.inl g) else MvPolynomial.C (if b=L.color g then 1 else 0)
noncomputable def smY (L:SameMarkedLayout a n d) (l:Fin n) (b:Fin 4):SMPol a n d:=
  smYg L (L.group l) b

theorem smX_free (L:SameMarkedLayout a n d) (u:SMFree a) (i:Fin a):
    smX L (L.freeLabel u) i=MvPolynomial.X (.inr (L.freeLabel u,i)):=by
  rw [smX,if_neg (L.free_nonbase u)]

theorem smX_base (L:SameMarkedLayout a n d) (g:Fin d) (i:Fin a):
    smX L (L.base g) i=
      (if i.val<6 then MvPolynomial.X (.inr (L.base g,i)) else 0)-
      ∑u:SMFree a,if L.group (L.freeLabel u)=g then
        MvPolynomial.X (.inr (L.freeLabel u,i)) else 0:=by
  rw [smX,L.base_group,if_pos rfl]

/-- Actual source free block, reindexed to its genuine nonbase labels. -/
noncomputable def smAfreePoly (L:SameMarkedLayout a n d):Matrix (SMFree a) (SMFree a) (SMPol a n d):=
  fun u v=>smX L (L.freeLabel u) (smTailA L v.1)*smY L (L.freeLabel u) (smOrdB v.2)

def smFreeEval (L:SameMarkedLayout a n d):SMVar a n d→ℂ:=
  Sum.elim (fun _=>0) (fun li=>if li.2.val=6+(L.freeOf li.1).1.val then 1 else 0)

theorem smFreeSample_read (L:SameMarkedLayout a n d) (u v:SMFree a):
    ((smAfreePoly L).map (MvPolynomial.eval (smFreeEval L))) u v=if u=v then 1 else 0:=by
  classical
  change eval (smFreeEval L)
      (smX L (L.freeLabel u) (smTailA L v.1)*smY L (L.freeLabel u) (smOrdB v.2))=_
  rw [map_mul,smX_free,MvPolynomial.eval_X]
  have hb:smOrdB v.2≠0:=by
    intro h
    have z:=congrArg Fin.val h
    change v.2.val+1=0 at z
    omega
  rw [smY,smYg,if_neg hb,MvPolynomial.eval_C]
  change (if 6+v.1.val=6+(L.freeOf (L.freeLabel u)).1.val then (1:ℂ) else 0)*
      (if smOrdB v.2=L.color (L.group (L.freeLabel u)) then 1 else 0)=_
  rw [L.free_left]
  have ea:6+v.1.val=6+u.1.val ↔ v.1=u.1:=by
    constructor
    · intro h
      apply Fin.ext
      omega
    · intro h
      rw [h]
  have eb:smOrdB v.2=L.color (L.group (L.freeLabel u)) ↔ v.2=u.2:=by
    constructor
    · intro h
      have z:=congrArg Fin.val h
      change v.2.val+1=(L.color (L.group (L.freeLabel u))).val at z
      rw [L.free_color] at z
      apply Fin.ext
      omega
    · intro h
      apply Fin.ext
      change v.2.val+1=(L.color (L.group (L.freeLabel u))).val
      rw [L.free_color,h]
  by_cases e1:v.1=u.1
  · have hA:(if 6+v.1.val=6+u.1.val then (1:ℂ) else 0)=1:=if_pos (ea.mpr e1)
    by_cases e2:v.2=u.2
    · have hB:(if smOrdB v.2=L.color (L.group (L.freeLabel u)) then (1:ℂ) else 0)=1:=if_pos (eb.mpr e2)
      have hr:(if u=v then (1:ℂ) else 0)=1:=if_pos ((Prod.ext e1 e2).symm)
      exact (congrArg₂ (·*·) hA hB).trans ((one_mul (1:ℂ)).trans hr.symm)
    · have hB:(if smOrdB v.2=L.color (L.group (L.freeLabel u)) then (1:ℂ) else 0)=0:=if_neg (fun h=>e2 (eb.mp h))
      have ne:u≠v:=fun h=>e2 (congrArg (fun t:SMFree a=>t.2) h.symm)
      have hr:(if u=v then (1:ℂ) else 0)=0:=if_neg ne
      exact (congrArg₂ (·*·) hA hB).trans ((one_mul (0:ℂ)).trans hr.symm)
  · have hA:(if 6+v.1.val=6+u.1.val then (1:ℂ) else 0)=0:=if_neg (fun h=>e1 (ea.mp h))
    have ne:u≠v:=fun h=>e1 (congrArg (fun t:SMFree a=>t.1) h.symm)
    have hr:(if u=v then (1:ℂ) else 0)=0:=if_neg ne
    exact (congrArg (fun x:ℂ=>x*(if smOrdB v.2=L.color (L.group (L.freeLabel u)) then 1 else 0)) hA).trans ((zero_mul _).trans hr.symm)

/-- Nonempty actual free determinant gate, established by the exact
    coordinate assignment, not a rank search. -/
theorem smFreeSample_onto (L:SameMarkedLayout a n d):
    Function.Surjective ((smAfreePoly L).map (MvPolynomial.eval (smFreeEval L))).mulVec:=by
  classical
  have eq:(smAfreePoly L).map (MvPolynomial.eval (smFreeEval L))=1:=by
    ext u v
    rw [smFreeSample_read,Matrix.one_apply]
  rw [eq]
  intro v
  exact ⟨v,Matrix.one_mulVec v⟩

/-- The deterministic structural auxiliary sample for one target group. -/
def smAuxEval (L:SameMarkedLayout a n d) (target:Fin d):SMVar a n d→ℂ:=
  Sum.elim (fun h=>if L.alpha target h then 1 else 0)
    (fun li=>if L.slot target li.1=some li.2 then 1 else 0)

def smXval (L:SameMarkedLayout a n d) (z:SMVar a n d→ℂ) (l:Fin n):Fin a→ℂ:=
  fun i=>eval z (smX L l i)
def smYgval (L:SameMarkedLayout a n d) (z:SMVar a n d→ℂ) (g:Fin d):Fin 4→ℂ:=
  fun b=>eval z (smYg L g b)

theorem smAuxX_free (L:SameMarkedLayout a n d) (target:Fin d) (u:SMFree a) (i:Fin a):
    smXval L (smAuxEval L target) (L.freeLabel u) i=
      if L.slot target (L.freeLabel u)=some i then 1 else 0:=by
  rw [smXval,smX_free,MvPolynomial.eval_X]
  rfl

/-- A true base row plus the other true rows of its group recovers its
    marked sum slot. This is the actual zero tail sum of the proof. -/
theorem smAuxX_group_sum (L:SameMarkedLayout a n d) (target g:Fin d) (i:Fin a):
    smXval L (smAuxEval L target) (L.base g) i+
      (∑u:SMFree a,if L.group (L.freeLabel u)=g then
        smXval L (smAuxEval L target) (L.freeLabel u) i else 0)=
      (if L.slot target (L.base g)=some i then 1 else 0):=by
  classical
  change eval (smAuxEval L target) (smX L (L.base g) i) +
    (∑u:SMFree a,if L.group (L.freeLabel u)=g then smXval L (smAuxEval L target) (L.freeLabel u) i else 0) = _
  rw [smX_base,map_sub,map_sum]
  have evalFree (u:SMFree a):
      eval (smAuxEval L target) (if L.group (L.freeLabel u)=g then
        MvPolynomial.X (.inr (L.freeLabel u,i)) else 0)=
      if L.group (L.freeLabel u)=g then
        smXval L (smAuxEval L target) (L.freeLabel u) i else 0:=by
    by_cases e:L.group (L.freeLabel u)=g
    · rw [if_pos e,if_pos e]
      change eval (smAuxEval L target) (MvPolynomial.X (.inr (L.freeLabel u,i))) =
        eval (smAuxEval L target) (smX L (L.freeLabel u) i)
      rw [smX_free]
    · rw [if_neg e,if_neg e,map_zero]
  have hsum : (∑u:SMFree a,eval (smAuxEval L target) (if L.group (L.freeLabel u)=g then MvPolynomial.X (.inr (L.freeLabel u,i)) else 0)) =
    ∑u:SMFree a,if L.group (L.freeLabel u)=g then smXval L (smAuxEval L target) (L.freeLabel u) i else 0 :=
      Finset.sum_congr rfl (fun u _=>evalFree u)
  rw [hsum,sub_add_cancel]
  by_cases hi:i.val<6
  · have hv:(if i.val<6 then (MvPolynomial.X (.inr (L.base g,i)):SMPol a n d) else 0)=MvPolynomial.X (.inr (L.base g,i)):=if_pos hi
    calc
      _ = eval (smAuxEval L target) (MvPolynomial.X (.inr (L.base g,i))) := congrArg (fun f:SMPol a n d=>eval (smAuxEval L target) f) hv
      _ = smAuxEval L target (.inr (L.base g,i)) := by rw [MvPolynomial.eval_X]
      _ = _ := rfl
  · have ne:L.slot target (L.base g)≠some i:=fun h=>hi (L.base_slot_marked target g i h)
    rw [if_neg hi,map_zero,if_neg ne]

/-- Literal auxiliary y is f_color plus the selected alpha times f0. -/
theorem smAuxY_read (L:SameMarkedLayout a n d) (target g:Fin d) (b:Fin 4):
    smYgval L (smAuxEval L target) g b=
      (if b=L.color g then 1 else 0)+(if L.alpha target g then 1 else 0)*(if b=0 then 1 else 0):=by
  by_cases hb:b=0
  · subst b
    rw [smYgval,smYg,if_pos rfl,MvPolynomial.eval_X]
    have ne:(0:Fin 4)≠L.color g:=Ne.symm (L.color_ne_zero g)
    simp [smAuxEval,ne]
  · rw [smYgval,smYg,if_neg hb,MvPolynomial.eval_C]
    simp [hb]

/-- Literal actual full radial product rows, ordinary plus fixed mark. -/
noncomputable def smRadialPoly (L:SameMarkedLayout a n d):Matrix (SMRad n) (Fin a×Fin 4) (SMPol a n d)
  | .inl l,ab=>smX L l ab.1*smY L l ab.2
  | .inr _,ab=>MvPolynomial.C (if ab.1=smMarkA L ∧ ab.2=0 then 1 else 0)

/-- True ordinary B motions per physical label and actual ordinary A
    motions on the real base label of each group. The latter are valid
    exactly because the source and receiver block are the SAME. -/
noncomputable def smVelPoly (L:SameMarkedLayout a n d):SMCorr a n d→(Fin a×Fin 4)→SMPol a n d
  | .inl (l,b),ab=>smX L l ab.1*MvPolynomial.C (if ab.2=b then 1 else 0)
  | .inr (g,i),ab=>MvPolynomial.C (if ab.1=i then 1 else 0)*smYg L g ab.2

def smCorrGroup (L:SameMarkedLayout a n d):SMCorr a n d→Fin d:=
  Sum.elim (fun lb=>L.group lb.1) Prod.fst

noncomputable def smTargetPoly (L:SameMarkedLayout a n d) (g:Fin d):
    Matrix (Fin a×Fin 4) (SMRad n⊕SMCorr a n d) (SMPol a n d):=
  fun ab q=>match q with
    | .inl r=>smRadialPoly L r ab
    | .inr h=>if smCorrGroup L h=g then smVelPoly L h ab else 0

#print axioms smX_free
#print axioms smX_base
#print axioms smFreeSample_read
#print axioms smFreeSample_onto
#print axioms smAuxX_free
#print axioms smAuxX_group_sum
#print axioms smAuxY_read
end
end RectangularH3.FBOriginalV24
