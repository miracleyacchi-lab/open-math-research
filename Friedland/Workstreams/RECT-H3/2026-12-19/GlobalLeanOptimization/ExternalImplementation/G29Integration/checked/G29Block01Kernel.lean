import G29Block01Literal
import G29OwnedKernel
import Mathlib.Tactic.FinCases

namespace RectangularH3.External.G29
open RectangularH3.Packet Matrix
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev F01 := ZMod 1009
abbrev QIdx01 := Fin 2 × Fin 24 × Fin 46

def axisOfFin2 (k : Fin 2) : {c : Fin 75 // classify c = (0 : Fin 38)} :=
  ⟨axisLift01 k,by
    apply (classify_eq_zero_iff _).2
    have := k.isLt
    change k.val=0 ∨ k.val=1
    omega⟩

def fin2OfAxis (k : {c : Fin 75 // classify c = (0 : Fin 38)}) : Fin 2 :=
  ⟨k.val.val,by
    have h := (classify_eq_zero_iff _).1 k.property
    omega⟩

theorem axis_roundtrip01 (ax : {c : Fin 75 // classify c = (0 : Fin 38)}) :
    axisOfFin2 (fin2OfAxis ax) = ax := by
  apply Subtype.ext
  apply Fin.ext
  rfl

def xmod01 (k : Fin 2) (u : Fin 25) : F01 := rawX01Int (ownerLift01 k) u
def ymod01 (k : Fin 2) (v : Fin 47) : F01 := rawY01Int (ownerLift01 k) v

theorem xmod01_pivot (k : Fin 2) : xmod01 k 0 ≠ 0 := by
  fin_cases k <;> unfold xmod01 <;> rw [rawX01Int_eq] <;> decide +kernel

theorem ymod01_pivot (k : Fin 2) : ymod01 k 0 ≠ 0 := by
  fin_cases k <;> unfold ymod01 <;> rw [rawY01Int_eq] <;> decide +kernel

def residual01 (k : Fin 2) :=
  G29Owned.residual (fun u => xmod01 k u / xmod01 k 0)
    (fun v => ymod01 k v / ymod01 k 0)

def slice01 (k : Fin 2) (T : Physical01 → F01) : Fin 25 → Fin 47 → F01 :=
  fun u v => T (u,v,axisOfFin2 k)

def proj01 : (Physical01 → F01) →ₗ[F01] (QIdx01 → F01) where
  toFun T q := residual01 q.1 (slice01 q.1 T) q.2.1 q.2.2
  map_add' T S := by
    funext q
    change residual01 q.1 (slice01 q.1 T + slice01 q.1 S) q.2.1 q.2.2 =
      (residual01 q.1 (slice01 q.1 T) + residual01 q.1 (slice01 q.1 S)) q.2.1 q.2.2
    rw [map_add]
  map_smul' c T := by
    funext q
    change residual01 q.1 (c • slice01 q.1 T) q.2.1 q.2.2 =
      (c • residual01 q.1 (slice01 q.1 T)) q.2.1 q.2.2
    rw [map_smul]

def ownedCoeffsOf01 (u : Fin 2 → Fin 47 → F01) (v : Fin 2 → Fin 25 → F01) :
    J01 → F01
  | .inl (.inl (k,j)) => u k j
  | .inl (.inr (k,i)) => v k i.succ
  | .inr _ => 0

theorem physicalSecond01 (k z : Fin 2) (i : Fin 25) (j v : Fin 47) :
    modLiteral01 (i,j,axisOfFin2 k) (.inl (.inl (z,v))) =
      if z=k then (if v=j then xmod01 k i else 0) else 0 := by
  have hd : (axisLift01 z = axisLift01 k) ↔ z=k := by
    constructor
    · intro h
      exact Fin.ext (congrArg (fun a : Fin 75 => a.val) h)
    · rintro rfl
      rfl
  by_cases hz : z=k
  · subst z
    by_cases hv : v=j <;>
      simp [modLiteral01,intLiteral01,intFirst01,intSecond01,intThird01, axisOfFin2,
        owner_ownerLift01,hv,xmod01]
  · simp [modLiteral01,intLiteral01,intFirst01,intSecond01,intThird01,axisOfFin2,
      owner_ownerLift01,hd,hz]

theorem physicalFirst01 (k z : Fin 2) (i : Fin 25) (j : Fin 47) (u : Fin 24) :
    modLiteral01 (i,j,axisOfFin2 k) (.inl (.inr (z,u))) =
      if z=k then (if u.succ=i then ymod01 k j else 0) else 0 := by
  have hd : (axisLift01 z = axisLift01 k) ↔ z=k := by
    constructor
    · intro h
      exact Fin.ext (congrArg (fun a : Fin 75 => a.val) h)
    · rintro rfl
      rfl
  by_cases hz : z=k
  · subst z
    by_cases hu : u.succ=i <;>
      simp [modLiteral01,intLiteral01,intFirst01,intSecond01,intThird01,axisOfFin2,
        owner_ownerLift01,hu,ymod01]
  · simp [modLiteral01,intLiteral01,intFirst01,intSecond01,intThird01,axisOfFin2,
      owner_ownerLift01,hd,hz]

theorem ownedCoeffsOf01_apply (u : Fin 2 → Fin 47 → F01)
    (v : Fin 2 → Fin 25 → F01) (hv : ∀ k, v k 0 = 0)
    (k : Fin 2) (i : Fin 25) (j : Fin 47) :
    modLiteral01.mulVec (ownedCoeffsOf01 u v) (i,j,axisOfFin2 k) =
      xmod01 k i * u k j + v k i * ymod01 k j := by
  classical
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [ownedCoeffsOf01,physicalSecond01,physicalFirst01,mul_zero,Finset.sum_const_zero,add_zero]
  simp only [ite_mul,zero_mul,Finset.sum_ite_irrel]
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [hv]
  · simp [mul_comm]

theorem kernel01_covered (T : Physical01 → F01) (h : T ∈ LinearMap.ker proj01) :
    ∃ w, modLiteral01.mulVec w = T := by
  rw [LinearMap.mem_ker] at h
  have hh (k : Fin 2) : residual01 k (slice01 k T) = 0 := by
    funext i j
    exact congrFun h (k,i,j)
  have hk (k : Fin 2) := (G29Owned.residual_raw_zero_iff_arms
    (xmod01 k) (ymod01 k) (xmod01_pivot k) (ymod01_pivot k) (slice01 k T)).1 (hh k)
  choose u v hv hav using hk
  refine ⟨ownedCoeffsOf01 u v,?_⟩
  funext p
  rcases p with ⟨i,j,ax⟩
  have hh₁ := ownedCoeffsOf01_apply u v hv (fin2OfAxis ax) i j
  rw [← hav (fin2OfAxis ax) i j] at hh₁
  simpa only [slice01,axis_roundtrip01] using hh₁

def ownedArmCoeffs (T : Physical01 → F01) : J01 → F01 :=
  ownedCoeffsOf01
    (fun k j => slice01 k T 0 j / xmod01 k 0)
    (fun k i => (slice01 k T i 0 - xmod01 k i * (slice01 k T 0 0 / xmod01 k 0)) /
      ymod01 k 0)

/-- Fixed Block01's coefficient vector, not just existence of some lift. -/
theorem hker01 (T : Physical01 → F01) (h : T ∈ LinearMap.ker proj01) :
    modLiteral01.mulVec (ownedArmCoeffs T) = T := by
  rw [LinearMap.mem_ker] at h
  have hh (k : Fin 2) : residual01 k (slice01 k T) = 0 := by
    funext i j
    exact congrFun h (k,i,j)
  have hk (k : Fin 2) := (G29Owned.residual_raw_zero_iff_arms
    (xmod01 k) (ymod01 k) (xmod01_pivot k) (ymod01_pivot k) (slice01 k T)).1 (hh k)
  choose u v hv hav using hk
  have huEq : u = fun k j => slice01 k T 0 j / xmod01 k 0 := by
    funext k j
    apply (eq_div_iff (xmod01_pivot k)).2
    rw [mul_comm]
    simpa [hv k] using (hav k 0 j).symm
  have hvEq : v = fun k i =>
      (slice01 k T i 0 - xmod01 k i * (slice01 k T 0 0 / xmod01 k 0)) / ymod01 k 0 := by
    funext k i
    apply (eq_div_iff (ymod01_pivot k)).2
    change v k i * ymod01 k 0 = slice01 k T i 0 -
      xmod01 k i * (slice01 k T 0 0 / xmod01 k 0)
    rw [hav k i 0, ← show u k 0 = slice01 k T 0 0 / xmod01 k 0 from congrFun (congrFun huEq k) 0]
    ring
  have hcoef : ownedCoeffsOf01 u v = ownedArmCoeffs T := by
    rw [huEq,hvEq]
    rfl
  rw [← hcoef]
  funext p
  rcases p with ⟨i,j,ax⟩
  have hh₁ := ownedCoeffsOf01_apply u v hv (fin2OfAxis ax) i j
  rw [← hav (fin2OfAxis ax) i j] at hh₁
  simpa only [slice01,axis_roundtrip01] using hh₁

#print axioms kernel01_covered
#print axioms hker01
end
end RectangularH3.External.G29
