import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace RectangularH3.X2

private theorem shift_offset_add0615 {a : ℕ} [NeZero a] (m n : ℕ) :
    Fin.ofNat a m+Fin.ofNat a n=Fin.ofNat a (m+n) := by
  apply Fin.ext
  change (m%a+n%a)%a=(m+n)%a
  rw [Nat.mod_add_mod,Nat.add_mod_mod]

/-- Exact six owner layout for the genuine cyclic shift. The receiver's
third predecessor is j+k, not idx 2 unless k=2. Collision equalities
are excluded only where the original six-label physical constructor
needs distinct labels. -/
theorem x2_physical_shift_layout0615 {a k : ℕ} [NeZero a]
    (ha : 7≤a) (hk : 2≤k) (hka : k+3≤a)
    (h0 : 2*k+2≠a) (h1 : 2*k+1≠a) (h2 : 2*k≠a)
    (G : Equiv.Perm (Fin a)) (hG : ∀u,G u=u+Fin.ofNat a k) (g : Fin a) :
    ∃ (idx : Fin 6↪Fin a) (p : Fin a),
      idx 3=g ∧ finRotate a (idx 0)=idx 1 ∧
      (G.trans (finRotate a)) (idx 0)=idx 3 ∧
      finRotate a (idx 1)=idx 2 ∧
      (G.trans (finRotate a)) (idx 1)=idx 4 ∧
      finRotate a (idx 3)=idx 4 ∧
      (G.trans (finRotate a)) (idx 3)=idx 5 ∧ G (idx 1)=idx 3 ∧
      finRotate a p=idx 3 ∧ idx 3≠p ∧ idx 1≠p ∧ idx 0≠p ∧
      (∀u,u≠finRotate a u) ∧
      (∀u,u≠(G.trans (finRotate a)) u) ∧
      (∀u,finRotate a u≠(G.trans (finRotate a)) u) := by
  let z := (2*k+2)%a
  have hz : z<a := Nat.mod_lt _ (by omega)
  have hz0 : z≠0 ∧ z≠1 ∧ z≠2 ∧ z≠k+1 ∧ z≠k+2 := by
    dsimp [z] at ⊢
    by_cases h : 2*k+2<a
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : a≤2*k+2),
        Nat.mod_eq_of_lt (by omega : 2*k+2-a<a)]
      omega
  let s (t : Fin 6) : ℕ := if t.val=5 then z else if 3≤t.val then k+t.val-2 else t.val
  have hs (t : Fin 6) : s t<a := by
    dsimp [s]
    split
    · exact hz
    · split <;> omega
  let u : Fin 6↪Fin a := ⟨fun t=>⟨s t,hs t⟩,by
    intro x y he
    have hxy : s x=s y := congrArg Fin.val he
    apply Fin.ext
    dsimp [s] at hxy
    split at hxy <;> split at hxy <;> (try split at hxy) <;> (try split at hxy) <;> omega⟩
  let j := g-Fin.ofNat a (k+1)
  let idx : Fin 6↪Fin a := ⟨fun t=>j+u t,fun _ _ h=>u.injective (add_left_cancel h)⟩
  have hr (t : Fin 6) : idx t=j+Fin.ofNat a (s t) := by
    apply congrArg (j+·)
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (hs t)).symm
  have hJ : idx 0=j := by
    rw [hr 0]
    change j+0=j
    exact add_zero _
  have hI : idx 1=j+1 := hr 1
  have hNext : idx 2=j+Fin.ofNat a 2 := hr 2
  have hReceiver : idx 3=j+Fin.ofNat a (k+1) := hr 3
  have hOut : idx 4=j+Fin.ofNat a (k+2) := hr 4
  have hFar : idx 5=j+Fin.ofNat a (2*k+2) := by
    rw [hr 5]
    apply congrArg (j+·)
    apply Fin.ext
    change z%a=(2*k+2)%a
    exact Nat.mod_eq_of_lt hz
  let p := j+Fin.ofNat a k
  have hRot (u : Fin a) : finRotate a u=u+1 := finRotate_apply u
  have hFarEq (u : Fin a) : (G.trans (finRotate a)) u=u+Fin.ofNat a (k+1) := by
    rw [Equiv.trans_apply,hRot,hG,add_assoc]
    exact congrArg (u+·) (shift_offset_add0615 k 1)
  have hAdd (m n : ℕ) : j+Fin.ofNat a m+Fin.ofNat a n=j+Fin.ofNat a (m+n) := by
    rw [add_assoc,shift_offset_add0615]
  have hNe (m n : ℕ) (hm : m<a) (hn : n<a) (h : m≠n) :
      Fin.ofNat a m ≠ Fin.ofNat a n := by
    intro he
    have hv := congrArg Fin.val he
    change m%a=n%a at hv
    rw [Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn] at hv
    exact h hv
  refine ⟨idx,p,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hReceiver]
    exact sub_add_cancel _ _
  · rw [hRot,hJ,hI]
  · rw [hFarEq,hJ,hReceiver]
  · rw [hRot,hI,hNext]
    exact hAdd 1 1
  · rw [hFarEq,hI,hOut]
    calc
      _=j+Fin.ofNat a (1+(k+1)) := hAdd 1 (k+1)
      _=_ := by congr 2; omega
  · rw [hRot,hReceiver,hOut]
    exact hAdd (k+1) 1
  · rw [hFarEq,hReceiver,hFar]
    rw [hAdd (k+1) (k+1)]
    congr 2; omega
  · rw [hG,hI,hReceiver]
    calc
      _=j+Fin.ofNat a (1+k) := hAdd 1 k
      _=_ := by congr 2; omega
  · rw [hRot,hReceiver]
    exact hAdd k 1
  · rw [hReceiver]
    intro h
    exact hNe (k+1) k (by omega) (by omega) (by omega) (add_left_cancel h)
  · rw [hI]
    intro h
    exact hNe 1 k (by omega) (by omega) (by omega) (add_left_cancel h)
  · rw [hJ]
    intro h
    exact hNe 0 k (by omega) (by omega) (by omega)
      (add_left_cancel (show j+0=j+Fin.ofNat a k by simpa only [add_zero] using h))
  · intro v h
    rw [hRot] at h
    exact hNe 0 1 (by omega) (by omega) (by omega)
      (add_left_cancel (show v+0=v+1 by simpa only [add_zero] using h))
  · intro v h
    rw [hFarEq] at h
    exact hNe 0 (k+1) (by omega) (by omega) (by omega)
      (add_left_cancel (show v+0=v+Fin.ofNat a (k+1) by simpa only [add_zero] using h))
  · intro v h
    rw [hRot,hFarEq] at h
    exact hNe 1 (k+1) (by omega) (by omega) (by omega) (add_left_cancel h)

/-- Under the allowed shift bounds the exact repeated sixth offset
coincides with one of the first five precisely in one of the three
modular collision equalities; no artificial extra collision is introduced. -/
theorem x2_shift_collision_exact0615 {a k : ℕ} (hk : 2≤k) (hka : k+3≤a) :
    let z := (2*k+2)%a
    (z=0∨z=1∨z=2∨z=k+1∨z=k+2) ↔
      (2*k+2=a∨2*k+1=a∨2*k=a) := by
  intro z
  dsimp [z]
  by_cases h : 2*k+2<a
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : a≤2*k+2),
      Nat.mod_eq_of_lt (by omega : 2*k+2-a<a)]
    omega

#print axioms x2_physical_shift_layout0615
#print axioms x2_shift_collision_exact0615
end RectangularH3.X2
