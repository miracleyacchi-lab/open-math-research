import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace RectangularH3.X2

private theorem shift_offset_add1059 {a : ℕ} [NeZero a] (m n : ℕ) :
    Fin.ofNat a m+Fin.ofNat a n=Fin.ofNat a (m+n) := by
  apply Fin.ext
  change (m%a+n%a)%a=(m+n)%a
  rw [Nat.mod_add_mod,Nat.add_mod_mod]

/-- Exact six owner layout for the genuine cyclic shift. The receiver's
third predecessor is j+k, not idx 2 unless k=2. Collision equalities
are excluded only where the original six-label physical constructor
needs distinct labels. -/
theorem x2_physical_collision_layout1059 {a k : ℕ} [NeZero a]
    (ha : 7≤a) (hk : 2≤k) (hka : k+3≤a)
    (G : Equiv.Perm (Fin a)) (hG : ∀u,G u=u+Fin.ofNat a k) (g : Fin a) :
    ∃ (idx : Fin 6→Fin a) (p : Fin a),
      Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a) ∧
      (2*k+2=a→idx 5=idx 0) ∧ (2*k+1=a→idx 5=idx 1) ∧ (2*k=a→idx 5=idx 2) ∧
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
  let s (t : Fin 6) : ℕ := if t.val=5 then z else if 3≤t.val then k+t.val-2 else t.val
  have hs (t : Fin 6) : s t<a := by
    dsimp [s]
    split
    · exact hz
    · split <;> omega
  let u : Fin 6→Fin a := fun t=>⟨s t,hs t⟩
  let j := g-Fin.ofNat a (k+1)
  let idx : Fin 6→Fin a := fun t=>j+u t
  have hFirst : Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a) := by
    intro x y he
    have hxy : s x.castSucc=s y.castSucc := congrArg Fin.val (add_left_cancel he)
    have hx : x.val<5 := x.isLt
    have hy : y.val<5 := y.isLt
    apply Fin.ext
    dsimp [s] at hxy
    split at hxy <;> split at hxy <;> (try split at hxy) <;> (try split at hxy) <;> omega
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
    exact congrArg (u+·) (shift_offset_add1059 k 1)
  have hAdd (m n : ℕ) : j+Fin.ofNat a m+Fin.ofNat a n=j+Fin.ofNat a (m+n) := by
    rw [add_assoc,shift_offset_add1059]
  have hNe (m n : ℕ) (hm : m<a) (hn : n<a) (h : m≠n) :
      Fin.ofNat a m ≠ Fin.ofNat a n := by
    intro he
    have hv := congrArg Fin.val he
    change m%a=n%a at hv
    rw [Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn] at hv
    exact h hv
  refine ⟨idx,p,hFirst,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hc
    rw [hFar,hJ,hc]
    have hmod : Fin.ofNat a a=0 := by
      apply Fin.ext
      change a%a=0
      exact Nat.mod_self a
    rw [hmod,add_zero]
  · intro hc
    rw [hFar,hI]
    apply congrArg (j+·)
    apply Fin.ext
    change (2*k+2)%a=1%a
    rw [Nat.mod_eq_sub_mod (by omega : a≤2*k+2),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega : 1<a)]
    omega
  · intro hc
    rw [hFar,hNext]
    apply congrArg (j+·)
    apply Fin.ext
    change (2*k+2)%a=2%a
    rw [Nat.mod_eq_sub_mod (by omega : a≤2*k+2),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega : 2<a)]
    omega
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


#print axioms x2_physical_collision_layout1059
end RectangularH3.X2
