import GeneralS1Expanded1015
import PeriodPartition1015
import GaleUniformPeriod2258
import Mathlib.Logic.Equiv.Fin.Rotate

namespace RectangularH3.GeneralS1
open RectangularH3.Gale
open scoped BigOperators

private theorem rotate_val1015 {n : ℕ} (hn : 2≤n) (i : Fin n) :
    (finRotate n i).val = if i.val+1<n then i.val+1 else 0 := by
  let _ : NeZero n := ⟨by omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<n by omega)]
  split_ifs with hi
  · exact Nat.mod_eq_of_lt hi
  · have hi' := i.isLt
    rw [show i.val+1=n by omega,Nat.mod_self]

/-- The explicit selected witness closes all 3 periods on a common
pair configuration by the already verified uniform-period theorem. -/
theorem grid_general_first_excess_capacity1015 {q n k : ℕ} (hq : 3≤q) (hn : 4≤n)
    (hk : k≤q*n) (hcap : q*n≤k*(n+4)) :
    GridSpan (q+1) (n+1) (q*n-k) (q*n) := by
  let σ : Equiv.Perm (Fin n) := finRotate n
  let t (i : Fin n) : ℂ := (i.val+1 : ℕ)
  have hti : Function.Injective t := by
    intro i j h
    change ((i.val+1 : ℕ) : ℂ)=((j.val+1 : ℕ) : ℂ) at h
    have hh : i.val+1=j.val+1 := by exact_mod_cast h
    exact Fin.ext (by omega)
  have htnz (i : Fin n) : t i≠0 := by
    intro h
    change ((i.val+1 : ℕ) : ℂ)=0 at h
    have hh : i.val+1=0 := by exact_mod_cast h
    omega
  have hmove (i : Fin n) : σ i≠i := by
    intro h
    have hv := rotate_val1015 (by omega : 2≤n) i
    change (σ i).val=_ at hv
    rw [h] at hv
    have hi := i.isLt
    split_ifs at hv <;> omega
  have hcycle (i : Fin n) : σ i≠σ.symm i := by
    intro h
    have h2 : σ (σ i)=i := by rw [h,Equiv.apply_symm_apply]
    have hv0 := rotate_val1015 (by omega : 2≤n) i
    have hv1 := rotate_val1015 (by omega : 2≤n) (σ i)
    change (σ i).val=_ at hv0
    change (σ (σ i)).val=(if (σ i).val+1<n then (σ i).val+1 else 0) at hv1
    rw [h2,hv0] at hv1
    have hi := i.isLt
    split_ifs at hv1 <;> omega
  let eB : Fin (n+1) ≃ Fin n ⊕ Unit := Fintype.equivOfCardEq (by simp)
  let eR : Fin (q*n) ≃ Fin n × Fin q := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let e4 : Fin 4 ↪ Fin n := ⟨Fin.castLE hn,fun i j h=>Fin.ext (congrArg (fun v : Fin n=>v.val) h)⟩
  let eS : Fin (n+4) ≃ Fin n ⊕ Fin 4 := Fintype.equivOfCardEq (by simp)
  have hte : ∀ i, t (e4 i)=(i.val+1 : ℕ) := by intro i; rfl
  obtain ⟨X,s,hg⟩ := exists_expanded_gale1015 (q:=q) hq σ t e4 hte hti htnz hmove hcycle
  let e : Fin (n+4) ↪ Fin (q*n) :=
    ⟨fun j => eR.symm (s (eS j)),fun i j h=>eS.injective (s.injective (eR.symm.injective h))⟩
  let x (p : Fin (q*n)) (i : Fin (q+1)) := X (eR p) i
  let y (p : Fin (q*n)) (k : Fin (n+1)) := ownerY (eR p) (eB k)
  let G : Matrix (Fin 1) (Fin (n+4)) ℂ := fun _ _ => 1
  have hg' : GaleDirect (fun j : Fin n ⊕ Fin 4 => eR.symm (s j))
      (fun (_ : Fin 1) _=>1) x y :=
    gale_relabel (Equiv.refl (Fin (q+1))) eB eR hg
  have hg'' : GaleDirect e G x y := gale_subset2258 hg' eS.toEmbedding
  obtain ⟨w,hw,hle⟩ := period_partition1015 hcap
  exact grid_of_gale_uniform_period2258 (q:=k) (k:=1) (n:=n+4)
    (by omega) w hw hle e x y G hg''
#print axioms grid_general_first_excess_capacity1015
end RectangularH3.GeneralS1
