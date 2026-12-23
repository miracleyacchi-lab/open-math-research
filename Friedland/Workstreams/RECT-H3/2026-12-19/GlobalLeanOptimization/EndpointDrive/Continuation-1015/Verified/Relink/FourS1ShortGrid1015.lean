import FourS1Expanded1015
import GaleUniformPeriod2258
import Mathlib.Logic.Equiv.Fin.Rotate

namespace RectangularH3.Four.S1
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
theorem grid_four_first_excess_short_family1015 {n : ℕ} (hn : 4≤n) (hhi : n≤8) :
    GridSpan 4 (n+1) (3*n-2) (3*n) := by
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
  let eR : Fin (3*n) ≃ Fin n × Fin 3 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let e4 : Fin 4 ↪ Fin n := ⟨Fin.castLE hn,fun i j h=>Fin.ext (congrArg (fun v : Fin n=>v.val) h)⟩
  let eS : Fin (n+4) ≃ Fin n ⊕ Fin 4 := Fintype.equivOfCardEq (by simp)
  let e : Fin (n+4) ↪ Fin (3*n) :=
    ⟨fun j => eR.symm (expandedLabel e4 (eS j)),
      fun i j h => eS.injective ((expandedLabel e4).injective (eR.symm.injective h))⟩
  let x (p : Fin (3*n)) (i : Fin 4) := pairX σ t (eR p) i
  let y (p : Fin (3*n)) (k : Fin (n+1)) := pairY (eR p) (eB k)
  let G : Matrix (Fin 1) (Fin (n+4)) ℂ := fun _ _ => 1
  have hte : ∀ i, t (e4 i)=(i.val+1 : ℕ) := by intro i; rfl
  have hg := selected_expanded_gale1015 σ t e4 hte hti htnz hmove hcycle
  have hg' : GaleDirect (fun j : Fin n ⊕ Fin 4 => eR.symm (expandedLabel e4 j))
      (fun (_ : Fin 1) _=>1) x y :=
    gale_relabel (Equiv.refl (Fin 4)) eB eR hg
  have hg'' : GaleDirect e G x y := by
    -- Relabel selected labels using the existing exact subset transport.
    exact gale_subset2258 hg' eS.toEmbedding
  let w : Fin 2→ℕ := ![n+4,2*n-4]
  refine grid_of_gale_uniform_period2258 (q:=2) (k:=1) (n:=n+4)
    (by omega) w ?_ ?_ e x y G hg''
  · simp [w,Fin.sum_univ_two]
    omega
  · intro i
    fin_cases i <;> simp [w]
    omega

#print axioms grid_four_first_excess_short_family1015
end RectangularH3.Four.S1
