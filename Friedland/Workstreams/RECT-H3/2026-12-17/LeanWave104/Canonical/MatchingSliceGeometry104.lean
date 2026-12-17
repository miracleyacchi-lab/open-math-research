import MatchingSliceLocal104
import PacketTarget
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Nat.ModEq

namespace RectangularH3.Boundary
open scoped BigOperators
open Packet Matrix MvPolynomial

noncomputable section

private def axis104 {c : ℕ} (k : Fin c) : Coords c :=
  fun j => if j=k then 1 else 0

private def liftMatchSlice104 {a b c : ℕ} (k : Fin c) (v : Fin a × Fin b → ℂ) :
    Ambient c a b :=
  fun p => axis104 k p.1 * v (p.2.1,p.2.2)

private theorem liftMatch_box104 {a b c : ℕ} (k : Fin c) (y : Coords a) (z : Coords b) :
    liftMatchSlice104 k (fun p => y p.1*z p.2)=box (axis104 k) y z := rfl

/-- Cyclic matching along the first factor, exact case 2 of the paper's
matching degeneration. The surviving crossed rows are literal divided
differences of two genuine tangent arms in a single common family. -/
theorem rectangular_matching_slices104 {a b c r t : ℕ}
    (hc : 2≤c) (ha : 2*t≤a) (hb : 2*t≤b) (hslots : c*t≤r)
    (hN : (a-t)*(b-t)-t*t≤r-2*t) :
    GridSpan c a b r := by
  classical
  let _ : NeZero c := ⟨by omega⟩
  let π := finRotate c
  have hnf (k : Fin c) : π.symm k ≠ k := by
    intro h
    have hh := congrArg π h
    rw [π.apply_symm_apply] at hh
    have hh' : π k=k+1 := finRotate_apply k
    rw [hh'] at hh
    have hi := congrArg Fin.val hh
    rw [Fin.add_def] at hi
    change k.val=(k.val+1%c)%c at hi
    rw [Nat.mod_eq_of_lt (by omega : 1<c)] at hi
    have hm : k.val+0 ≡ k.val+1 [MOD c] := by
      change (k.val+0)%c=(k.val+1)%c
      simpa only [Nat.add_zero,Nat.mod_eq_of_lt k.isLt] using hi
    have hz := Nat.ModEq.add_left_cancel' k.val hm
    change (0:Nat)%c=1%c at hz
    rw [Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1<c)] at hz
    exact (by decide : (0:Nat)≠1) hz
  obtain ⟨slot⟩ : Nonempty ((Fin c × Fin t) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod,Fintype.card_fin] using hslots)
  let own (k : Fin c) : Fin t ↪ Fin r :=
    ⟨fun p => slot (k,p),fun _ _ h => congrArg Prod.snd (slot.injective h)⟩
  let donor (k : Fin c) := own (π.symm k)
  have hdisj (k : Fin c) (p q : Fin t) : own k p ≠ donor k q := by
    intro h
    exact hnf k (congrArg Prod.fst (slot.injective h)).symm
  obtain ⟨data,hdata⟩ := shared_matching_slices104 own donor hdisj ha hb hN
  let x : ListOf r c := Function.extend slot (fun u => axis104 u.1) 0
  let V : ListOf r c :=
    Function.extend slot (fun u => (u.2.val : ℂ) • axis104 (π u.1)) 0
  let y : ListOf r a := fun p i => data (p,.inl i)
  let z : ListOf r b := fun p j => data (p,.inr j)
  let S := radial x y z V
  have hx (k : Fin c) (p : Fin t) : x (own k p)=axis104 k :=
    slot.injective.extend_apply _ _ (k,p)
  have hv (k : Fin c) (p : Fin t) :
      V (own k p)=(p.val : ℂ) • axis104 (π k) :=
    slot.injective.extend_apply _ _ (k,p)
  have hcross (k : Fin c) (p q : Fin t) :
      box (axis104 k) (y (donor k p)) (z (donor k q)) ∈ S := by
    by_cases h : p=q
    · subst q
      exact base_le_radial x y z V (first_mem x y z (donor k p) (axis104 k))
    · have hdiff : (p.val : ℂ)-(q.val : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun hh => h (Fin.ext (Nat.cast_injective hh)))
      have hrow := crossed_in_radial x y z V (donor k q) (donor k p)
        ((hx (π.symm k) p).trans (hx (π.symm k) q).symm)
      change box (V (own (π.symm k) p)-V (own (π.symm k) q))
        (y (donor k p)) (z (donor k q)) ∈ S at hrow
      rw [hv,hv,π.apply_symm_apply,←sub_smul,box_smul] at hrow
      simpa only [inv_smul_smul₀ hdiff] using S.smul_mem ((p.val:ℂ)-(q.val:ℂ))⁻¹ hrow
  let A (k : Fin c) := (matchSliceMatrix104 (own k) (donor k)).map (eval data)
  have hcol (k : Fin c) (u : MatchSliceCol104 a b r t) :
      liftMatchSlice104 k (fun p => A k p u) ∈ S := by
    rcases u with (⟨d,u|u⟩|p) | ⟨p,q⟩
    · have hm := base_le_radial x y z V (middle_mem x y z (own k d) (axis104 u))
      rw [hx] at hm
      convert hm using 1
      funext p
      simp only [A,matchSliceMatrix104,sliceMatrix,Matrix.map_apply,liftMatchSlice104,
        apply_ite,eval_X,map_zero,box,axis104,z]
      split <;> simp [*]
    · have hm := base_le_radial x y z V (last_mem x y z (own k d) (axis104 u))
      rw [hx] at hm
      convert hm using 1
      funext p
      simp only [A,matchSliceMatrix104,sliceMatrix,Matrix.map_apply,liftMatchSlice104,
        apply_ite,eval_X,map_zero,box,axis104,y]
      split <;> simp [*]
    · simpa only [A,matchSliceMatrix104,sliceMatrix,Matrix.map_apply,map_mul,eval_X,
        ←liftMatch_box104,y,z] using
        base_le_radial x y z V (first_mem x y z p (axis104 k))
    · simpa only [A,matchSliceMatrix104,Matrix.map_apply,map_mul,eval_X,
        ←liftMatch_box104,y,z] using hcross k p q
  have hs (k : Fin c) (v : Fin a × Fin b → ℂ) : liftMatchSlice104 k v ∈ S := by
    obtain ⟨w,rfl⟩ := hdata k v
    have he : liftMatchSlice104 k ((A k).mulVec w) =
        ∑ j, w j • liftMatchSlice104 k (fun p => A k p j) := by
      funext p
      simp only [liftMatchSlice104,Matrix.mulVec_apply_eq_sum,Finset.mul_sum,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    exact S.sum_mem fun j _ => S.smul_mem _ (hcol _ _)
  have hS : S=⊤ := by
    apply top_unique
    intro T _
    have he : T=∑ k : Fin c, liftMatchSlice104 k (fun p => T (k,p.1,p.2)) := by
      funext p
      simp [liftMatchSlice104,axis104,Finset.sum_apply,ite_mul]
    rw [he]
    exact S.sum_mem fun k _ => hs k _
  obtain ⟨δ,_,hδ⟩ := exists_top hS
  exact grid_of_complex (complex_of_top _ y z hδ)

end

#print axioms rectangular_matching_slices104
end RectangularH3.Boundary
