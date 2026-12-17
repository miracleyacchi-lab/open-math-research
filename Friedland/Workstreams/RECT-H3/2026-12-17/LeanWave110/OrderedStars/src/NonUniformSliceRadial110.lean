import NonUniformSliceLocal110
import PacketTarget
import ThirdCanonicalMatching104

namespace RectangularH3.Boundary
open scoped BigOperators
open Packet Matrix MvPolynomial

noncomputable section

private def sparseAxis110 {c : ℕ} (k : Fin c) : Coords c :=
  fun j => if j=k then 1 else 0

private def liftSparseSlice110 {a b c : ℕ} (k : Fin c) (v : Fin a × Fin b → ℂ) :
    Ambient c a b :=
  fun p => sparseAxis110 k p.1 * v (p.2.1,p.2.2)

private theorem liftSparse_box110 {a b c : ℕ} (k : Fin c) (y : Coords a) (z : Coords b) :
    liftSparseSlice110 k (fun p => y p.1*z p.2)=box (sparseAxis110 k) y z := rfl

private theorem equal_label110 {c : ℕ} {t : Fin c → ℕ} {u v : Σ k, Fin (t k)}
    (h₁ : u.1=v.1) (h₂ : u.2.val=v.2.val) : u=v := by
  rcases u with ⟨i,u⟩
  rcases v with ⟨j,v⟩
  change i=j at h₁
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext h₂)

/-- A nonuniform, multi-donor geometric interface. All requested crosses
have literal provenance in one sending owner group and one destination.
One common polynomial configuration is selected across all slices. -/
theorem grid_of_sparse_nonuniform_slices110 {a b c r : ℕ}
    (t n : Fin c → ℕ) (slot : (Σ k, Fin (t k)) ↪ Fin r)
    (source : ∀ k, Fin (n k) ↪ (Σ i, Fin (t i)))
    (dest : Fin c → Fin c)
    (S₀ : ∀ k, Finset (Fin (n k) × Fin (n k)))
    (hoff : ∀ k p, (source k p).1 ≠ k)
    (hgo : ∀ k p, dest (source k p).1 = k)
    (hsame : ∀ k (q : S₀ k), (source k q.val.1).1=(source k q.val.2).1)
    (ha : ∀ k, t k+n k≤a) (hb : ∀ k,t k+n k≤b)
    (hN : ∀ k, (a-t k)*(b-t k)-(S₀ k).card≤r-(t k+n k)) :
    GridSpan a b c r := by
  classical
  let own (k : Fin c) : Fin (t k) ↪ Fin r :=
    ⟨fun p => slot ⟨k,p⟩,fun p q h => eq_of_heq (Sigma.mk.inj_iff.mp (slot.injective h)).2⟩
  let donor (k : Fin c) : Fin (n k) ↪ Fin r := (source k).trans slot
  have hdv (k : Fin c) (p : Fin (n k)) : donor k p = slot (source k p) := rfl
  have hdisj (k : Fin c) (p : Fin (t k)) (q : Fin (n k)) : own k p ≠ donor k q := by
    intro h
    exact hoff k q (congrArg Sigma.fst (slot.injective h)).symm
  obtain ⟨data,hdata⟩ := shared_sparse_slices110 t n own donor S₀ hdisj ha hb hN
  let x : ListOf r c := Function.extend slot (fun u => sparseAxis110 u.1) 0
  let V : ListOf r c := Function.extend slot
    (fun u => (u.2.val : ℂ) • sparseAxis110 (dest u.1)) 0
  let y : ListOf r a := fun p i => data (p,.inl i)
  let z : ListOf r b := fun p j => data (p,.inr j)
  let S := radial x y z V
  have hx (k : Fin c) (p : Fin (t k)) : x (own k p)=sparseAxis110 k :=
    slot.injective.extend_apply _ _ ⟨k,p⟩
  have hxD (k : Fin c) (p : Fin (n k)) : x (donor k p)=sparseAxis110 (source k p).1 :=
    slot.injective.extend_apply _ _ _
  have hvD (k : Fin c) (p : Fin (n k)) : V (donor k p)=((source k p).2.val : ℂ) • sparseAxis110 k := by
    have hv := slot.injective.extend_apply (fun u : Σ i, Fin (t i) =>
      (u.2.val : ℂ) • sparseAxis110 (dest u.1)) (0 : ListOf r c) (source k p)
    rw [hgo] at hv
    exact hv
  have hcross (k : Fin c) (q : S₀ k) :
      box (sparseAxis110 k) (y (donor k q.val.1)) (z (donor k q.val.2)) ∈ S := by
    let p := q.val.1
    let j := q.val.2
    change box (sparseAxis110 k) (y (donor k p)) (z (donor k j)) ∈ S
    by_cases h : p=j
    · rw [h]
      exact base_le_radial x y z V (first_mem x y z (donor k j) (sparseAxis110 k))
    · have hs : (source k p).1=(source k j).1 := hsame k q
      have hv : (source k p).2.val ≠ (source k j).2.val := by
        intro ht
        apply h
        apply (source k).injective
        exact equal_label110 hs ht
      have hdiff : ((source k p).2.val : ℂ)-((source k j).2.val : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun hh => hv (Nat.cast_injective hh))
      have hrow := crossed_in_radial x y z V (donor k j) (donor k p)
        ((hxD k p).trans ((congrArg sparseAxis110 hs).trans (hxD k j).symm))
      change box (V (donor k p)-V (donor k j)) (y (donor k p)) (z (donor k j)) ∈ S at hrow
      rw [hvD,hvD,←sub_smul,box_smul] at hrow
      simpa only [inv_smul_smul₀ hdiff] using
        S.smul_mem (((source k p).2.val : ℂ)-((source k j).2.val : ℂ))⁻¹ hrow
  let A (k : Fin c) := (sparseSliceMatrix110 (a:=a) (b:=b) (own k) (donor k) (S₀ k)).map (eval data)
  have hcol (k : Fin c) (u : SparseSliceCol110 a b r (t k) (S₀ k)) :
      liftSparseSlice110 k (fun p => A k p u) ∈ S := by
    rcases u with (⟨d,u|u⟩|p) | q
    · have hm := base_le_radial x y z V (middle_mem x y z (own k d) (sparseAxis110 u))
      rw [hx] at hm
      convert hm using 1
      funext p
      simp only [A,sparseSliceMatrix110,sliceMatrix,Matrix.map_apply,liftSparseSlice110,
        apply_ite,eval_X,map_zero,box,sparseAxis110,z]
      split <;> simp [*]
    · have hm := base_le_radial x y z V (last_mem x y z (own k d) (sparseAxis110 u))
      rw [hx] at hm
      convert hm using 1
      funext p
      simp only [A,sparseSliceMatrix110,sliceMatrix,Matrix.map_apply,liftSparseSlice110,
        apply_ite,eval_X,map_zero,box,sparseAxis110,y]
      split <;> simp [*]
    · simpa only [A,sparseSliceMatrix110,sliceMatrix,Matrix.map_apply,map_mul,eval_X,
        ←liftSparse_box110,y,z] using
        base_le_radial x y z V (first_mem x y z p (sparseAxis110 k))
    · simpa only [A,sparseSliceMatrix110,Matrix.map_apply,map_mul,eval_X,
        ←liftSparse_box110,y,z] using hcross k q
  have hs (k : Fin c) (v : Fin a × Fin b → ℂ) : liftSparseSlice110 k v ∈ S := by
    obtain ⟨w,rfl⟩ := hdata k v
    have he : liftSparseSlice110 k ((A k).mulVec w) =
        ∑ j, w j • liftSparseSlice110 k (fun p => A k p j) := by
      funext p
      simp only [liftSparseSlice110,Matrix.mulVec_apply_eq_sum,Finset.mul_sum,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    exact S.sum_mem fun j _ => S.smul_mem _ (hcol _ _)
  have hS : S=⊤ := by
    apply top_unique
    intro T _
    have he : T=∑ k : Fin c, liftSparseSlice110 k (fun p => T (k,p.1,p.2)) := by
      funext p
      simp [liftSparseSlice110,sparseAxis110,Finset.sum_apply,ite_mul]
    rw [he]
    exact S.sum_mem fun k _ => hs k _
  obtain ⟨δ,_,hδ⟩ := exists_top hS
  exact EarlyTransport46.grid_rotate_matching104 (grid_of_complex (complex_of_top _ y z hδ))

end

#print axioms grid_of_sparse_nonuniform_slices110
end RectangularH3.Boundary
