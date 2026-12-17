import NonUniformSliceLayout110
import PacketDifference
import PacketTarget
import ThirdCanonicalMatching104

namespace RectangularH3.Boundary
open scoped BigOperators
open Packet Matrix MvPolynomial Filter Topology

noncomputable section

private def starAxis110 {c : ℕ} (k : Fin c) : Coords c :=
  fun j => if j=k then 1 else 0

private def liftStarSlice110 {a b c : ℕ} (k : Fin c) (v : Fin a × Fin b → ℂ) :
    Ambient c a b :=
  fun p => starAxis110 k p.1 * v (p.2.1,p.2.2)

private theorem liftStar_box110 {a b c : ℕ} (k : Fin c) (y : Coords a) (z : Coords b) :
    liftStarSlice110 k (fun p => y p.1*z p.2)=box (starAxis110 k) y z := rfl

/-- Ordered stars over nonuniform owners. A donor label can participate
in different receivers' selected pairs. The earliest label of each pair,
not the whole source group, specifies the receiver. The row/column marks
can also repeat, provided the selected cell positions are injective. -/
theorem grid_of_ordered_star_slices110 {a b c r : ℕ}
    (t n : Fin c → ℕ) (slot : (Σ k, Fin (t k)) ↪ Fin r)
    (source : ∀ k, Fin (n k) ↪ (Σ i, Fin (t i)))
    (dest : Fin r → Fin c) (order : Fin r → ℕ) (hord : Function.Injective order)
    (S₀ : ∀ k, Finset (Fin (n k) × Fin (n k)))
    (α : ∀ k, Fin (n k) → Fin (a-t k)) (β : ∀ k, Fin (n k) → Fin (b-t k))
    (hinj : ∀ k, Function.Injective (fun q : S₀ k => (α k q.val.1,β k q.val.2)))
    (hoff : ∀ k p, (source k p).1 ≠ k)
    (hsame : ∀ k (q : S₀ k), (source k q.val.1).1=(source k q.val.2).1)
    (hgo : ∀ k (q : S₀ k), q.val.1≠q.val.2 →
      let p := slot (source k q.val.1)
      let j := slot (source k q.val.2)
      dest (if order p < order j then p else j)=k)
    (ha : ∀ k, t k≤a) (hb : ∀ k,t k≤b)
    (hN : ∀ k, (a-t k)*(b-t k)-(S₀ k).card≤r-(t k+n k)) :
    GridSpan a b c r := by
  classical
  let own (k : Fin c) : Fin (t k) ↪ Fin r :=
    ⟨fun p => slot ⟨k,p⟩,fun p q h => eq_of_heq (Sigma.mk.inj_iff.mp (slot.injective h)).2⟩
  let donor (k : Fin c) : Fin (n k) ↪ Fin r := (source k).trans slot
  have hdisj (k : Fin c) (p : Fin (t k)) (q : Fin (n k)) : own k p ≠ donor k q := by
    intro h
    exact hoff k q (congrArg Sigma.fst (slot.injective h)).symm
  obtain ⟨data,hdata⟩ := shared_sparse_layout110 t n own donor S₀ α β hinj hdisj ha hb hN
  let x : ListOf r c := Function.extend slot (fun u => starAxis110 u.1) 0
  let V (ρ : ℂ) : ListOf r c := fun i => ρ^(order i) • starAxis110 (dest i)
  let y : ListOf r a := fun p i => data (p,.inl i)
  let z : ListOf r b := fun p j => data (p,.inr j)
  let S := limitRows (fun ρ => radial x y z (V ρ))
  have hbase : tangentRows x y z ≤ S := fun w hw =>
    ⟨fun _ => w,tendsto_const_nhds,Eventually.of_forall fun ρ =>
      base_le_radial x y z (V ρ) hw⟩
  have hx (k : Fin c) (p : Fin (t k)) : x (own k p)=starAxis110 k :=
    slot.injective.extend_apply _ _ ⟨k,p⟩
  have hxD (k : Fin c) (p : Fin (n k)) : x (donor k p)=starAxis110 (source k p).1 :=
    slot.injective.extend_apply _ _ _
  have hcross (k : Fin c) (q : S₀ k) :
      box (starAxis110 k) (y (donor k q.val.1)) (z (donor k q.val.2)) ∈ S := by
    by_cases hz : q.val.1=q.val.2
    · rw [hz]
      exact hbase (first_mem x y z (donor k q.val.2) (starAxis110 k))
    let p := donor k q.val.1
    let j := donor k q.val.2
    have hc : x p=x j := (hxD k q.val.1).trans
      ((congrArg starAxis110 (hsame k q)).trans (hxD k q.val.2).symm)
    have hn : order p ≠ order j := hord.ne ((donor k).injective.ne hz)
    have hT := hgo k q hz
    change dest (if order p<order j then p else j)=k at hT
    let E := box (starAxis110 (dest p)) (y p) (z j)
    let G := box (starAxis110 (dest j)) (y p) (z j)
    have ht : Tendsto (secant (order j) (order p) G E)
          (𝓝[≠] 0) (𝓝 (box (starAxis110 k) (y p) (z j))) := by
      rcases lt_or_gt_of_ne hn with hh|hh
      · rw [if_pos hh] at hT
        have hr : E=box (starAxis110 k) (y p) (z j) := by simp only [E,hT]
        rw [←hr]
        exact (secant_left hh E G).congr' (Eventually.of_forall fun ρ =>
          secant_swap (order p) (order j) E G ρ)
      · rw [if_neg hh.not_gt] at hT
        have hr : G=box (starAxis110 k) (y p) (z j) := by simp only [G,hT]
        rw [←hr]
        exact secant_left hh G E
    refine ⟨_,ht,Eventually.of_forall fun ρ => ?_⟩
    have hrow := crossed_in_radial x y z (V ρ) j p hc
    change box (V ρ p-V ρ j) (y p) (z j) ∈ radial x y z (V ρ) at hrow
    rw [box_sub] at hrow
    simp only [V,box_smul] at hrow
    exact (radial x y z (V ρ)).smul_mem _ hrow
  let A (k : Fin c) := (sparseSliceMatrix110 (a:=a) (b:=b) (own k) (donor k) (S₀ k)).map (eval data)
  have hcol (k : Fin c) (u : SparseSliceCol110 a b r (t k) (S₀ k)) :
      liftStarSlice110 k (fun p => A k p u) ∈ S := by
    rcases u with (⟨d,u|u⟩|p) | q
    · have hm := hbase (middle_mem x y z (own k d) (starAxis110 u))
      rw [hx] at hm
      convert hm using 1
      funext p
      simp only [A,sparseSliceMatrix110,sliceMatrix,Matrix.map_apply,liftStarSlice110,
        apply_ite,eval_X,map_zero,box,starAxis110,z]
      split <;> simp [*]
    · have hm := hbase (last_mem x y z (own k d) (starAxis110 u))
      rw [hx] at hm
      convert hm using 1
      funext p
      simp only [A,sparseSliceMatrix110,sliceMatrix,Matrix.map_apply,liftStarSlice110,
        apply_ite,eval_X,map_zero,box,starAxis110,y]
      split <;> simp [*]
    · simpa only [A,sparseSliceMatrix110,sliceMatrix,Matrix.map_apply,map_mul,eval_X,
        ←liftStar_box110,y,z] using
        hbase (first_mem x y z p (starAxis110 k))
    · simpa only [A,sparseSliceMatrix110,Matrix.map_apply,map_mul,eval_X,
        ←liftStar_box110,y,z] using hcross k q
  have hs (k : Fin c) (v : Fin a × Fin b → ℂ) : liftStarSlice110 k v ∈ S := by
    obtain ⟨w,rfl⟩ := hdata k v
    have he : liftStarSlice110 k ((A k).mulVec w) =
        ∑ j, w j • liftStarSlice110 k (fun p => A k p j) := by
      funext p
      simp only [liftStarSlice110,Matrix.mulVec_apply_eq_sum,Finset.mul_sum,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    exact S.sum_mem fun j _ => S.smul_mem _ (hcol _ _)
  have hS : S=⊤ := by
    apply top_unique
    intro T _
    have he : T=∑ k : Fin c, liftStarSlice110 k (fun p => T (k,p.1,p.2)) := by
      funext p
      simp [liftStarSlice110,starAxis110,Finset.sum_apply,ite_mul]
    rw [he]
    exact S.sum_mem fun k _ => hs k _
  obtain ⟨ρ,_,hρ⟩ := exists_top hS
  obtain ⟨δ,_,hδ⟩ := exists_top hρ
  exact EarlyTransport46.grid_rotate_matching104 (grid_of_complex (complex_of_top _ y z hδ))

end

#print axioms grid_of_ordered_star_slices110
end RectangularH3.Boundary
