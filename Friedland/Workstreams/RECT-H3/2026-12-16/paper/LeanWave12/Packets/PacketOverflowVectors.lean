import PacketOverflowChart
import PacketFilledSection
set_option linter.unusedSimpArgs false
namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {n k l m f : ℕ}
theorem exterior_vectors (C : Fin f → Fin k → Fin m → ℂ)
    (u : Fin f → Fin k → ℂ) (v : Fin f → Fin m)
    (h : Function.Surjective (Matrix.of (fun i j => ∑ z, C i z (v j) * u j z)).mulVec)
    (hn : k*l+f≤n) :
    Chart (fun p : Raw n k l m → ℂ => Function.Surjective ((tests C).map (eval p)).mulVec) := by
  classical
  let I := (Fin k × Fin l) ⊕ Fin f
  let E : I ↪ Fin n :=
    (Fintype.equivFinOfCardEq (show Fintype.card I = k*l+f by simp [I])).toEmbedding.trans
       (Fin.castLEEmb hn)
  let mid : I → Fin k → ℂ := Sum.elim (fun (ij : Fin k × Fin l) x => if x=ij.1 then 1 else 0) u
  let third : I → Fin l ⊕ Fin m := Sum.elim (fun ij => .inl ij.2) (fun j => .inr (v j))
  let pos (t : Fin n) : Option I := if h : ∃ i, E i=t then some h.choose else none
  have hp (i : I) : pos (E i) = some i := by
    have hi : ∃ j, E j=E i := ⟨i,rfl⟩
    simp only [pos,dif_pos hi,E.injective hi.choose_spec]
  let p (ti : Raw n k l m) : ℂ :=
    match pos ti.1 with
    | none => 0
    | some i => ti.2.elim (mid i) (fun z => if z=third i then 1 else 0)
  apply chart_surjective (tests C) p
  intro T
  obtain ⟨w,hw⟩ := h (fun i => T (.inr i))
  let q : I → ℂ := Sum.elim (fun i => T (.inl i)) w
  let z (t : Fin n) : ℂ := (pos t).elim 0 q
  refine ⟨z,?_⟩
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  calc
    (∑ t : Fin n, ((tests C).map (eval p)) i t * z t) =
        ∑ j : I, ((tests C).map (eval p)) i (E j) * q j := by
      have hz (j : I) : z (E j) = q j := by simp [z,hp]
      simp_rw [← hz]
      rw [← Finset.sum_map (e := E) (f := fun t => ((tests C).map (eval p)) i t * z t)]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      have ht' : ¬ ∃ j, E j=t := by simpa using ht
      simp [z,pos,ht']
    _ = T i := by
      rcases i with ⟨i₁,i₂⟩|i
      · rw [Fintype.sum_sum_type]
        simp only [Matrix.map_apply,tests,map_mul,eval_X,p,hp,mid,third,Sum.elim_inl,
          Sum.elim_inr,q, Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq, false_or,or_false,
          mul_ite,mul_one,mul_zero,ite_mul,one_mul,zero_mul,Finset.sum_const_zero,add_zero]
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_ite_eq]
      · rw [Fintype.sum_sum_type]
        simp only [Matrix.map_apply,tests,map_sum,map_mul,eval_C,eval_X,p,hp,mid,third,Sum.elim_inl,
          Sum.elim_inr,q, Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq, false_or,or_false,
          mul_ite,mul_one,mul_zero,ite_mul,one_mul,zero_mul,Finset.sum_const_zero,zero_add]
        have hh := congrFun hw i
        rw [Matrix.mulVec_apply_eq_sum] at hh
        simpa [Finset.sum_ite_eq,Matrix.of_apply,mul_comm,mul_assoc,mul_left_comm] using hh
#print axioms exterior_vectors
end
end RectangularH3.Packet.Overflow
