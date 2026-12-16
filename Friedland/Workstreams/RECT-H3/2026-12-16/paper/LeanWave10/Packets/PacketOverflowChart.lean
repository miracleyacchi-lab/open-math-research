import PacketCharts
set_option linter.unusedSimpArgs false

/-! Exact exterior chart for FIRST_GAP §1 (4).
Projected middle coordinates and combined ordinary/pivot third coordinates
are the independent variables, not surrogate tangent spaces. -/
namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {n k l m f : ℕ}
abbrev Raw (n k l m : ℕ) := Fin n × (Fin k ⊕ (Fin l ⊕ Fin m))
def tests (C : Fin f → Fin k → Fin m → ℂ) :
    Matrix ((Fin k × Fin l) ⊕ Fin f) (Fin n) (MvPolynomial (Raw n k l m) ℂ) :=
  fun i t => match i with
  | .inl (u,v) => X (t,.inl u) * X (t,.inr (.inl v))
  | .inr i => ∑ u, ∑ v, MvPolynomial.C (C i u v) * (X (t,.inl u) * X (t,.inr (.inr v)))

theorem exterior_chart (C : Fin f → Fin k → Fin m → ℂ)
    (u : Fin f → Fin k) (v : Fin f → Fin m)
    (h : Function.Surjective (Matrix.of (fun i j => C i (u j) (v j))).mulVec)
    (hn : k*l+f≤n) :
    Chart (fun p : Raw n k l m → ℂ => Function.Surjective ((tests C).map (eval p)).mulVec) := by
  classical
  let I := (Fin k × Fin l) ⊕ Fin f
  let E : I ↪ Fin n :=
    (Fintype.equivFinOfCardEq (show Fintype.card I = k*l+f by simp [I])).toEmbedding.trans
       (Fin.castLEEmb hn)
  let mid : I → Fin k := Sum.elim Prod.fst u
  let third : I → Fin l ⊕ Fin m := Sum.elim (fun ij => .inl ij.2) (fun j => .inr (v j))
  let pos (t : Fin n) : Option I := if h : ∃ i, E i=t then some h.choose else none
  have hp (i : I) : pos (E i) = some i := by
    have hi : ∃ j, E j=E i := ⟨i,rfl⟩
    simp only [pos,dif_pos hi,E.injective hi.choose_spec]
  let p (ti : Raw n k l m) : ℂ :=
    match pos ti.1 with
    | none => 0
    | some i => if ti.2 = (Sum.inl (mid i)) ∨ ti.2 = Sum.inr (third i) then 1 else 0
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
        simpa [Finset.sum_ite_eq] using hh
/-- The full chart supplies every extra coefficient vector with exactly
zero component in the ordinary residual block. -/
theorem extra_from_dependencies (C : Fin f → Fin k → Fin m → ℂ)
    (p : Raw n k l m → ℂ)
    (hs : Function.Surjective ((tests C).map (eval p)).mulVec)
    (d : Fin f → ℂ) :
    ∃ q : Fin n → ℂ,
      (∀ i j, ∑ t, p (t,.inl i) * p (t,.inr (.inl j)) * q t = 0) ∧
      (∀ i, ∑ t, (∑ u, ∑ v, C i u v *
        (p (t,.inl u) * p (t,.inr (.inr v)))) * q t = d i) := by
  obtain ⟨q,hq⟩ := hs (Sum.elim (fun _ => 0) d)
  refine ⟨q, ?_, ?_⟩
  · intro i j
    have hh := congrFun hq (.inl (i,j))
    rw [Matrix.mulVec_apply_eq_sum] at hh
    simpa [tests, Matrix.map_apply] using hh
  · intro i
    have hh := congrFun hq (.inr i)
    rw [Matrix.mulVec_apply_eq_sum] at hh
    simpa [tests, Matrix.map_apply, map_sum] using hh

#print axioms exterior_chart
#print axioms extra_from_dependencies
end
end RectangularH3.Packet.Overflow
