import U2SignedSlots
namespace RectangularH3.U2Jan.Interpolate
open Module Submodule Matrix Finset RectangularH3.DuetU2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 27000
variable {I H K : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {a b c r m k l : ℕ} {blk : I → Fin a} {nxt A B : Fin a → Fin a} {tag : I → Fin 3}
    {pt p q : K → I} {toG : K → Fin a}
variable {s : Shape H blk nxt A B tag pt p q toG} {w : Scheme s}
    (d : Slots w) (g : Fin a)

/-- Relation coefficients at the target are free except for a minor
    normalized to the identity. No coordinates inside the receiver are
    required when solving the relation equations. -/
theorem inverse_away (L : Matrix H I ℂ)
    (matchOff : ∀ h i, blk i≠w.target h → L h i=w.mark h i)
    (pivot : ∀ h j, L h (d.dest j) = if h=j then -1 else 0)
    (cross : ∀ h, d.src h ≠ w.target h) :
    Fits s L 1 ∧ ∃ W : Matrix I H ℂ, L*W=1 ∧ ∀ i, blk i=g → ∀ h, W i h=0 := by
  have fits : Fits s L 1 := by
    have atRow (h : H) (b' : Fin a) (t : I → ℂ) (he : w.target h=b' ∧ w.mark h=t)
        (i : I) (ne : blk i≠b') : L h i=1*t i := by
      rw [matchOff h i (by rw [he.1];exact ne),he.2,one_mul]
    exact ⟨fun q' => atRow _ _ _ (w.plus q'),fun j t b' ne e => atRow _ _ _ (w.minus j t b' ne e)⟩
  let U : Matrix I H ℂ := Matrix.of fun i h => if d.dest h=i then -1 else 0
  let V : Matrix I H ℂ := Matrix.of fun i h => if d.src h=g then 0 else d.dual h i
  have rightU : L*U=1 := by
    ext h j
    simp [Matrix.mul_apply,U,mul_ite,pivot,Matrix.one_apply]
    split <;> simp
  have vanish (i : I) (hi : blk i=g) (j : H) : V i j = 0 := by
    by_cases hj : d.src j=g
    · simp [V,hj]
    simp [V,hj,d.support j i (fun e => hj (e.symm.trans hi))]
  have loc (h : H) (hh : w.target h=g) (j : H) : (L*V) h j=(1:Matrix H H ℂ) h j := by
    rw [Matrix.mul_apply,Matrix.one_apply]
    by_cases hj : d.src j=g
    · have ne : h≠j := fun e => cross j (hj.trans (e ▸ hh.symm))
      simp [V,hj,ne]
    rw [←d.pair]
    apply sum_congr rfl
    intro i _
    by_cases hi : blk i=w.target h
    · have z := vanish i (hi.trans hh) j
      have z' := d.support j i (fun e => hj (e.symm.trans (hi.trans hh)))
      rw [z,z',mul_zero,mul_zero]
    simp [matchOff h i hi,V,hj]
  refine ⟨fits,V+U*(1-L*V),?_,?_⟩
  · rw [Matrix.mul_add,←Matrix.mul_assoc,rightU,Matrix.one_mul,add_sub_cancel]
  intro i hi j
  rw [Matrix.add_apply,vanish _ hi,zero_add,Matrix.mul_apply]
  apply sum_eq_zero
  intro h _
  by_cases e : d.dest h=i
  · have hh := (d.block h).symm.trans ((congrArg blk e).trans hi)
    rw [Matrix.sub_apply,loc h hh,sub_self,mul_zero]
  simp [U,e]

/- A lift of arbitrary prescribed vectors on the receiver through a system
    whose right inverse avoids that receiver. -/
omit [DecidableEq I] in
theorem add_rows (L : Matrix H I ℂ) (W : Matrix I H ℂ)
    (inv : L*W=1) (off : ∀ i, blk i=g → ∀ h, W i h=0)
    (f : Fin m ↪ I) (hf : ∀ j, blk (f j)=g) :
    ∃ P : Matrix I (Fin m) ℂ, L*P=0 ∧ ∀ j, P (f j)=Pi.single j 1 := by
  let X : Matrix I (Fin m) ℂ := Matrix.of (Function.extend f (fun j => Pi.single j 1) 0)
  refine ⟨X-W*(L*X),?_,fun j => ?_⟩
  · rw [Matrix.mul_sub,←Matrix.mul_assoc,inv,Matrix.one_mul,sub_self]
  funext k
  simp [X,Matrix.mul_apply,off _ (hf j),f.injective.extend_apply]

abbrev Aux (m k : ℕ) := (Fin m → ℂ) × (Fin k → ℂ)

omit [DecidableEq I] in
omit [Fintype H] [DecidableEq H] in
theorem mapped_zero (L : Matrix H I ℂ) (P : Matrix I (Fin m) ℂ) (Y : Matrix I (Fin k) ℂ)
    (lp : L*P=0) (ly : L*Y=0) (φ : Aux m k →ₗ[ℂ] (Fin b → ℂ)) :
    L * Matrix.of (fun i => φ (P i,Y i))=0 := by
  ext h j
  have pair : ∑ i, L h i • (P i,Y i) = (0 : Aux m k) := by
    apply Prod.ext
    · funext u
      simpa [Prod.fst_sum,Finset.sum_apply,Matrix.mul_apply] using
        congrArg (fun M : Matrix H (Fin m) ℂ => M h u) lp
    funext u
    simpa [Prod.snd_sum,Finset.sum_apply,Matrix.mul_apply] using
      congrArg (fun M : Matrix H (Fin k) ℂ => M h u) ly
  have vals := congrArg φ pair
  rw [map_sum,map_zero] at vals
  simp only [map_smul] at vals
  simpa [Matrix.mul_apply,Finset.sum_apply] using congrFun vals j

#print axioms inverse_away
#print axioms add_rows
#print axioms mapped_zero
end
end RectangularH3.U2Jan.Interpolate
