import ThirdG9OriginalRawBlocksSplit0453

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- The actual unaugmented singleton transpose kernel, evaluated on the
literal radial and pick columns. No rank estimate or auxiliary bridge
coefficient is involved. The head formulas are the original two arms. -/
theorem g9_pure_singleton_conormal_equations1057
    {a b c R : ℕ} {E U : Type*} [Fintype U]
    (P : Fin c) (own : Fin R → Fin c) (extra : Fin R → Fin c → ℂ)
    (l k : E → Fin R) (rev : E → Bool) (sel : U → G9Col0412 a b c R E)
    (p : G9SameOriginalRaw0412 a b R → ℂ)
    (w : G9BlockRow0412 (a:=a) (b:=b) {P} → ℂ)
    (hw : ((g9OriginalRawBlock0453 own extra l k rev {P} sel).map (eval p))ᵀ.mulVec w=0) :
    let x := fun i j => p (.inl (i,j))
    let y := fun i j => p (.inr (i,j))
    let M : Matrix (Fin a) (Fin b) ℂ :=
      fun j k' => w ⟨(j,k',P),Finset.mem_singleton_self P⟩
    (∀ i u, sel u=.inl (i,.inr (.inr P)) → dotProduct (x i) (M.mulVec (y i))=0) ∧
    (∀ e u, sel u=.inr e → extra (l e) P=1 →
      (if rev e then dotProduct (x (k e)) (M.mulVec (y (l e)))
       else dotProduct (x (l e)) (M.mulVec (y (k e))))=0) ∧
    (∀ o i j' u, own o=P → y o=Pi.single j' 1 → sel u=.inl (o,.inl i) → M i j'=0) ∧
    (∀ o i' j u, own o=P → x o=Pi.single i' 1 → sel u=.inl (o,.inr (.inl j)) → M i' j=0) := by
  classical
  dsimp only
  let x (i : Fin R) (j : Fin a) := p (.inl (i,j))
  let y (i : Fin R) (j : Fin b) := p (.inr (i,j))
  let M : Matrix (Fin a) (Fin b) ℂ :=
    fun i j => w ⟨(i,j,P),Finset.mem_singleton_self P⟩
  let W := G9BlockRow0412 (a:=a) (b:=b) {P}
  let e : Fin a × Fin b ≃ W :=
    ⟨fun ij => ⟨(ij.1,ij.2,P),Finset.mem_singleton_self P⟩,
      fun u => (u.val.1,u.val.2.1),fun _ => rfl,fun u =>
        Subtype.ext (Prod.ext rfl (Prod.ext rfl (Finset.mem_singleton.mp u.property).symm))⟩
  have hTest (u : U) :
      (∑ i : Fin a, ∑ j : Fin b,
        g9LiteralBlockCoefficient0412 x y own extra l k rev (i,j,P) (sel u)*M i j)=0 := by
    have h := congrFun hw u
    have h' : (∑ v : W,
        g9LiteralBlockCoefficient0412 x y own extra l k rev v.val (sel u)*w v)=0 := by
      simpa only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,Pi.zero_apply,
        Matrix.map_apply,g9OriginalRawBlock0453,g9_original_raw_literal_eval0412] using h
    have he := Fintype.sum_equiv e
      (fun ij => g9LiteralBlockCoefficient0412 x y own extra l k rev (ij.1,ij.2,P) (sel u)*M ij.1 ij.2)
      (fun v => g9LiteralBlockCoefficient0412 x y own extra l k rev v.val (sel u)*w v)
      (fun _ => rfl)
    rw [Fintype.sum_prod_type] at he
    exact he.trans h'
  have hDot (f : Fin a → ℂ) (g : Fin b → ℂ) :
      dotProduct f (M.mulVec g)=∑ i : Fin a,∑ j : Fin b, f i*g j*M i j := by
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
    congr 1
    funext i
    congr 1
    funext j
    ring
  refine ⟨?_,?_,?_,?_⟩
  · intro i u hu
    have h := hTest u
    rw [hu] at h
    change dotProduct (x i) (M.mulVec (y i))=0
    rw [hDot]
    simpa [g9LiteralBlockCoefficient0412] using h
  · intro s u hu hs
    have h := hTest u
    rw [hu] at h
    change (if rev s then dotProduct (x (k s)) (M.mulVec (y (l s)))
      else dotProduct (x (l s)) (M.mulVec (y (k s))))=0
    cases he : rev s <;> simp [g9LiteralBlockCoefficient0412,he,hs,hDot] at h ⊢ <;> exact h
  · intro o i j u hOwn hY hu
    have h := hTest u
    change y o=Pi.single j 1 at hY
    rw [hu] at h
    change M i j=0
    simpa [g9LiteralBlockCoefficient0412,hOwn,hY,Pi.single_apply,ite_mul,
      Finset.sum_ite_eq,Finset.sum_ite_eq'] using h
  · intro o i j u hOwn hX hu
    have h := hTest u
    change x o=Pi.single i 1 at hX
    rw [hu] at h
    change M i j=0
    rw [Finset.sum_comm] at h
    simpa [g9LiteralBlockCoefficient0412,hOwn,hX,Pi.single_apply,ite_mul,
      Finset.sum_ite_eq,Finset.sum_ite_eq'] using h

end
end RectangularH3.ThirdG9
