import ThirdG9PureSingletonConormal1057
import Mathlib.LinearAlgebra.Matrix.Rank
import ThirdG7AllBlockRosters2258

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- Actual unbridged special receiver: canonical owner heads and the
retained ordered labels are assigned coordinates in the same old
mark array. A pure tail witness is read on literal old columns. -/
theorem g9_pure_singleton_tail_hlocal1057
    {a b c R z s A B : ℕ} {E U C : Type*} [Fintype U]
    (σ : Fin z ⊕ Fin A ≃ Fin a) (τ : Fin z ⊕ Fin B ≃ Fin b)
    (tag : Fin z ⊕ Fin s ≃ Fin R)
    (P : Fin c) (own : Fin R → Fin c) (extra : Fin R → Fin c → ℂ)
    (l k : E → Fin R) (rev : E → Bool) (cols : U → G9Col0412 a b c R E)
    (part : ℕ → C) (sel : ℕ → Prop) (X : Fin s → Fin A → ℂ) (Y : Fin s → Fin B → ℂ)
    (hOwn : ∀ o, own (tag (.inl o))=P)
    (hFirst : ∀ o j, ∃ u, cols u=.inl (tag (.inl o),.inl j))
    (hSecond : ∀ o j, ∃ u, cols u=.inl (tag (.inl o),.inr (.inl j)))
    (hRadial : ∀ i, ∃ u, cols u=.inl (tag (.inr i),.inr (.inr P)))
    (hEdges : ∀ i j : Fin s, i<j → sel i.val → part i.val=part j.val →
      (∃ e u, cols u=.inr e ∧ extra (l e) P=1 ∧
        (if rev e then (k e,l e) else (l e,k e))=(tag (.inr i),tag (.inr j))) ∧
      (∃ e u, cols u=.inr e ∧ extra (l e) P=1 ∧
        (if rev e then (k e,l e) else (l e,k e))=(tag (.inr j),tag (.inr i))))
    (hTail : ∀ M : Matrix (Fin A) (Fin B) ℂ,
      G7OriginalDiagonal M X Y → G7OriginalBlockStar M part sel X Y → M=0) :
    ∃ p : G9SameOriginalRaw0412 a b R → ℂ,
      Function.Surjective ((g9OriginalRawBlock0453 own extra l k rev {P} cols).map (eval p)).mulVec := by
  classical
  let x : Fin R → Fin a → ℂ := fun i j =>
    match tag.symm i, σ.symm j with
    | .inl o,.inl k' => if k'=o then 1 else 0
    | .inr v,.inr k' => X v k'
    | _,_ => 0
  let y : Fin R → Fin b → ℂ := fun i j =>
    match tag.symm i, τ.symm j with
    | .inl o,.inl k' => if k'=o then 1 else 0
    | .inr v,.inr k' => Y v k'
    | _,_ => 0
  let p : G9SameOriginalRaw0412 a b R → ℂ :=
    Sum.elim (fun q => x q.1 q.2) (fun q => y q.1 q.2)
  let T := (g9OriginalRawBlock0453 own extra l k rev {P} cols).map (eval p)
  have hx (o : Fin z) : x (tag (.inl o))=Pi.single (σ (.inl o)) 1 := by
    funext i
    obtain ⟨i,rfl⟩ := σ.surjective i
    cases i <;> simp [x,Pi.single_apply,eq_comm]
  have hy (o : Fin z) : y (tag (.inl o))=Pi.single (τ (.inl o)) 1 := by
    funext i
    obtain ⟨i,rfl⟩ := τ.surjective i
    cases i <;> simp [y,Pi.single_apply,eq_comm]
  let W := G9BlockRow0412 (a:=a) (b:=b) {P}
  have hk (w : W → ℂ) (hw : Tᵀ.mulVec w=0) : w=0 := by
    let M : Matrix (Fin a) (Fin b) ℂ := fun i j => w ⟨(i,j,P),Finset.mem_singleton_self P⟩
    let M₀ : Matrix (Fin A) (Fin B) ℂ := fun i j => M (σ (.inr i)) (τ (.inr j))
    obtain ⟨hR,hE,hL,hH⟩ := g9_pure_singleton_conormal_equations1057
      P own extra l k rev cols p w hw
    have hDot (u v : Fin s) : dotProduct (x (tag (.inr u))) (M.mulVec (y (tag (.inr v)))) =
        dotProduct (X u) (M₀.mulVec (Y v)) := by
      simp only [dotProduct,Matrix.mulVec]
      rw [← Equiv.sum_comp σ,Fintype.sum_sum_type]
      simp only [x,Equiv.symm_apply_apply,zero_mul,Finset.sum_const_zero,zero_add]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [← Equiv.sum_comp τ,Fintype.sum_sum_type]
      simp [y,M₀]
    have hRadialZero (i : Fin s) : dotProduct (X i) (M₀.mulVec (Y i))=0 := by
      obtain ⟨u,hu⟩ := hRadial i
      have h : dotProduct (x (tag (.inr i))) (M.mulVec (y (tag (.inr i))))=0 := hR _ u hu
      rwa [hDot] at h
    have hPickZero (i j : Fin s) (e : E) (u : U) (hu : cols u=.inr e) (he : extra (l e) P=1)
        (hij : (if rev e then (k e,l e) else (l e,k e))=(tag (.inr i),tag (.inr j))) :
        dotProduct (X i) (M₀.mulVec (Y j))=0 := by
      have h : (if rev e then dotProduct (x (k e)) (M.mulVec (y (l e)))
        else dotProduct (x (l e)) (M.mulVec (y (k e))))=0 := hE e u hu he
      cases hv : rev e
      · simp only [hv,Bool.false_eq_true,if_false,Prod.mk.injEq] at hij h
        rwa [hij.1,hij.2,hDot] at h
      · simp only [hv,if_true,Prod.mk.injEq] at hij h
        rwa [hij.1,hij.2,hDot] at h
    have hD : G7OriginalDiagonal M₀ X Y := hRadialZero
    have hS : G7OriginalBlockStar M₀ part sel X Y := by
      intro i j hij hs hc
      obtain ⟨⟨e,u,hu,he,hij⟩,⟨f,v,hv,hf,hji⟩⟩ := hEdges i j hij hs hc
      exact ⟨hPickZero i j e u hu he hij,hPickZero j i f v hv hf hji⟩
    have hM : M₀=0 := hTail M₀ hD hS
    funext u
    obtain ⟨⟨i,j,k'⟩,hu⟩ := u
    have he : k'=P := Finset.mem_singleton.mp hu
    subst k'
    change M i j=0
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := τ.surjective j
    rcases i with i|i
    · obtain ⟨u,hu⟩ := hSecond i (τ j)
      exact hH _ _ _ u (hOwn i) (hx i) hu
    · rcases j with j|j
      · obtain ⟨u,hu⟩ := hFirst j (σ (.inr i))
        exact hL _ _ _ u (hOwn j) (hy j) hu
      · exact congrFun (congrFun hM i) j
  have hi : Function.Injective Tᵀ.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact hk w hw
  have hr : T.rank = Fintype.card W := by
    rw [←Matrix.rank_transpose T,show Tᵀ.rank = Module.finrank ℂ ↥(LinearMap.range Tᵀ.mulVecLin) from rfl,
      LinearMap.finrank_range_of_inj hi]
    exact Module.finrank_fintype_fun_eq_card (η:=W) ℂ
  have hT : LinearMap.range T.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq
    (show T.rank = Module.finrank ℂ (W → ℂ) by
      rw [hr]
      exact (Module.finrank_fintype_fun_eq_card (η:=W) ℂ).symm)
  exact ⟨p,LinearMap.range_eq_top.mp hT⟩

end
end RectangularH3.ThirdG9
