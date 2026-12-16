import Pack31
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
variable {I J K : Type} [DecidableEq J] [Fintype K] {t : ℕ}

omit [DecidableEq J] in
theorem four_product (S : Space I J) (x : I → ℂ) (y : J → ℂ)
    {i j k l : Fin t}
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (hi : ten x y (mark i) ∈ S) (hj : ten x y (mark j) ∈ S)
    (hk : ten x y (mark k) ∈ S) (hl : ten x y (mark l) ∈ S)
    (w : Fin 4 → ℂ) : ten x y w ∈ S := by
  obtain ⟨a,b,c,d,rfl⟩ := four_dirs ij ik il jk jl kl w
  convert S.add_mem (S.add_mem (S.add_mem (S.smul_mem a hi) (S.smul_mem b hj))
    (S.smul_mem c hk)) (S.smul_mem d hl) using 1
  funext p
  simp only [ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype K] in
theorem colsum (x : I → ℂ) (j : K → J) (D : Finset K) (w : Fin 4 → ℂ) :
    ten x (∑ i ∈ D, e (j i)) w=∑ i ∈ D, ten x (e (j i)) w := by
  funext p
  simp only [ten,Finset.sum_apply,Finset.mul_sum,Finset.sum_mul]

theorem tags (x : I → ℂ) (j : K → J) (p : K ↪ Bool × Bool)
    (a : Bool ↪ Fin t) (b : Bool × Bool ↪ Fin t)
    (hne : ∀ v z, a v≠b z) :
    Pack 1 (fun S : Space I J =>
      (∀ i, ten x (e (j i)) (mark (a (p i).1)) ∈ S) →
      (∀ i u, ten x (e (j i)) (mark (b ((p i).2,u))) ∈ S) →
      ∀ i w, ten x (e (j i)) w ∈ S) := by
  classical
  refine Pack.one x (∑ i, e (j i)) ?_
  intro S prod A B
  let D := fun v : Bool => Finset.univ.filter (fun i => (p i).2=v)
  let Y := fun v : Bool => ∑ i ∈ D v, e (j i)
  have agg (v w u : Bool) : ten x (Y v) (mark (b (w,u))) ∈ S := by
    unfold Y
    rw [colsum]
    by_cases eq : v=w
    · apply S.sum_mem
      intro i hi
      rw [←eq,←(Finset.mem_filter.mp hi).2]
      exact B i u
    have out : (∑ i ∈ Finset.univ \ D v, ten x (e (j i)) (mark (b (w,u)))) ∈ S := by
      apply S.sum_mem
      intro i hi
      have ne : (p i).2≠v := fun h => (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
      have e : (p i).2=w := by
        revert ne eq
        cases (p i).2 <;> cases v <;> cases w <;> simp
      rw [←e]
      exact B i u
    apply (S.add_mem_iff_left out).mp
    rw [add_comm,Finset.sum_sdiff (Finset.subset_univ _),←colsum]
    exact prod _
  have A' (v) (w : Fin 4 → ℂ) : ten x (Y v) w ∈ S :=
    four_product S x (Y v) (b.injective.ne (by decide)) (b.injective.ne (by decide))
      (b.injective.ne (by decide)) (b.injective.ne (by decide)) (b.injective.ne (by decide))
      (b.injective.ne (by decide)) (agg v false false) (agg v false true)
      (agg v true false) (agg v true true) w
  intro i w
  have both (u : Bool) : ten x (e (j i)) (mark (a u)) ∈ S := by
    by_cases eq : (p i).1=u
    · rw [←eq]; exact A i
    let F := D (p i).2
    have hi : i∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    have out : (∑ k ∈ F.erase i, ten x (e (j k)) (mark (a u))) ∈ S := by
      apply S.sum_mem
      intro k hk
      obtain ⟨ne,hk⟩ := Finset.mem_erase.mp hk
      have neq : (p k).1≠(p i).1 := fun e => ne (p.injective (Prod.ext e (Finset.mem_filter.mp hk).2))
      have e : (p k).1=u := by
        revert neq eq
        cases (p k).1 <;> cases (p i).1 <;> cases u <;> simp
      rw [←e]
      exact A k
    apply (S.add_mem_iff_left out).mp
    rw [Finset.add_sum_erase _ (fun k => ten x (e (j k)) (mark (a u))) hi,←colsum]
    exact A' (p i).2 _
  exact four_product S x (e (j i)) (a.injective.ne Bool.false_ne_true)
    (hne _ _) (hne _ _) (hne _ _) (hne _ _) (b.injective.ne (by simp))
    (both false) (both true) (B i false) (B i true) w

#print axioms four_product
#print axioms tags
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
