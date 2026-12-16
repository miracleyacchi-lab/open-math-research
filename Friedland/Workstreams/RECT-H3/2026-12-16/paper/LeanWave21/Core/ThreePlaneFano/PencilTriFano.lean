import PencilTriCore

namespace RectangularH3.ShortPencil.Tri
noncomputable section

def line : Fin 7 → Finset (Fin 7)
  | 0 => {0,1,2}
  | 1 => {0,3,4}
  | 2 => {0,5,6}
  | 3 => {1,3,5}
  | 4 => {1,4,6}
  | 5 => {2,3,6}
  | 6 => {2,4,5}

theorem line_covers : ∀ i j : Fin 7, i≠j →
    ∃ ℓ k, line ℓ = {i,j,k} ∧ i≠k ∧ j≠k := by decide +kernel

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def lineX (α : Fin 7 → I) (ℓ : Fin 7) (weighted : Bool) : I → ℂ :=
  ∑ i ∈ line ℓ, (if weighted then (i.val:ℂ) else 1) • e (α i)

def lineY (β : Fin 7 → J) (ℓ : Fin 7) : J → ℂ :=
  ∑ j ∈ line ℓ, e (β j)

/-- Evaluate one rank-one product in the third direction of the opposite
head. The six incident/diagonal terms can be removed by owner arms. -/
theorem offdiag (S : Submodule ℂ (I × J × Fin 3 → ℂ)) (α : Fin 7 → I) (β : Fin 7 → J)
    (i j k : Fin 7) (x y z : ℂ)
    (D : ∀ u, cell (α u) (β u) (moment k) ∈ S)
    (U : ∀ q, cell (α k) (β q) (moment k) ∈ S)
    (V : ∀ q, cell (α q) (β k) (moment k) ∈ S)
    (T : ten (x • e (α i) + y • e (α j) + z • e (α k))
      (e (β i)+e (β j)+e (β k)) (moment k) ∈ S) :
    x • cell (α i) (β j) (moment k) + y • cell (α j) (β i) (moment k) ∈ S := by
  let extra :=
      x • cell (α i) (β i) (moment k) + y • cell (α j) (β j) (moment k) +
      z • cell (α k) (β k) (moment k) +
      x • cell (α i) (β k) (moment k) + y • cell (α j) (β k) (moment k) +
      z • cell (α k) (β i) (moment k) + z • cell (α k) (β j) (moment k)
  have H : extra ∈ S := by
    unfold extra
    repeat' apply S.add_mem
    all_goals first | exact S.smul_mem _ (D _) | exact S.smul_mem _ (U _) | exact S.smul_mem _ (V _)
  apply (S.add_mem_iff_left H).mp
  convert T using 1
  funext p
  simp only [extra,cell,ten,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

theorem full_head (S : Submodule ℂ (I × J × Fin 3 → ℂ)) (α : Fin 7 → I) (β : Fin 7 → J)
    (ownL : ∀ u j, cell (α u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (β v) (moment v) ∈ S)
    (ownD : ∀ u x, cell (α u) (β u) x ∈ S)
    (prod : ∀ ℓ b w, ten (lineX α ℓ b) (lineY β ℓ) w ∈ S) :
    ∀ u v w, cell (α u) (β v) w ∈ S := by
  intro i j w
  by_cases hij : i=j
  · subst j; exact ownD _ _
  obtain ⟨ℓ,k,hl,hik,hjk⟩ := line_covers i j hij
  have prod' (b : Bool) :
      ten ((if b then (i.val:ℂ) else 1) • e (α i) +
        (if b then (j.val:ℂ) else 1) • e (α j) +
        (if b then (k.val:ℂ) else 1) • e (α k))
        (e (β i)+e (β j)+e (β k)) (moment k) ∈ S := by
    have h := prod ℓ b (moment k)
    unfold lineX lineY at h
    rw [hl] at h
    simp only [Finset.sum_insert (show i∉({j,k}:Finset (Fin 7)) by simp [hij,hik]),
      Finset.sum_insert (show j∉({k}:Finset (Fin 7)) by simp [hjk]),Finset.sum_singleton] at h
    simpa only [add_assoc] using h
  have H₀ := offdiag S α β i j k 1 1 1 (fun _ => ownD _ _) (fun _ => ownL _ _) (fun _ => ownR _ _)
    (prod' false)
  have H₁ := offdiag S α β i j k i.val j.val k.val (fun _ => ownD _ _) (fun _ => ownL _ _)
    (fun _ => ownR _ _) (prod' true)
  have hne : (i.val:ℂ) ≠ j.val := by
    intro h; apply hij; exact Fin.ext (by exact_mod_cast h)
  have hf := (split_weights S _ _ hne (by simpa only [one_smul] using H₀) H₁).1
  exact three_cell S _ _ hij hik hjk (ownL _ _) (ownR _ _) hf w

#print axioms line_covers
#print axioms full_head
end
end RectangularH3.ShortPencil.Tri
