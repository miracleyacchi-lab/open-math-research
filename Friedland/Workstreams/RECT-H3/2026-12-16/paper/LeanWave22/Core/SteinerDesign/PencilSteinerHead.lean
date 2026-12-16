import PencilSteinerCore

namespace RectangularH3.ShortPencil.Steiner
noncomputable section

/-- Indexed triangle decomposition of the complete head graph, with
a checked exact line count. Distinct edge coverage and the declared count
are all the geometry uses. -/
structure Design (t m : ℕ) where
  line : Fin m → Finset (Fin t)
  cover : ∀ i j : Fin t, i ≠ j → ∃ ℓ k, line ℓ = {i,j,k} ∧ i≠k ∧ j≠k
  budget : 3*(2*m) = t*(t-1)

variable {t m : ℕ}

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def lineX (D : Design t m) (α : Fin t → I) (ℓ : Fin m) (weighted : Bool) : I → ℂ :=
  ∑ i ∈ D.line ℓ, (if weighted then (i.val:ℂ) else 1) • e (α i)

def lineY (D : Design t m) (β : Fin t → J) (ℓ : Fin m) : J → ℂ :=
  ∑ j ∈ D.line ℓ, e (β j)

/-- Evaluate one rank-one product in the third direction of the opposite
head. The six incident/diagonal terms can be removed by owner arms. -/
theorem offdiag (S : Submodule ℂ (I × J × Fin 3 → ℂ)) (α : Fin t → I) (β : Fin t → J)
    (i j k : Fin t) (x y z : ℂ)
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

theorem full_head (D : Design t m) (S : Submodule ℂ (I × J × Fin 3 → ℂ)) (α : Fin t → I) (β : Fin t → J)
    (ownL : ∀ u j, cell (α u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (β v) (moment v) ∈ S)
    (ownD : ∀ u x, cell (α u) (β u) x ∈ S)
    (prod : ∀ ℓ b w, ten (lineX D α ℓ b) (lineY D β ℓ) w ∈ S) :
    ∀ u v w, cell (α u) (β v) w ∈ S := by
  intro i j w
  by_cases hij : i=j
  · subst j; exact ownD _ _
  obtain ⟨ℓ,k,hl,hik,hjk⟩ := D.cover i j hij
  have prod' (b : Bool) :
      ten ((if b then (i.val:ℂ) else 1) • e (α i) +
        (if b then (j.val:ℂ) else 1) • e (α j) +
        (if b then (k.val:ℂ) else 1) • e (α k))
        (e (β i)+e (β j)+e (β k)) (moment k) ∈ S := by
    have h := prod ℓ b (moment k)
    unfold lineX lineY at h
    rw [hl] at h
    simp only [Finset.sum_insert (show i∉({j,k}:Finset (Fin t)) by simp [hij,hik]),
      Finset.sum_insert (show j∉({k}:Finset (Fin t)) by simp [hjk]),Finset.sum_singleton] at h
    simpa only [add_assoc] using h
  have H₀ := offdiag S α β i j k 1 1 1 (fun _ => ownD _ _) (fun _ => ownL _ _) (fun _ => ownR _ _)
    (prod' false)
  have H₁ := offdiag S α β i j k i.val j.val k.val (fun _ => ownD _ _) (fun _ => ownL _ _)
    (fun _ => ownR _ _) (prod' true)
  have hne : (i.val:ℂ) ≠ j.val := by
    intro h; apply hij; exact Fin.ext (by exact_mod_cast h)
  have hf := (split_weights S _ _ hne (by simpa only [one_smul] using H₀) H₁).1
  exact three_cell S _ _ hij hik hjk (ownL _ _) (ownR _ _) hf w

#print axioms full_head
end
end RectangularH3.ShortPencil.Steiner
