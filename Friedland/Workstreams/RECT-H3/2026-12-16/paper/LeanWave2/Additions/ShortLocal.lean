import ShortJoint

/-!
For one chosen two-row slot, a basis specialization in the core and two
successive interpolation steps on a cycle provide surjectivity. No division
is used without distinct slopes at the two endpoints in question.
-/
namespace RectangularH3.ShortJoint
open scoped BigOperators
noncomputable section

variable {b k : ℕ}

theorem slope_ne {j h : Fin b} (hne : h ≠ j) : slope h - slope j ≠ 0 :=
  sub_ne_zero.mpr (fun eq => hne (Fin.ext (Nat.cast_injective eq)))

def Projected (s : Slot k) (y : Y b k) (z : Z b k) : Prop :=
  ∀ F : Fin b → Last b k → ℂ, ∃ u : U b k, ∃ v : Velo b,
    ∀ j l, F j l =
      (∑ t : Slot k, ∑ h : Fin b, (u t h true - slope j * u t h false) *
        (y t h j * z t h l)) +
      (∑ h : Fin b, (slope h - slope j) * (v h j * z s h l))

/-- Correct a solution modulo the local graph by the actual third arm. -/
theorem good_of_projected (s : Slot k) (y : Y b k) (z : Z b k)
    (hy : ∀ h j, y s h j = if h = j then 1 else 0)
    (hp : Projected s y z) : Good s y z := by
  intro T
  obtain ⟨u,v,hu⟩ := hp (fun j l => T true j l - slope j * T false j l)
  let A (e : Bool) (j : Fin b) (l : Last b k) :=
    ∑ t : Slot k, ∑ h : Fin b, u t h e * (y t h j * z t h l)
  let B (e : Bool) (j : Fin b) (l : Last b k) :=
    ∑ h : Fin b, graph e h * (v h j * z s h l)
  let w : W b k := fun j l => T false j l - A false j l - B false j l
  refine ⟨u,v,w,?_⟩
  intro e j l
  have corr : (∑ h : Fin b, graph e h * (y s h j * w h l)) = graph e j * w j l := by
    rw [Fintype.sum_eq_single j]
    · simp [hy]
    · intro h hne; simp [hy,hne]
  rw [corr]
  change T e j l = A e j l + B e j l + graph e j * w j l
  cases e with
  | false =>
    simp only [graph, Bool.false_eq_true, ↓reduceIte, one_mul,w]
    ring
  | true =>
    have proj : T true j l - slope j * T false j l =
        (A true j l - slope j * A false j l) + (B true j l - slope j * B false j l) := by
      rw [hu]
      simp only [A,B,graph,Bool.false_eq_true,↓reduceIte,one_mul,Finset.mul_sum,
        sub_mul, mul_assoc, Finset.sum_sub_distrib]
    calc
      _ = (T true j l - slope j * T false j l) + slope j * T false j l := by ring
      _ = _ := by rw [proj]; simp only [graph,↓reduceIte,w]; ring

/-- A specialization of the common variables for the slot none. -/
def specialY (π : Equiv.Perm (Fin b)) : Y b k
  | none, h, j => if h = j then 1 else 0
  | some _, h, j => (if h = j then 1 else 0) + (if π h = j then 1 else 0)

def specialZ : Z b k
  | none, h, .inl j => if h = j then 1 else 0
  | none, _, .inr _ => 0
  | some _, _, .inl _ => 0
  | some q, h, .inr (q',e) => if q = q' then graph e h else 0

/-- Express a two-vector as a linear combination of two independently
chosen graph vectors. -/
theorem graph_span (i j : Fin b) (hne : i ≠ j) (F : Bool → ℂ) :
    ∃ α β : ℂ, ∀ e, α * graph e i + β * graph e j = F e := by
  let α := (F true - slope j * F false) / (slope i - slope j)
  have h : (slope i - slope j) * α = F true - slope j * F false :=
    mul_div_cancel₀ _ (slope_ne hne)
  refine ⟨α,F false - α,?_⟩
  intro e
  cases e with
  | false => simp [graph]
  | true =>
    simp only [graph,↓reduceIte]
    calc
      _ = (slope i - slope j) * α + slope j * F false := by ring
      _ = _ := by rw [h]; ring

/-- A single two-vector realizes arbitrary graph projections at two
different rows. -/
theorem edge_pair (i j : Fin b) (hne : i ≠ j) (α β : ℂ) :
    ∃ f : Bool → ℂ, f true - slope i * f false = α ∧
      f true - slope j * f false = β := by
  let r := (β - α) / (slope i - slope j)
  have h : (slope i - slope j) * r = β - α := mul_div_cancel₀ _ (slope_ne hne)
  refine ⟨fun e => if e then α + slope i * r else r, ?_, ?_⟩
  · simp
  · simp only [Bool.false_eq_true,↓reduceIte]
    calc
      _ = α + (slope i - slope j) * r := by ring
      _ = _ := by rw [h]; ring

theorem cycle_solution (π : Equiv.Perm (Fin b)) (hne : ∀ h, π h ≠ h)
    (F : Fin b → Bool → ℂ) :
    ∃ f : Fin b → Bool → ℂ, ∀ j e,
      (∑ h : Fin b, (f h true - slope j * f h false) *
       (((if h = j then 1 else 0) + (if π h = j then 1 else 0)) * graph e h)) = F j e := by
  have d (j : Fin b) : j ≠ π.symm j := by
    intro hj; exact hne j ((congrArg π hj).trans (π.apply_symm_apply j))
  choose α β hp using fun j => graph_span j (π.symm j) (d j) (F j)
  choose f ha hb using fun h => edge_pair h (π h) (Ne.symm (hne h)) (α h) (β (π h))
  refine ⟨f,?_⟩
  intro j e
  have hb' : f (π.symm j) true - slope j * f (π.symm j) false = β j := by
    simpa only [π.apply_symm_apply] using hb (π.symm j)
  simp only [add_mul, mul_add, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_add_distrib, ← π.eq_symm_apply,Fintype.sum_ite_eq']
  rw [ha,hb',hp]

theorem projected_special (π : Equiv.Perm (Fin b)) (hne : ∀ h, π h ≠ h) :
    Projected (k := k) none (specialY π) specialZ := by
  intro F
  choose f hf using fun q : Fin k => cycle_solution π hne
    (fun j e => F j (.inr (q,e)))
  let u : U b k := fun t h e => match t with
    | none => if e then F h (.inl h) else 0
    | some q => f q h e
  let v : Velo b := fun h j => F j (.inl h) / (slope h - slope j)
  refine ⟨u,v,?_⟩
  intro j l
  cases l with
  | inl h =>
    rw [Fintype.sum_option]
    simp only [specialZ, mul_zero, Finset.sum_const_zero,add_zero,
      mul_ite,mul_one,Fintype.sum_ite_eq',u,Bool.false_eq_true,↓reduceIte,
      sub_zero,specialY]
    by_cases hne : h = j
    · subst h; simp [v]
    · simp [hne,v,mul_div_cancel₀ _ (slope_ne hne)]
  | inr p =>
    obtain ⟨q,e⟩ := p
    rw [Fintype.sum_option]
    simp only [specialZ, mul_zero, Finset.sum_const_zero,zero_add,add_zero]
    rw [Fintype.sum_eq_single q]
    · simpa only [specialY,↓reduceIte,u] using (hf q j e).symm
    · intro t ht; simp [ht]

theorem local_good (π : Equiv.Perm (Fin b)) (hne : ∀ h, π h ≠ h) :
    Good (k := k) none (specialY π) specialZ :=
  good_of_projected _ _ _ (fun _ _ => rfl) (projected_special π hne)

theorem relabel_good (s : Slot k) (y : Y b k) (z : Z b k) (h : Good none y z) :
    ∃ y' : Y b k, ∃ z' : Z b k, Good s y' z' := by
  let σ := Equiv.swap s none
  refine ⟨fun t => y (σ t), fun t => z (σ t), ?_⟩
  intro T
  obtain ⟨u,v,w,hu⟩ := h T
  refine ⟨fun t => u (σ t),v,w,?_⟩
  intro e j l
  have hσ : σ s = none := Equiv.swap_apply_left s none
  dsimp only
  rw [hσ, Equiv.sum_comp σ (fun t => ∑ h : Fin b, u t h e * (y t h j * z t h l))]
  exact hu e j l

#print axioms cycle_solution
#print axioms local_good
#print axioms relabel_good

end
end RectangularH3.ShortJoint
