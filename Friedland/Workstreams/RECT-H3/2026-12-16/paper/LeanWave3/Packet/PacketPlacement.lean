import PacketAssembly

/-!
# A purely combinatorial specialization criterion for split-core packets

For one receiver choose a tag in the third axis for every raw label.
Each slot must see all standard middle basis vectors, or b distinct
middle labels, through allowed products with that tag. Different
receivers can use completely different tag lists. No matrix, rank test,
quotient, limit, or general position hypothesis is left in the input.
-/
namespace RectangularH3.Packet

open Matrix

noncomputable section

variable {a b c r : ℕ}

structure Placement (L : Layout a r) (b c : ℕ) (g : Fin a) where
  tag : Fin r → Fin c
  row : Fin c → Fin b → RowKey r b c
  valid : ∀ k j, Allowed L b c g (row k j)
  matchTag : ∀ k j, Sum.elim tag id (row k j).2 = k
  independent : ∀ k, (∀ j, (row k j).1 = .inr j) ∨
    ∃ σ : Fin b ↪ Fin r, ∀ j, (row k j).1 = .inl (σ j)

variable {L : Layout a r} {g : Fin a} (P : Placement L b c g)

def Placement.mid (y : ListOf r b) (k : Fin c) : Matrix (Fin b) (Fin b) ℂ :=
  Matrix.of fun j => valAt y (P.row k j).1

theorem Placement.row_unit (y : ListOf r b) (hy : Spark (Matrix.of y)) (k : Fin c) :
    IsUnit (P.mid y k) := by
  rcases P.independent k with he | ⟨σ,he⟩
  · have h : P.mid y k = 1 := by
      ext i j
      simp only [mid,Matrix.of_apply,he]
      exact (Matrix.one_apply (α := ℂ) (i := i) (j := j)).symm
    rw [h]; exact isUnit_one
  have h : P.mid y k = (Matrix.of y).submatrix σ id := by
    ext i j
    simp only [mid,Matrix.of_apply,he]
    rfl
  rw [h]
  exact hy σ

theorem Placement.slot_match (k : Fin c) (j : Fin b) :
    valAt (axis ∘ P.tag) (P.row k j).2 = axis k := by
  have he := P.matchTag k j
  cases h : (P.row k j).2 with
  | inl l =>
    rw [h] at he
    exact congrArg axis (show P.tag l = k from he)
  | inr l =>
    rw [h] at he
    exact congrArg axis (show l = k from he)

def Placement.keys (P : Placement L b c g) (kj : Fin c × Fin b) := P.row kj.1 kj.2

theorem Placement.block_full :
    ∃ y z, Function.Surjective (block P.keys y z).mulVec := by
  obtain ⟨w,hw⟩ := (spark_chart r b).ex
  let y := (middleMatrix w : Matrix (Fin r) (Fin b) ℂ)
  refine ⟨y,axis ∘ P.tag,?_⟩
  intro v
  have hs (k : Fin c) : ∃ u, vecMul u (P.mid y k) = (fun j => v (j,k)) :=
    Matrix.vecMul_surjective_iff_isUnit.mpr (P.row_unit y hw k) _
  choose u hu using hs
  refine ⟨fun kj => u kj.1 kj.2,?_⟩
  funext jl
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type]
  simp only [block,Matrix.of_apply,Placement.keys,Placement.slot_match,axis,mul_ite,ite_mul,
    mul_one,mul_zero,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have h := congrFun (hu jl.2) jl.1
  change (∑ i, u jl.2 i * valAt y (P.row jl.2 i).1 jl.1) = v jl at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem grid_of_placements (L : Layout a r) (P : ∀ g, Placement L b c g) :
    GridSpan a b c r :=
  grid_of_recipes L (fun g => (P g).keys)
    (fun g i => (P g).valid i.1 i.2) (fun g => (P g).block_full)

end

#print axioms Placement.row_unit
#print axioms Placement.block_full
#print axioms grid_of_placements

end RectangularH3.Packet
