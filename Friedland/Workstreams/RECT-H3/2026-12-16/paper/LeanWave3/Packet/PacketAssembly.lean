import PacketRecipe

/-!
# Local receiver witnesses imply the official bounded-grid target

A different choice of raw y,z can witness each receiver's local test.
No compatibility between these witnesses is required. The full family
of available rows in the final argument, however, comes from a single
choice of labels and a single family of genuine affine tangent spaces.
-/
namespace RectangularH3.Packet

open Matrix MvPolynomial

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]

abbrev Raw (r b c : ℕ) := Fin r × (Fin b ⊕ Fin c)
def rawY (w : Raw r b c → ℂ) : ListOf r b := fun i j => w (i,.inl j)
def rawZ (w : Raw r b c → ℂ) : ListOf r c := fun i l => w (i,.inr l)
def pack (y : ListOf r b) (z : ListOf r c) : Raw r b c → ℂ :=
  fun ij => Sum.elim (y ij.1) (z ij.1) ij.2

def block (T : J → RowKey r b c) (y : ListOf r b) (z : ListOf r c) :
    Matrix (Fin b × Fin c) J ℂ :=
  Matrix.of fun jk i => valAt y (T i).1 jk.1 * valAt z (T i).2 jk.2

def blockPoly (T : J → RowKey r b c) :
    Matrix (Fin b × Fin c) J (MvPolynomial (Raw r b c) ℂ) :=
  Matrix.of fun jk i =>
    (Sum.elim (fun l => X (l,.inl jk.1)) (fun j => C (axis j jk.1)) (T i).1) *
    (Sum.elim (fun l => X (l,.inr jk.2)) (fun k => C (axis k jk.2)) (T i).2)

omit [Fintype J] in
theorem eval_block (T : J → RowKey r b c) (w : Raw r b c → ℂ) :
    (blockPoly T).map (eval w) = block T (rawY w) (rawZ w) := by
  ext jk i
  simp only [Matrix.map_apply,blockPoly,block,Matrix.of_apply,map_mul]
  cases (T i).1 <;> cases (T i).2 <;> simp [Sum.elim,valAt,rawY,rawZ]

theorem block_chart (T : J → RowKey r b c)
    (h : ∃ y z, Function.Surjective (block T y z).mulVec) :
    Chart (fun w => Function.Surjective (block T (rawY w) (rawZ w)).mulVec) := by
  obtain ⟨y,z,hz⟩ := h
  have ht : Function.Surjective ((blockPoly T).map (eval (pack y z))).mulVec := by
    rw [eval_block]
    exact hz
  exact (chart_surjective _ _ ht).mono fun w hw => by rwa [eval_block] at hw

theorem raw_spark (r b c : ℕ) :
    Chart (fun w : Raw r b c → ℂ => Spark (Matrix.of (rawY w))) := by
  let g : SlotsVar r b → MvPolynomial (Raw r b c) ℂ := fun ij => X (ij.1,.inl ij.2)
  let f : (Raw r b c → ℂ) → SlotsVar r b → ℂ := fun w ij => rawY w ij.1 ij.2
  have h : Function.Surjective f := by
    intro y
    exact ⟨pack (fun i j => y (i,j)) 0,rfl⟩
  exact (spark_chart r b).pull g f (fun _ _ => eval_X _) h

theorem block_mem (L : Layout a r) (g : Fin a) (T : J → RowKey r b c)
    (ht : ∀ i, Allowed L b c g (T i)) (y : ListOf r b) (z : ListOf r c)
    (hy : Spark (Matrix.of y)) (hs : Function.Surjective (block T y z).mulVec)
    (v : Coords b) (w : Coords c) : box (axis g) v w ∈ L.space y z := by
  obtain ⟨u,hu⟩ := hs (fun jk => v jk.1 * w jk.2)
  have he : box (axis g) v w =
      ∑ i, u i • box (axis g) (valAt y (T i).1) (valAt z (T i).2) := by
    funext p
    have hh := congrFun hu p.2
    change (block T y z).mulVec u p.2 = v p.2.1 * w p.2.2 at hh
    rw [Matrix.mulVec_apply_eq_sum] at hh
    simp only [box,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hh,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [block,Matrix.of_apply]
    ring
  rw [he]
  exact (L.space y z).sum_mem fun i _ => (L.space y z).smul_mem _ ((ht i).realize y z hy)

/-- Arbitrary compatible combinatorial packet data, separate raw rank
witnesses for the a projected blocks, and nothing resembling a full
ambient rank assumption. -/
theorem grid_of_recipes {I : Fin a → Type*} [∀ g, Fintype (I g)]
    (L : Layout a r) (T : ∀ g, I g → RowKey r b c)
    (ht : ∀ g i, Allowed L b c g (T g i))
    (hr : ∀ g, ∃ y z, Function.Surjective (block (T g) y z).mulVec) :
    GridSpan a b c r := by
  have h : Chart (fun w : Raw r b c → ℂ => ∀ g,
      Function.Surjective (block (T g) (rawY w) (rawZ w)).mulVec) :=
    Chart.all fun g => block_chart (T g) (hr g)
  obtain ⟨w,hy,hb⟩ := ((raw_spark r b c).pair h).ex
  have full : L.space (rawY w) (rawZ w) = ⊤ :=
    all_boxes _ fun g => block_mem L g (T g) (ht g) _ _ hy (hb g)
  exact grid_of_core _ _ _ _ _ _ _ full

end

#print axioms raw_spark
#print axioms block_mem
#print axioms grid_of_recipes

end RectangularH3.Packet
