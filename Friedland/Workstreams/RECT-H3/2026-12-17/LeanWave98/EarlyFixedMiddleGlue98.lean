import PacketAssembly

namespace RectangularH3.EarlyTransport46

open Matrix MvPolynomial Packet

noncomputable section

variable {a b c r : ℕ} {J : Type*}

abbrev ThirdRaw98 (r c : ℕ) := Fin r × Fin c

def thirdRaw98 (z : ListOf r c) : ThirdRaw98 r c → ℂ :=
  fun q => z q.1 q.2

/-- The ambient receiving test matrix, polynomial in the original raw
third vectors only. Middle coordinates and labels are held fixed. -/
def fixedMiddleBlockPoly98 (T : J → RowKey r b c) (y : ListOf r b) :
    Matrix (Fin b × Fin c) J (MvPolynomial (ThirdRaw98 r c) ℂ) :=
  Matrix.of fun q j => C (valAt y (T j).1 q.1) *
    Sum.elim (fun l => X (l,q.2)) (fun k => C (axis k q.2)) (T j).2

theorem fixed_middle_eval98 (T : J → RowKey r b c) (y : ListOf r b)
    (w : ThirdRaw98 r c → ℂ) :
    (fixedMiddleBlockPoly98 T y).map (eval w) = block T y (fun i p => w (i,p)) := by
  ext q j
  simp only [Matrix.map_apply,fixedMiddleBlockPoly98,block,Matrix.of_apply,map_mul,eval_C]
  cases (T j).2 <;> simp only [Sum.elim_inl,Sum.elim_inr,eval_X,eval_C,valAt]

/-- Intersect the literal ambient receiver minors on one original third
factor list. Each local witness supplies its own z, keeping the already
chosen y and row indices. In particular no moving rational quotient or
coordinate-slot equation is asserted at the final common point. -/
theorem grid_of_fixed_middle_literal_rows98
    (x : ListOf r a) (y : ListOf r b) (f : ListOf r a) (center : Fin r → ℂ)
    (order : Fin r → ℕ) (velocity : ListOf r a)
    (I : Fin a → Type*) [∀ g, Fintype (I g)]
    (T : ∀ g : Fin a, I g → RowKey r b c)
    (genuine : ∀ (z : ListOf r c) g j,
      box (axis g) (valAt y (T g j).1) (valAt z (T g j).2) ∈
        coreSpace x y z f center order velocity)
    (localRank : ∀ g, ∃ z, Function.Surjective (block (T g) y z).mulVec) :
    GridSpan a b c r := by
  have chart (g : Fin a) : Chart (fun w : ThirdRaw98 r c → ℂ =>
      Function.Surjective (block (T g) y (fun i p => w (i,p))).mulVec) := by
    obtain ⟨z,hz⟩ := localRank g
    have hseed : Function.Surjective
        ((fixedMiddleBlockPoly98 (T g) y).map (eval (thirdRaw98 z))).mulVec := by
      simpa only [fixed_middle_eval98,thirdRaw98] using hz
    exact (chart_surjective _ _ hseed).mono fun w hw => by
      simpa only [fixed_middle_eval98] using hw
  obtain ⟨w,hw⟩ := (Chart.all chart).ex
  let z := fun i p => w (i,p)
  let A := coreSpace x y z f center order velocity
  have full : A = ⊤ := by
    apply all_boxes A
    intro g v t
    obtain ⟨coeff,hc⟩ := hw g (fun jk => v jk.1 * t jk.2)
    have he : box (axis g) v t =
        ∑ j, coeff j • box (axis g) (valAt y (T g j).1) (valAt z (T g j).2) := by
      funext p
      have h := congrFun hc p.2
      change (block (T g) y z).mulVec coeff p.2 = v p.2.1 * t p.2.2 at h
      rw [Matrix.mulVec_apply_eq_sum] at h
      simp only [box,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← h,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [block,Matrix.of_apply]
      ring
    rw [he]
    exact A.sum_mem fun j _ => A.smul_mem _ (genuine z g j)
  exact grid_of_core x y z f center order velocity full

#print axioms fixed_middle_eval98
#print axioms grid_of_fixed_middle_literal_rows98
end
end RectangularH3.EarlyTransport46
