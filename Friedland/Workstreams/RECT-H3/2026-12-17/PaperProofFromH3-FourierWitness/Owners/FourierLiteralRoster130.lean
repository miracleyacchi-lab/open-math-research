import FourierSelect130
import FourierFullBlock130
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The genuine columns surviving the capacity construction (including
all true radial copies) are exactly columns of the supported rawJac. -/
namespace RectangularH3.FortyEight.Mixed.Fourier129
open RectangularH3.Fourier130 Matrix MvPolynomial
noncomputable section
variable {r a b c e : ℕ} {ι I B D : Type*} [DecidableEq ι]
variable {owner : Fin r → ι} {slice : Fin c → ι} {s : ι}
variable (slices : Fin e ≃ Slices slice s)

abbrev Physical (a b e : ℕ) := Fin e → PairSpace a b

def literalCarry {J : Type*} (x : J → Fin a → ℂ) (y : J → Fin b → ℂ)
    (p : Fin e × J) : Physical a b e :=
  fun k => if p.1 = k then radial (x p.2) (y p.2) else 0

def literalArm (x : I → Fin a → ℂ) (u : I → Fin e → ℂ)
    (p : I × Fin b) : Physical a b e :=
  fun k => u p.1 k • radial (x p.1) (basisSecond p.2)

def rawPlacement (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (u : Labels owner s → Fin e → ℂ) : Raw r a b c
  | .inl (t,.inl p) => x t p
  | .inl (t,.inr j) => y t j
  | .inr (t,k) => if ht : owner t = s then if hk : slice k = s then
      u ⟨t,ht⟩ (slices.symm ⟨k,hk⟩) else 0 else 0

def pullRows :
    ((BatchRow slice a b s) → ℂ) →ₗ[ℂ] Physical a b e where
  toFun f k j i := f (i,j,slices k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Column-identification step for a real raw mark array and the actual
ownership chart. This uses no rank hypothesis about the geometric input. -/
theorem literal_readout (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (u : Labels owner s → Fin e → ℂ) (d : Fin r → Fin b) :
    pullRows (a := a) (b := b) slices ∘
      ((literalBatchV owner slice s d).map
        (eval (supported owner slice (rawPlacement slices x y u)))).col =
    (Sum.elim (literalCarry x y)
      (fun p : {p : Labels owner s × Fin b // p.2 ≠ d p.1.val} =>
        literalArm (fun t => x t.val) u p.val)) ∘
      (Equiv.sumCongr (Equiv.prodCongr slices.symm (Equiv.refl _))
        (Equiv.subtypeProdEquivSigmaSubtype _).symm) := by
  classical
  funext t k j i
  simp only [Function.comp,pullRows,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.col,Matrix.transpose,literalBatchV,localLiteralBatchV,Matrix.map,
    Matrix.submatrix,Matrix.of_apply]
  cases t with
  | inl p =>
    have he : p.1.val = (slices k).val ↔ slices.symm p.1 = k := by
      constructor
      · intro h
        exact (congrArg slices.symm (Subtype.ext h)).trans (slices.symm_apply_apply k)
      · intro h
        exact congrArg Subtype.val ((slices.apply_symm_apply p.1).symm.trans (congrArg slices h))
    simp only [batchVelocityV,Equiv.sumCongr_apply,Sum.map_inl,Sum.elim_inl,
      Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.refl_apply,literalCarry]
    simp only [rawJac]
    by_cases h : p.1.val = (slices k).val
    · rw [if_pos h, if_pos (he.mp h), map_mul, eval_X, eval_X]
      change x p.2 i * y p.2 j = y p.2 j * x p.2 i
      exact mul_comm _ _
    · rw [if_neg h, if_neg (fun g => h (he.mpr g)), map_zero]
      rfl
  | inr p =>
    rcases p with ⟨t,g⟩
    simp only [batchVelocityV,Equiv.sumCongr_apply,Sum.map_inr,Sum.elim_inr,
      Equiv.subtypeProdEquivSigmaSubtype]
    have hkeep : owner t.val = slice (slices k).val := t.property.trans (slices k).property.symm
    have hz : supported owner slice (rawPlacement slices x y u)
        (.inr (t.val,(slices k).val)) = u t k := by
      simp [supported, keep, rawPlacement, hkeep, (slices k).property]
    simp only [rawJac]
    by_cases h : g.val = j
    · rw [if_pos h, map_mul, eval_X, eval_X, hz]
      change x t.val i * u t k = _
      simp [literalArm, basisSecond, radial, h, mul_comm]
    · rw [if_neg h,map_zero]
      simp [literalArm, basisSecond, radial, Pi.single_eq_of_ne (Ne.symm h)]

variable [Fintype I] [Fintype B] [Fintype D]

/-- Take any requested sublist of the capacity owners, at any prescribed
active final labels. All unused capacity owners are retained as true
radials. Every surviving pure arm is a literal rawJac column. -/
theorem local_witness_of_full_roster (sliceOrder : Fin e ≃ Slices slice s)
    (pre : I ↪ B) (use : Labels owner s ↪ I) (col : I → Fin b)
    (hb : 0 < b) (hlo : Fintype.card I ≤ r) (hhi : r ≤ Fintype.card B + Fintype.card D)
    (x : B ⊕ D → Fin a → ℂ) (y : B ⊕ D → Fin b → ℂ)
    (u : I → Fin e → ℂ) (virt : I × Fin b → Physical a b e)
    (hvirt : ∀ i j, j ≠ col i →
      virt (i,j) = literalArm (fun i => x (.inl (pre i))) u (i,j))
    (hy : ∀ i, y (.inl (pre i)) = basisSecond (col i))
    (hind : LinearIndependent ℂ (Sum.elim (literalCarry x y) virt)) :
    ∃ d : Fin r → Fin b, ∃ z : Raw r a b c,
      Function.Injective ((literalBatchV owner slice s d).map
        (eval (supported owner slice z))).mulVec ∧
      (∀ t : Labels owner s, yAt z t.val = basisSecond (d t.val)) := by
  classical
  let active : Labels owner s ↪ Fin r := Function.Embedding.subtype _
  obtain ⟨whereOwner, retain, hactive, hretain, hLI⟩ :=
    genuine_lists_prescribed pre use active col hlo hhi (literalCarry x y) virt hind
  have hmatch (t : Labels owner s) : retain t.val = .inl (pre (use t)) := by
    rw [show t.val = whereOwner (use t) from (hactive t).symm, hretain]
  let d (i : Fin r) : Fin b :=
    if hi : owner i = s then col (use ⟨i,hi⟩) else ⟨0,hb⟩
  have hd (t : Labels owner s) : d t.val = col (use t) := by
    simp [d,t.property]
  let z := rawPlacement sliceOrder (x ∘ retain) (y ∘ retain) (u ∘ use)
  refine ⟨d,z,Matrix.mulVec_injective_iff.mpr ?_,?_⟩
  · apply LinearIndependent.of_comp (pullRows sliceOrder)
    rw [show z = rawPlacement sliceOrder (x ∘ retain) (y ∘ retain) (u ∘ use) from rfl,
      literal_readout]
    apply LinearIndependent.comp _ _ (Equiv.injective _)
    have he : (Sum.elim (literalCarry (x ∘ retain) (y ∘ retain))
      (fun p : {p : Labels owner s × Fin b // p.2 ≠ d p.1.val} =>
        literalArm (fun t => (x ∘ retain) t.val) (u ∘ use) p.val)) =
      (Sum.elim (fun p : Fin e × Fin r => literalCarry x y (p.1,retain p.2))
        (fun p : {p : Labels owner s × Fin b // p.2 ≠ col (use p.1)} =>
          virt (use p.val.1,p.val.2))) ∘
        (Equiv.sumCongr (Equiv.refl _)
          (Equiv.subtypeEquivRight (fun p => by rw [hd p.1]))) := by
      funext p
      cases p with
      | inl p => rfl
      | inr p =>
        have hp : p.val.2 ≠ col (use p.val.1) := by rw [← hd]; exact p.property
        simp only [Function.comp_apply,Equiv.sumCongr_apply,Sum.map_inr,
          Equiv.subtypeEquivRight_apply, Sum.elim_inr]
        rw [hvirt _ _ hp]
        funext k
        simp [literalArm,hmatch]
    rw [he]
    exact hLI.comp _ (Equiv.injective _)
  · intro t
    change y (retain t.val) = basisSecond (d t.val)
    rw [hmatch,hy,hd]

#print axioms literal_readout
#print axioms local_witness_of_full_roster
end
end RectangularH3.FortyEight.Mixed.Fourier129
