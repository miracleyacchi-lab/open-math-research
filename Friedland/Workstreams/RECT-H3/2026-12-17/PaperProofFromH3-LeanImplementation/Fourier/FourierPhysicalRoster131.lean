import FourierLiteralRoster130

/-! Selection and literal rawJac realization from the witness that includes
only genuine off-owner arms. The proof does not add virtual arm columns. -/
namespace RectangularH3.FortyEight.Mixed.Fourier129
open RectangularH3.Fourier130 RectangularH3.Fourier129 Matrix MvPolynomial
noncomputable section
variable {r a b c e : ℕ} {ι I B D : Type*} [DecidableEq ι]
variable {owner : Fin r → ι} {slice : Fin c → ι} {s : ι}

variable [Fintype I] [Fintype B] [Fintype D]

/-- Take any requested sublist of the capacity owners, at any prescribed
active final labels. All unused capacity owners are retained as true
radials. Every surviving pure arm is a literal rawJac column. -/
theorem local_witness_of_physical_roster (sliceOrder : Fin e ≃ Slices slice s)
    (pre : I ↪ B) (use : Labels owner s ↪ I) (col : I → Fin b)
    (hb : 0 < b) (hlo : Fintype.card I ≤ r) (hhi : r ≤ Fintype.card B + Fintype.card D)
    (x : B ⊕ D → Fin a → ℂ) (y : B ⊕ D → Fin b → ℂ)
    (u : I → Fin e → ℂ)
    (hy : ∀ i, y (.inl (pre i)) = basisSecond (col i))
    (hind : LinearIndependent ℂ (Sum.elim (literalCarry x y)
      (fun p : {p : I × Fin b // p.2 ≠ col p.1} =>
        literalArm (fun i => x (.inl (pre i))) u p.val))) :
    ∃ d : Fin r → Fin b, ∃ z : Raw r a b c,
      Function.Injective ((literalBatchV owner slice s d).map
        (eval (supported owner slice z))).mulVec ∧
      (∀ t : Labels owner s, yAt z t.val = basisSecond (d t.val)) := by
  classical
  let active : Labels owner s ↪ Fin r := Function.Embedding.subtype _
  obtain ⟨whereOwner,hactive⟩ :=
    retain_embedding_of_owner active use (by simpa using hlo)
  obtain ⟨retain,hretain⟩ := retain_embedding_of_owner
    (pre.trans Function.Embedding.inl : I ↪ B ⊕ D) whereOwner (by simpa using hhi)
  let arm : {p : Labels owner s × Fin b // p.2 ≠ col (use p.1)} ↪
      {p : I × Fin b // p.2 ≠ col p.1} :=
    ⟨fun p => ⟨(use p.val.1,p.val.2),p.property⟩, by
      intro i j h
      have e := congrArg (fun z : {p : I × Fin b // p.2 ≠ col p.1} => z.val) h
      have ef := congrArg (fun z : I × Fin b => z.1) e
      have es := congrArg (fun z : I × Fin b => z.2) e
      exact Subtype.ext (Prod.ext (use.injective ef) es)⟩
  have hLI := retain_two_lists ((Function.Embedding.refl (Fin e)).prodMap retain) arm
    (literalCarry x y) (fun p => literalArm (fun i => x (.inl (pre i))) u p.val) hind
  have hmatch (t : Labels owner s) : retain t.val = .inl (pre (use t)) := by
    rw [show t.val = whereOwner (use t) from (hactive t).symm, hretain]
    rfl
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
          literalArm (fun i => x (.inl (pre i))) u (use p.val.1,p.val.2))) ∘
        (Equiv.sumCongr (Equiv.refl _)
          (Equiv.subtypeEquivRight (fun p => by rw [hd p.1]))) := by
      funext p
      cases p with
      | inl p => rfl
      | inr p =>
        simp only [Function.comp_apply,Equiv.sumCongr_apply,Sum.map_inr,
          Equiv.subtypeEquivRight_apply, Sum.elim_inr]
        funext k
        simp [literalArm,hmatch]
    rw [he]
    have hsel : LinearIndependent ℂ
        (Sum.elim (fun p : Fin e × Fin r => literalCarry x y (p.1,retain p.2))
          (fun p : {p : Labels owner s × Fin b // p.2 ≠ col (use p.1)} =>
            literalArm (fun i => x (.inl (pre i))) u (use p.val.1,p.val.2))) := hLI
    exact hsel.comp _ (Equiv.injective _)
  · intro t
    change y (retain t.val) = basisSecond (d t.val)
    rw [hmatch,hy,hd]

#print axioms local_witness_of_physical_roster
end
end RectangularH3.FortyEight.Mixed.Fourier129
