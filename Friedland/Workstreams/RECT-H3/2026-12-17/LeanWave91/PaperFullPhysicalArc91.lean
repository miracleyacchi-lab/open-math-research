import PaperRankJet85
import PaperReassembleArc87

/-! A prescribed compatible kernel velocity is realized on the original
labels as a polynomial section of an actual affine constant-max-rank pencil. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Polynomial Matrix
variable {K I J : Type} [Field K] [Infinite K] [Fintype I] [Fintype J]

set_option maxHeartbeats 650000 in
theorem full_physical_kernel_arc91 (M N : Matrix I J K)
    (hr : ∀ t : K, (M+t•N).rank ≤ M.rank)
    (f df : J → K) (hf : M *ᵥ f = 0) (hdf : M *ᵥ df + N *ᵥ f = 0) :
    ∃ a : J → K[X],
      (∀ t : K, (M+t•N) *ᵥ (fun j => (a j).eval t) = 0) ∧
      (∀ j, (a j).eval 0 = f j) ∧
      (∀ j, (a j).derivative.eval 0 = df j) := by
  classical
  obtain ⟨r,c,hp⟩ := pivotBlock85 M
  let : Fintype (pivotRest85 r) := (inferInstance : Fintype {j : I // j ∉ Set.range r})
  let : Fintype (pivotRest85 c) := (inferInstance : Fintype {j : J // j ∉ Set.range c})
  let e := pivotPartition85 r
  let g := pivotPartition85 c
  let U := M.submatrix e g
  let V := N.submatrix e g
  let A := affineMat83 U.toBlocks₁₁ V.toBlocks₁₁
  let B := affineMat83 U.toBlocks₁₂ V.toBlocks₁₂
  let C₁ := affineMat83 U.toBlocks₂₁ V.toBlocks₂₁
  let D := affineMat83 U.toBlocks₂₂ V.toBlocks₂₂
  let p₀ : Matrix (Fin M.rank) Unit K := Matrix.of fun i _ => f (g (.inl i))
  let q₀ : Matrix (pivotRest85 c) Unit K := Matrix.of fun i _ => f (g (.inr i))
  let p₁ : Matrix (Fin M.rank) Unit K := Matrix.of fun i _ => df (g (.inl i))
  let q₁ : Matrix (pivotRest85 c) Unit K := Matrix.of fun i _ => df (g (.inr i))
  have hU : U *ᵥ (f ∘ g) = 0 := by
    rw [show U = M.submatrix e g from rfl, reindex_mulVec85, hf]
    rfl
  have hUV : U *ᵥ (df ∘ g) + V *ᵥ (f ∘ g) = 0 := by
    rw [show U = M.submatrix e g from rfl, show V = N.submatrix e g from rfl,
      reindex_mulVec85,reindex_mulVec85]
    exact funext fun i => congrFun hdf (e i)
  have h0 : jet0Mat83 A*p₀ + jet0Mat83 B*q₀ = 0 := by
    rw [show A = affineMat83 U.toBlocks₁₁ V.toBlocks₁₁ from rfl,
      show B = affineMat83 U.toBlocks₁₂ V.toBlocks₁₂ from rfl,
      (affine_jets83 _ _).1,(affine_jets83 _ _).1]
    rw [← Matrix.fromBlocks_toBlocks U, Matrix.fromBlocks_mulVec] at hU
    ext i j
    exact congrFun hU (.inl i)
  have h1 : jet1Mat83 A*p₀ + jet0Mat83 A*p₁ +
      (jet1Mat83 B*q₀+jet0Mat83 B*q₁)=0 := by
    rw [show A = affineMat83 U.toBlocks₁₁ V.toBlocks₁₁ from rfl,
      show B = affineMat83 U.toBlocks₁₂ V.toBlocks₁₂ from rfl,
      (affine_jets83 _ _).1,(affine_jets83 _ _).2,
      (affine_jets83 _ _).1,(affine_jets83 _ _).2]
    rw [← Matrix.fromBlocks_toBlocks U, ← Matrix.fromBlocks_toBlocks V,
      Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at hUV
    ext i j
    have he := congrFun hUV (.inl i)
    change (U.toBlocks₁₁ * p₁) i j + (U.toBlocks₁₂ * q₁) i j +
      ((V.toBlocks₁₁ * p₀) i j + (V.toBlocks₁₂ * q₀) i j) = 0 at he
    simp only [Matrix.add_apply, Matrix.zero_apply]
    have hm : (V.toBlocks₁₁ * p₀) i j + (U.toBlocks₁₁ * p₁) i j +
        ((V.toBlocks₁₂ * q₀) i j + (U.toBlocks₁₂ * q₁) i j) =
        (U.toBlocks₁₁ * p₁) i j + (U.toBlocks₁₂ * q₁) i j +
        ((V.toBlocks₁₁ * p₀) i j + (V.toBlocks₁₂ * q₀) i j) := by abel
    exact hm.trans he
  have hp' : (jet0Mat83 A).det ≠ 0 := by
    rw [show A = affineMat83 U.toBlocks₁₁ V.toBlocks₁₁ from rfl,(affine_jets83 _ _).1]
    exact hp
  have hb (t : K) (_h : A.det.eval t ≠ 0) :
      finrank K (LinearMap.range (blockMap83 (A.map (evalRingHom t))
        (B.map (evalRingHom t)) (C₁.map (evalRingHom t)) (D.map (evalRingHom t)))) ≤
        Fintype.card (Fin M.rank) := by
    change finrank K (LinearMap.range (blockMap83
      ((affineMat83 U.toBlocks₁₁ V.toBlocks₁₁).map (evalRingHom t))
      ((affineMat83 U.toBlocks₁₂ V.toBlocks₁₂).map (evalRingHom t))
      ((affineMat83 U.toBlocks₂₁ V.toBlocks₂₁).map (evalRingHom t))
      ((affineMat83 U.toBlocks₂₂ V.toBlocks₂₂).map (evalRingHom t)))) ≤ _
    rw [affineMat_eval84,affineMat_eval84,affineMat_eval84,affineMat_eval84]
    apply block_rank_bound85
    have he : U+t•V = (M+t•N).submatrix e g := rfl
    rw [he,Matrix.rank_submatrix,Fintype.card_fin]
    exact hr t
  obtain ⟨p,q,hpEq,hqEq,hp0,hp1,hq0,hq1⟩ :=
    realize_constant_rank_arc83 A B C₁ D hp' hb p₀ p₁ q₀ q₁ h0 h1
  let a := Sum.elim (fun i => p i ()) (fun i => q i ()) ∘ g.symm
  refine ⟨a,?_,?_,?_⟩
  · intro t
    let ev := evalRingHom t
    have hT (i : Fin M.rank) :
        (A.map ev * p.map ev) i () + (B.map ev * q.map ev) i () = 0 := by
      have he := congrArg (fun Z : Matrix (Fin M.rank) Unit K[X] => ev (Z i ())) hpEq
      change ev ((A*p) i () + (B*q) i ()) = ev 0 at he
      rw [map_add,map_zero] at he
      rw [← Matrix.map_mul, ← Matrix.map_mul]
      exact he
    have hB (i : pivotRest85 r) :
        (C₁.map ev * p.map ev) i () + (D.map ev * q.map ev) i () = 0 := by
      have he := congrArg (fun Z : Matrix (pivotRest85 r) Unit K[X] => ev (Z i ())) hqEq
      change ev ((C₁*p) i () + (D*q) i ()) = ev 0 at he
      rw [map_add,map_zero] at he
      rw [← Matrix.map_mul, ← Matrix.map_mul]
      exact he
    have ht' : (U+t•V) *ᵥ (fun i => (a (g i)).eval t) = 0 := by
      rw [← Matrix.fromBlocks_toBlocks (U+t•V), Matrix.fromBlocks_mulVec]
      funext i
      rcases i with i|i
      · have h := hT i
        rw [show A = affineMat83 U.toBlocks₁₁ V.toBlocks₁₁ from rfl,
            show B = affineMat83 U.toBlocks₁₂ V.toBlocks₁₂ from rfl,
            affineMat_eval84, affineMat_eval84] at h
        simp only [a,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Pi.add_apply,Pi.zero_apply]
        change (((U.toBlocks₁₁ + t • V.toBlocks₁₁) * p.map ev) i () +
          ((U.toBlocks₁₂ + t • V.toBlocks₁₂) * q.map ev) i ()) = 0
        exact h
      · have h := hB i
        rw [show C₁ = affineMat83 U.toBlocks₂₁ V.toBlocks₂₁ from rfl,
            show D = affineMat83 U.toBlocks₂₂ V.toBlocks₂₂ from rfl,
            affineMat_eval84, affineMat_eval84] at h
        simp only [a,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,Pi.add_apply,Pi.zero_apply]
        change (((U.toBlocks₂₁ + t • V.toBlocks₂₁) * p.map ev) i () +
          ((U.toBlocks₂₂ + t • V.toBlocks₂₂) * q.map ev) i ()) = 0
        exact h
    have he : U+t•V = (M+t•N).submatrix e g := rfl
    change (M+t•N).submatrix e g *ᵥ ((fun j => (a j).eval t) ∘ g) = 0 at ht'
    rw [reindex_mulVec85] at ht'
    exact funext fun i => by
      have hh := congrFun ht' (e.symm i)
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using hh
  · intro j
    have hg : g (g.symm j) = j := g.apply_symm_apply j
    cases he : g.symm j with
    | inl i =>
      rw [he] at hg
      simpa only [a,Function.comp_apply,he,Sum.elim_inl,p₀,Matrix.of_apply,hg,jet0Mat83,Matrix.map_apply,Polynomial.coe_evalRingHom] using
        congrArg (fun Z : Matrix (Fin M.rank) Unit K => Z i ()) hp0
    | inr i =>
      rw [he] at hg
      simpa only [a,Function.comp_apply,he,Sum.elim_inr,q₀,Matrix.of_apply,hg,jet0Mat83,Matrix.map_apply,Polynomial.coe_evalRingHom] using
        congrArg (fun Z : Matrix (pivotRest85 c) Unit K => Z i ()) hq0
  · intro j
    have hg : g (g.symm j) = j := g.apply_symm_apply j
    cases he : g.symm j with
    | inl i =>
      rw [he] at hg
      simpa only [a,Function.comp_apply,he,Sum.elim_inl,p₁,Matrix.of_apply,hg,jet1Mat83,Matrix.map_apply] using
        congrArg (fun Z : Matrix (Fin M.rank) Unit K => Z i ()) hp1
    | inr i =>
      rw [he] at hg
      simpa only [a,Function.comp_apply,he,Sum.elim_inr,q₁,Matrix.of_apply,hg,jet1Mat83,Matrix.map_apply] using
        congrArg (fun Z : Matrix (pivotRest85 c) Unit K => Z i ()) hq1

#print axioms full_physical_kernel_arc91
end RectangularH3.Paper
