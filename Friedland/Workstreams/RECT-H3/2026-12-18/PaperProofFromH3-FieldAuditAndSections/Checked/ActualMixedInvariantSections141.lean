import ActualMixedTrueSections141

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial
open scoped BigOperators Matrix
noncomputable section
variable {r a b c k : ℕ}

def mixedStabilizer141 (s : Fin k ↪ Fin r) : Subgroup (Equiv.Perm (Fin r)) where
  carrier := {g | ∀ l, g (s l) = s l}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro f g hf hg l
    change f (g (s l)) = s l
    rw [hg l,hf l]
  inv_mem' := by
    intro g hg l
    change g.symm (s l) = s l
    exact (Equiv.symm_apply_eq g).mpr (hg l).symm

def mixedMarkHom141 (s : Fin k ↪ Fin r) :
    mixedStabilizer141 s →* Equiv.Perm (Marks r a b c) where
  toFun g := markAction a b c g.val
  map_one' := by ext j; cases j <;> rfl
  map_mul' f g := by ext j; cases j <;> rfl

/-- Prescribed true contact velocity through a common mark, using
actual Hessian/D blocks. The direction is invariant under every outside
permutation fixing the selected labels. -/
theorem trueLocalSection_invariant141 (T : ConormalWord133 r a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (z : Marks r a b c → ℂ) (s : Fin k ↪ Fin r) (t : Fin r)
    (ht : t ∈ Set.range s)
    (hfree : ∀ g : Equiv.Perm (Fin r), g ≠ 1 → z ∘ markAction a b c g ≠ z)
    (hmax : ∀ x, Gale.rankC ((trueLocalBlock141 T t).map (eval x)) ≤
      Gale.rankC ((trueLocalBlock141 T t).map (eval z)))
    (v : PairIndex a b → ℂ) (hv : v ∈ radical z (eval z ∘ T) t) :
    ∃ W : PairIndex a b ⊕ Fin c → MvPolynomial (Marks r a b c) ℂ,
      (∀ q, eval z (W (.inl q)) = v q) ∧
      (∀ x (g : Equiv.Perm (Fin r)), (∀ l, g (s l) = s l) →
        ∀ q, eval (x ∘ markAction a b c g) (W q) = eval x (W q)) ∧
      Contact.Generic (fun x =>
        ((trueLocalBlock141 T t).map (eval x)).mulVec (eval x ∘ W) = 0) := by
  classical
  let G := mixedStabilizer141 s
  let : Fintype G := Fintype.ofFinite G
  let σ := Marks r a b c
  let A : Matrix (PairIndex a b ⊕ Fin c) (PairIndex a b ⊕ Fin c) (MvPolynomial σ ℂ) :=
    trueLocalBlock141 T t
  let act : G →* Equiv.Perm σ := mixedMarkHom141 s
  obtain ⟨W,hW,hK⟩ := trueLocalSection_through141 T z t hmax v hv
  have hfreeG (g : G) (hg : g ≠ 1) : z ∘ act g ≠ z :=
    hfree g.val (fun h => hg (Subtype.ext h))
  obtain ⟨p,hp,hfix⟩ := mixedOrbitAverage_interpolates139 act z hfreeG W
  let W' := mixedOrbitAverage139 act p W
  refine ⟨W', fun q => (hp (.inl q)).trans (hW q), ?_, ?_⟩
  · intro x g hg q
    exact hfix x (⟨g,hg⟩ : G) q
  · apply (Contact.generic_forall (fun g : G => generic_mark_reindex134 hK g.val)).mono
    intro x hx
    let S := LinearMap.ker (A.map (eval x)).mulVecLin
    have hm (g : G) : (fun q => eval (x ∘ act g) (W q)) ∈ S := by
      obtain ⟨l,rfl⟩ := ht
      have h := hx g
      change ((trueLocalBlock141 T (s l)).map
        (eval (x ∘ markAction a b c g.val))).mulVec _ = 0 at h
      rw [trueLocalBlock_equivariant141 T hT x g.val (s l),g.property l] at h
      exact LinearMap.mem_ker.mpr h
    exact LinearMap.mem_ker.mp (mixedOrbitAverage_mem139 act p W x S hm)

#print axioms mixedStabilizer141
#print axioms trueLocalSection_invariant141
end
end RectangularH3.FortyEight.Mixed
