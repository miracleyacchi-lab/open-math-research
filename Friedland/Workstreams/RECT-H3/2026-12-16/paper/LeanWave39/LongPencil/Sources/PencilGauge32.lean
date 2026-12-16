import KernelBudget29
import WordMaxPencil32
import WordDerivative31

/-! A single maximal word controls every projected relation at the
    same marks. No smoothness of a moduli space or transversality of
    moving contact planes enters the pencil argument. -/
namespace RectangularH3.FortyEight
open Matrix MvPolynomial Module
noncomputable section
variable {r a b c H : ℕ}

def unflat32 (a b : ℕ) : (Fin b × Fin a → ℂ) →ₗ[ℂ] Pair31 a b where
  toFun v j k := v (j,k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def wordSlope32 (z : TripleMarks28 r a b c → ℂ) (v : Vel28 r a b c → ℂ) :
    Matrix (Fin b × Fin a) (Fin r ⊕ Fin r) ℂ :=
  Matrix.of fun p => Sum.elim 0 (fun i => component28 z i v p.1 p.2)

theorem word_pencil32 (u : KernelWord31 r a b c) (hk : WordKer31 u)
    (hmax : WordMax32 r a b c H) (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hm : ∀ x, Gale.rankC ((jac28 r a b c).map (eval x)) ≤
      Gale.rankC ((jac28 r a b c).map (eval z)))
    (hd : finrank ℂ (wordSpace31 u z) = r+H)
    (v : Vel28 r a b c → ℂ) (hv : v ∈ jacKernel28 z) (t : ℂ) :
    Gale.rankC ((wordMatrix31 u).map (eval z) + t • wordSlope32 z v) ≤
      Gale.rankC ((wordMatrix31 u).map (eval z)) := by
  let W := eval z ∘ u + t • v
  have hw : W ∈ jacKernel28 z :=
    (jacKernel28 z).add_mem (hk z) ((jacKernel28 z).smul_mem t hv)
  obtain ⟨w,hwe,hws,hwk⟩ := orbit_kernel31 z hr hm W hw
  have he : (wordMatrix31 u).map (eval z) + t • wordSlope32 z v =
      (wordMatrix31 w).map (eval z) := by
    apply Matrix.ext
    rintro ⟨j,k⟩ i
    cases i with
    | inl i => simp [wordSlope32,wordMatrix31]
    | inr i =>
      change sectionValue28 z (wordPoly31 u i) j k + t * component28 z i v j k =
        sectionValue28 z (wordPoly31 w i) j k
      rw [word_value31,word_value31,hwe]
      unfold W
      rw [map_add,map_smul]
      rfl
  rw [he,← word_rank31,← word_rank31,hd]
  exact hmax w z hws hwk

def projected32 (z : TripleMarks28 r a b c → ℂ) :
    (Vel28 r a b c → ℂ) →ₗ[ℂ] (Fin r → PairQ31 z) :=
  LinearMap.pi fun i => (radialSpan28 z).mkQ.comp (component28 z i)

theorem all_compatible32 (u : KernelWord31 r a b c) (hk : WordKer31 u)
    (hmax : WordMax32 r a b c H) (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hm : ∀ x, Gale.rankC ((jac28 r a b c).map (eval x)) ≤
      Gale.rankC ((jac28 r a b c).map (eval z)))
    (hd : finrank ℂ (wordSpace31 u z) = r+H)
    (v : Vel28 r a b c → ℂ) (hv : v ∈ jacKernel28 z) :
    projected32 z v ∈ compatible31 (wordSpanQ31 u z) (tangentQ31 z) (wordY31 u z) := by
  let S := wordSpanQ31 u z
  let Q := radialSpan28 z
  let A := (wordMatrix31 u).map (eval z)
  let f := S.mkQ.comp (Q.mkQ.comp (unflat32 a b))
  have hf : LinearMap.range A.mulVecLin ≤ LinearMap.ker f := by
    unfold A
    rw [word_range31]
    rintro _ ⟨X,hX,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨X,hX,rfl⟩
  obtain ⟨D,hD⟩ := pencil_descent32 A (wordSlope32 z v) (word_pencil32 u hk hmax z hr hm hd v hv) f hf
  let g := D.comp (flat28 a b)
  have hg : Q ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have e : A.col (.inl i) = flat28 a b (Radial25 (z ∘ Sum.inl) i) := by
      funext ⟨j,k⟩
      exact congrFun (congrFun (rad_value31 z i) j) k
    have e' : (wordSlope32 z v).col (.inl i) = 0 := rfl
    apply LinearMap.mem_ker.mpr
    change D (flat28 a b (Radial25 (z ∘ Sum.inl) i)) = 0
    rw [← e,hD,e',map_zero]
  refine ⟨fun i => ⟨_,in_tangent30 _ _ _,rfl⟩,Q.liftQ g hg,?_⟩
  intro i
  have e : A.col (.inr i) = flat28 a b (component28 z i (eval z ∘ u)) := by
    funext ⟨j,k⟩
    exact congrFun (congrFun (word_value31 u z i) j) k
  have h := hD (.inr i)
  rw [e] at h
  exact h

#print axioms word_pencil32
#print axioms all_compatible32
end
end RectangularH3.FortyEight


/-! At most two scalar gauges per term are lost passing from the
    literal kernel to its projected pair relations. This is applied
    to the kernel *inside* the compatible motion space. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r : ℕ}

theorem projected_relation32 (z : TripleMarks28 r a b c → ℂ)
    (u : Vel28 r a b c → ℂ) (hu : u ∈ jacKernel28 z) :
    combine31 z (projected32 z u) = 0 := by
  funext k
  rw [combine_apply31]
  have h := (Submodule.Quotient.mk_eq_zero (radialSpan28 z)).mpr
    (contracted_radial29 z _ hu (LinearMap.proj k))
  change (radialSpan28 z).mkQ (∑ i, zMark29 z i k • component28 z i u) = 0 at h
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

private theorem gauge_projection32 {U V G : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ G]
    (g : U →ₗ[ℂ] G) (P : U →ₗ[ℂ] V) (K : Submodule ℂ V)
    (hp : ∀ u, P u ∈ K) (h : ∀ u, g u = 0 → P u = 0 → u = 0) :
    finrank ℂ U ≤ finrank ℂ G + finrank ℂ K := by
  let T := g.prod (P.codRestrict K hp)
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro u hu
    have he := LinearMap.mem_ker.mp hu
    exact h u (congrArg Prod.fst he) (congrArg Subtype.val (congrArg Prod.snd he))
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_prod] at hle

set_option backward.isDefEq.respectTransparency false in
theorem kernel_gauge32 (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hT : ∀ i, LinearMap.range (pairMap28 (z ∘ Sum.inl) i) ⊓ radialSpan28 z =
      ownLine28 z i)
    (W : Submodule ℂ (Fin r → PairQ31 z)) (hW : ∀ u ∈ jacKernel28 z, projected32 z u ∈ W) :
    finrank ℂ (jacKernel28 z) ≤ 2*r + finrank ℂ (LinearMap.ker ((combine31 z).domRestrict W)) := by
  classical
  have hp (i) : ∃ (x : Fin a) (y : Fin b), Radial25 (z ∘ Sum.inl) i y x ≠ 0 := by
    by_contra! h
    exact hr.ne_zero i (funext fun y => funext fun x => h x y)
  choose x y hxy using hp
  let g : (Vel28 r a b c → ℂ) →ₗ[ℂ] ((Fin r → ℂ) × (Fin r → ℂ)) :=
    (LinearMap.pi (fun i => LinearMap.proj (i,Sum.inl (x i)))).prod
      (LinearMap.pi (fun i => LinearMap.proj (i,Sum.inr (Sum.inl (y i)))))
  let P := ((projected32 z).domRestrict (jacKernel28 z)).codRestrict W
    (fun u => hW u.val u.property)
  let F := (combine31 z).domRestrict W
  let K := LinearMap.ker F
  have hall : ∀ v : jacKernel28 z, g v.val = 0 → P v = 0 → v = 0 := by
    rintro ⟨u,hu⟩ hg he
    have hz : projected32 z u = 0 := congrArg Subtype.val he
    have hp' (i) : component28 z i u ∈ ownLine28 z i := by
      rw [← hT i]
      exact ⟨in_tangent30 z i u,(Submodule.Quotient.mk_eq_zero _).mp (congrFun hz i)⟩
    have hpair (i) := pair_zero28 z i (x i) (y i) (hxy i) u (hp' i)
      (congrFun (congrArg Prod.fst hg) i) (congrFun (congrArg Prod.snd hg) i)
    have hthird := third_zero28 z hr u hu (fun i => (hpair i).1) (fun i => (hpair i).2)
    change (⟨u,hu⟩ : jacKernel28 z) = 0
    apply Subtype.ext
    funext s
    rcases s with ⟨i,k|j|l⟩
    · exact (hpair i).1 k
    · exact (hpair i).2 j
    · exact hthird i l
  have h := gauge_projection32 (U := jacKernel28 z) (V := W)
    (G := (Fin r → ℂ) × (Fin r → ℂ)) (g.domRestrict (jacKernel28 z)) P K
    (fun u => LinearMap.mem_ker.mpr (projected_relation32 z _ u.property)) hall
  rw [finrank_prod,finrank_pi,Fintype.card_fin] at h
  simpa only [two_mul] using h

theorem kernel_charge32 (ha : 2 ≤ a+b+c) (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hT : ∀ i, LinearMap.range (pairMap28 (z ∘ Sum.inl) i) ⊓ radialSpan28 z =
      ownLine28 z i)
    (W : Submodule ℂ (Fin r → PairQ31 z)) (hW : ∀ u ∈ jacKernel28 z, projected32 z u ∈ W) :
    r*(a+b+c-2) ≤ finrank ℂ (jacImage28 z) +
      finrank ℂ (LinearMap.ker ((combine31 z).domRestrict W)) := by
  have h := kernel_gauge32 z hr hT W hW
  have he := ((jac28 r a b c).map (eval z)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_prod,Fintype.card_sum,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at he
  have eq : r * (a+(b+c)) = r*(a+b+c-2) + 2*r := by
    rw [Nat.mul_comm 2 r, ← Nat.mul_add, Nat.sub_add_cancel ha,Nat.add_assoc]
  change finrank ℂ (jacImage28 z) + finrank ℂ (jacKernel28 z) = _ at he
  omega

#print axioms projected_relation32
#print axioms kernel_gauge32
#print axioms kernel_charge32
end
end RectangularH3.FortyEight
