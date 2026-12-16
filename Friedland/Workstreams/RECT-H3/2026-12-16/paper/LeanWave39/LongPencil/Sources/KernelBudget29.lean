import ErasedSpan29

/-! A sharp gauge count after omitting a third-axis basis. Reading
    only the remaining projected pair motions and two scalar coordinates
    per label is injective on the literal addition kernel. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r N p : ℕ}

def readMotion29 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    jacKernel28 z →ₗ[ℂ] motion29 z i :=
  (((radialSpan28 z).mkQ.comp (component28 z i)).domRestrict
    (jacKernel28 z)).codRestrict _ (fun u => ⟨_,⟨u.val,u.property,rfl⟩,rfl⟩)

theorem kernel_budget29 (z : TripleMarks28 r a b c → ℂ)
    (t : Fin p ↪ Fin r) (out : Fin N ↪ Fin r) (ho : (Set.range t)ᶜ = Set.range out)
    (ht : LinearIndependent ℂ (zMark29 z ∘ t))
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hT : ∀ i, LinearMap.range (pairMap28 (z ∘ Sum.inl) i) ⊓ radialSpan28 z =
      ownLine28 z i) :
    finrank ℂ (jacKernel28 z) ≤ 2*r + ∑ j, finrank ℂ (motion29 z (out j)) := by
  classical
  have hp (i) : ∃ (x : Fin a) (y : Fin b), Radial25 (z ∘ Sum.inl) i y x ≠ 0 := by
    by_contra! h
    exact hr.ne_zero i (funext fun y => funext fun x => h x y)
  choose x y hxy using hp
  let g : (Vel28 r a b c → ℂ) →ₗ[ℂ] ((Fin r → ℂ) × (Fin r → ℂ)) :=
    (LinearMap.pi (fun i => LinearMap.proj (i,Sum.inl (x i)))).prod
      (LinearMap.pi (fun i => LinearMap.proj (i,Sum.inr (Sum.inl (y i)))))
  let T := (g.domRestrict (jacKernel28 z)).prod
    (LinearMap.pi (fun j => readMotion29 z (out j)))
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    rintro ⟨u,hu⟩ hv
    have he := LinearMap.mem_ker.mp hv
    have hg : g u = 0 := congrArg Prod.fst he
    have hout (l) (hl : l ∉ Set.range t) : component28 z l u ∈ radialSpan28 z := by
      obtain ⟨j,rfl⟩ := (show l ∈ Set.range out by rw [← ho]; exact hl)
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact congrArg Subtype.val (congrFun (congrArg Prod.snd he) j)
    have hr' := recover_omitted29 z t ht (radialSpan28 z) le_rfl u hu hout
    have hp' (i) : component28 z i u ∈ ownLine28 z i := by
      rw [← hT i]
      exact ⟨⟨(fun k => u (i,Sum.inl k),fun j => u (i,Sum.inr (Sum.inl j))),rfl⟩,hr' i⟩
    have hpair (i) := pair_zero28 z i (x i) (y i) (hxy i) u (hp' i)
      (congrFun (congrArg Prod.fst hg) i) (congrFun (congrArg Prod.snd hg) i)
    have hz := third_zero28 z hr u hu (fun i => (hpair i).1) (fun i => (hpair i).2)
    change (⟨u,hu⟩ : jacKernel28 z) = 0
    apply Subtype.ext
    funext s
    rcases s with ⟨i,k|j|l⟩
    · exact (hpair i).1 k
    · exact (hpair i).2 j
    · exact hz i l
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_prod,finrank_prod,finrank_pi,Fintype.card_fin,finrank_pi_fintype] at h
  simpa only [two_mul] using h

theorem kernel_account29 (ha : 2 ≤ a+b+c) (z : TripleMarks28 r a b c → ℂ)
    (t : Fin p ↪ Fin r) (out : Fin N ↪ Fin r) (ho : (Set.range t)ᶜ = Set.range out)
    (ht : LinearIndependent ℂ (zMark29 z ∘ t))
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hT : ∀ i, LinearMap.range (pairMap28 (z ∘ Sum.inl) i) ⊓ radialSpan28 z =
      ownLine28 z i) :
    r*(a+b+c-2) ≤ finrank ℂ (jacImage28 z) + ∑ j, finrank ℂ (motion29 z (out j)) := by
  have h := kernel_budget29 z t out ho ht hr hT
  have he := ((jac28 r a b c).map (MvPolynomial.eval z)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_prod,Fintype.card_sum,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at he
  have eq : r * (a+(b+c)) = r*(a+b+c-2) + 2*r := by
    rw [Nat.mul_comm 2 r, ← Nat.mul_add, Nat.sub_add_cancel ha,Nat.add_assoc]
  change finrank ℂ (jacImage28 z) + finrank ℂ (jacKernel28 z) = _ at he
  omega

#print axioms kernel_budget29
#print axioms kernel_account29
end
end RectangularH3.FortyEight
