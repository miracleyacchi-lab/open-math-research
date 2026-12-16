import MovingSection28

/-! Concrete pair tangent lifts in the common marked variables. The
    selected labels may repeat, but every one must be outside the
    differentiated label set. The annihilator equations need only hold
    on a principal open, not at exceptional specializations. -/
namespace RectangularH3.FortyEight
open MvPolynomial Module
noncomputable section
variable {a b r p N : ℕ} {σ I : Type*}

theorem section_generic28 (F : I → Fin b → Fin a → MvPolynomial σ ℂ)
    (Y : Fin b → Fin a → MvPolynomial σ ℂ)
    (h : Contact.Generic (fun z => sectionValue28 z Y ∈ LinearMap.ker (sectionMap28 z F))) :
    sectionEq28 F Y := by
  intro i
  by_contra he
  have hne : Contact.Generic (fun z : σ → ℂ =>
      eval z (∑ j, ∑ k, F i j k * Y j k) ≠ 0) := ⟨_,he,fun _ hx => hx⟩
  obtain ⟨z,hz,hn⟩ := (h.and hne).nonempty
  apply hn
  simp only [map_sum,map_mul]
  exact congrFun (LinearMap.mem_ker.mp hz) i

def pairMap28 (z : Marks25 r a b → ℂ) (t : Fin r) :
    ((Fin a → ℂ) × (Fin b → ℂ)) →ₗ[ℂ] (Fin b → Fin a → ℂ) where
  toFun w j k := z (t,Sum.inr j) * w.1 k + w.2 j * z (t,Sum.inl k)
  map_add' u v := by
    funext j k
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  map_smul' u v := by
    funext j k
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def liftSection28 (t : Fin r)
    (u : Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (v : Fin b → MvPolynomial (Marks25 r a b) ℂ) :
    Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ :=
  fun j k => X (t,Sum.inr j) * u k + v j * X (t,Sum.inl k)

theorem lift_jet28 (z : Marks25 r a b → ℂ) (i t : Fin r) (j : Fin b) (ht : t ≠ i)
    (u : Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (v : Fin b → MvPolynomial (Marks25 r a b) ℂ) :
    sectionJet28 z (i,Sum.inr j) (liftSection28 t u v) ∈ LinearMap.range (pairMap28 z t) := by
  refine ⟨(fun k => eval z (pderiv (i,Sum.inr j) (u k)),
    fun k => eval z (pderiv (i,Sum.inr j) (v k))),?_⟩
  funext l k
  simp [sectionJet28,liftSection28,ht,pairMap28]
  exact mul_comm _ _

def selectedRadials28 (out : Fin N ↪ Fin r) (z : Marks25 r a b → ℂ) :
    Submodule ℂ (Fin b → Fin a → ℂ) :=
  Submodule.span ℂ (Radial25 z '' (Set.range out)ᶜ)

theorem moving_jets28 (out : Fin N ↪ Fin r)
    (t : Fin p → Fin r) (ht : ∀ l, t l ∉ Set.range out)
    (u : Fin p → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (v : Fin p → Fin b → MvPolynomial (Marks25 r a b) ℂ)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (hr : ∀ i, sectionEq28 F (radialSection28 a b i))
    (hx : ∀ l, sectionEq28 F (liftSection28 (t l) (u l) (v l)))
    (z : Marks25 r a b → ℂ) :
    OutsideMotion (selectedRadials28 out z) (LinearMap.ker (sectionMap28 z F))
      (fun l => LinearMap.range (pairMap28 z (t l)))
      (fun l => sectionValue28 z (liftSection28 (t l) (u l) (v l)))
      (fun i => Radial25 z (out i)) (fun i k => z (out i,Sum.inl k)) := by
  apply outside_motion_of_equations _ _ _ _ _ _ (sectionMap28 z F) rfl
  intro i j
  let d : Marks25 r a b := (out i, Sum.inr j)
  have hv (y : Fin r) :
      sectionDeriv28 z d F (Radial25 z y) =
        if y = out i then sectionMap28 z F (Pi.single j (fun k => z (out i,Sum.inl k))) else 0 := by
    rw [← radial_value28 z y,section_equations28 z d F _ (hr y)]
    unfold d
    rw [radial_jet28]
    split
    · rfl
    · exact map_zero _
  refine ⟨sectionDeriv28 z d F, ?_, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [hv,if_neg (show y ≠ out i from fun he => hy ⟨i,he.symm⟩)]
  · intro w
    simp only [hv,out.injective.eq_iff]
  · intro l
    refine ⟨sectionJet28 z d (liftSection28 (t l) (u l) (v l)),?_,?_⟩
    · exact lift_jet28 z (out i) (t l) j (fun he => ht l ⟨i,he.symm⟩) _ _
    · exact section_equations28 z d F _ (hx l)

#print axioms section_generic28
#print axioms lift_jet28
#print axioms moving_jets28
end
end RectangularH3.FortyEight
