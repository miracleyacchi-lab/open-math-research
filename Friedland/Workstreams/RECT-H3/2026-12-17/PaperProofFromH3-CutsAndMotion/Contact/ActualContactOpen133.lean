import ActualPairOpen132
import ActualPairDefect132
import ActualPairScreen132
import ActualRadialOpen132
import LinkedProjection28

/-! The first nonstationary word gives nonzero genuine contact
directions at every label on a single open. No fixed or freely chosen
contact planes: the restricted Hessians come from an actual common
Jacobian conormal, and the claim in fact holds for each such conormal. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Submodule Module
noncomputable section
variable {r a b c : ℕ}

abbrev Word133 (r a b c : ℕ) := Velocity r a b c → MvPolynomial (Marks r a b c) ℂ
abbrev ConormalWord133 (r a b c : ℕ) := TensorIndex a b c → MvPolynomial (Marks r a b c) ℂ

abbrev WordEquivariant133 (w : Word133 r a b c) :=
  ∀ (z : Marks r a b c → ℂ) g,
    eval (z ∘ markAction a b c g) ∘ w = (eval z ∘ w) ∘ velAction a b c g

abbrev WordInKernel133 (w : Word133 r a b c) :=
  ∀ (z : Marks r a b c → ℂ), ((rawJac r a b c).map (eval z)).mulVec (eval z ∘ w) = 0

abbrev FirstWitness133 (w : Word133 r a b c) :=
  ∃ (z : Marks r a b c → ℂ) (i : Fin r), xAt z i ≠ 0 ∧
    (fun j => eval z (w (i,.inl j))) ∉ span ℂ {xAt z i}

abbrev IsConormal133 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ) :=
  ((rawJac r a b c)ᵀ.map (eval z)).mulVec T = 0

abbrev ProjectedContact133 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ) (i : Fin r) :=
  (radical z T i).map (toQuot (xAt z i) (yAt z i) (allRadials z))

def xRows133 : Rows (Marks r a b c) (Fin r) (Fin a) := fun i j => X (.inl (i,.inl j))
def yRows133 : Rows (Marks r a b c) (Fin r) (Fin b) := fun i j => X (.inl (i,.inr j))
def uRows133 (w : Word133 r a b c) : Rows (Marks r a b c) (Fin r) (Fin a) :=
  fun i j => w (i,.inl j)
def vRows133 (w : Word133 r a b c) : Rows (Marks r a b c) (Fin r) (Fin b) :=
  fun i j => w (i,.inr (.inl j))

@[simp] theorem val_x133 (z : Marks r a b c → ℂ) : val xRows133 z = xAt z := by
  funext i j
  exact eval_X _
@[simp] theorem val_y133 (z : Marks r a b c → ℂ) : val yRows133 z = yAt z := by
  funext i j
  exact eval_X _

theorem equiv_x133 : Equivariant (@markAction r a b c) xRows133 := by
  intro g z i
  rw [val_x133,val_x133]
  rfl
theorem equiv_y133 : Equivariant (@markAction r a b c) yRows133 := by
  intro g z i
  rw [val_y133,val_y133]
  rfl
theorem equiv_u133 (w : Word133 r a b c) (hw : WordEquivariant133 w) :
    Equivariant (@markAction r a b c) (uRows133 w) := by
  intro g z i
  funext j
  exact congrFun (hw z g) (i,.inl j)
theorem equiv_v133 (w : Word133 r a b c) (hw : WordEquivariant133 w) :
    Equivariant (@markAction r a b c) (vRows133 w) := by
  intro g z i
  funext j
  exact congrFun (hw z g) (i,.inr (.inl j))

theorem all_first_nonradial_open133 (w : Word133 r a b c) (hw : WordEquivariant133 w)
    (hact : FirstWitness133 w) : Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∀ i, xAt z i ≠ 0 ∧ (fun j => eval z (w (i,.inl j))) ∉ span ℂ {xAt z i}) := by
  have he : ∃ z i, val xRows133 z i ≠ 0 ∧ val (uRows133 w) z i ∉ span ℂ {val xRows133 z i} := by
    obtain ⟨z,i,hx,hu⟩ := hact
    refine ⟨z,i,?_⟩
    rw [val_x133]
    exact ⟨hx,hu⟩
  have ho := Contact.generic_forall (fun i => one_nonradial (@markAction r a b c)
    xRows133 (uRows133 w) equiv_x133 (equiv_u133 w hw) he i)
  apply ho.mono
  intro z hz i
  have he := hz i
  rw [val_x133] at he
  exact he

theorem nonzero_conormal133 (z : Marks r a b c → ℂ)
    (hbad : Gale.rankC ((rawJac r a b c).map (eval z)) < a*b*c) :
    ∃ T : TensorIndex a b c → ℂ, IsConormal133 z T ∧ T ≠ 0 := by
  let M := (rawJac r a b c).map (eval z)
  let K := LinearMap.ker Mᵀ.mulVecLin
  have hdim := (Mᵀ.mulVecLin).finrank_range_add_finrank_ker
  change Mᵀ.rank + finrank ℂ K = _ at hdim
  rw [Matrix.rank_transpose] at hdim
  have ht : finrank ℂ (TensorIndex a b c → ℂ) = a*b*c := by simp [Nat.mul_assoc]
  rw [ht] at hdim
  have hK : K ≠ ⊥ := by
    intro h
    rw [h,finrank_bot,add_zero] at hdim
    change M.rank < a*b*c at hbad
    omega
  obtain ⟨T,hT,hne⟩ := (K.ne_bot_iff).mp hK
  refine ⟨T,?_,hne⟩
  change ((rawJac r a b c).map (eval z))ᵀ.mulVec T = 0
  exact LinearMap.mem_ker.mp hT

def ContactWordPoint133 (w : Word133 r a b c) (z : Marks r a b c → ℂ) : Prop :=
  (∀ i, xAt z i ≠ 0 ∧ (fun j => eval z (w (i,.inl j))) ∉ span ℂ {xAt z i}) ∧
  ∀ T, IsConormal133 z T → ∀ i,
    (allRadials z).mkQ (actual z i (eval z ∘ w)) ∈ ProjectedContact133 z T i ∧
      (allRadials z).mkQ (actual z i (eval z ∘ w)) ≠ 0

theorem simultaneous_contact_word_open133 (h : Strict a b c)
    (w : Word133 (expected a b c) a b c) (hw : WordEquivariant133 w)
    (hk : WordInKernel133 w) (hact : FirstWitness133 w) :
    Contact.Generic (ContactWordPoint133 w) := by
  have ha := h.first
  have hb := h.ordered₁
  have hr := actual_radial_open132 (c := c) (strict_radial_room132 h)
  have hm := max_rank28 (rawJac (expected a b c) a b c)
  have ht := transverse_open132 (c := c) (⟨0,by omega⟩ : Fin a) (⟨0,by omega⟩ : Fin b)
    (r := expected a b c) (strict_screen_room132 h)
  have hn := all_first_nonradial_open133 w hw hact
  apply ((hn.and hr).and (hm.and ht)).mono
  rintro z ⟨⟨hN,hR⟩,hM,hT⟩
  refine ⟨hN,?_⟩
  intro T hcon i
  have hxhy := coordinates_nonzero_of_radial132 z hR i
  exact true_survives z hM T hcon (eval z ∘ w) (hk z) i hxhy.1 hxhy.2
    (hN i).2 (allRadials z) (hT i)

theorem strict_actual_contact_word133 (h : Strict a b c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (hex : ActualFirstWord132 (expected a b c) a b c) :
    ∃ w : Word133 (expected a b c) a b c, WordEquivariant133 w ∧ WordInKernel133 w ∧
      Contact.Generic (fun z => ContactWordPoint133 w z ∧
        ∃ T : TensorIndex a b c → ℂ, IsConormal133 z T ∧ T ≠ 0) := by
  obtain ⟨w,hw,hk,hact⟩ := hex
  refine ⟨w,hw,hk,(simultaneous_contact_word_open133 h w hw hk hact).mono ?_⟩
  intro z hz
  exact ⟨hz,nonzero_conormal133 z (raw_rank_defect_of_no_grid132 hfail z)⟩

/-- A single, globally chosen invariant polynomial conormal has all the
above genuine contacts at the same marks. Its dependence on the marks
is not replaced by an independent generic tensor. -/
theorem strict_common_conormal_contact133 (h : Strict a b c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (hex : ActualFirstWord132 (expected a b c) a b c) :
    ∃ (w : Word133 (expected a b c) a b c) (T : ConormalWord133 (expected a b c) a b c),
      WordEquivariant133 w ∧ WordInKernel133 w ∧
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      Contact.Generic (fun z => eval z ∘ T ≠ 0 ∧ ContactWordPoint133 w z) := by
  obtain ⟨w,hw,hk,hopen⟩ := strict_actual_contact_word133 h hfail hex
  let r := expected a b c
  have hr := actual_radial_open132 (c := c) (strict_radial_room132 h)
  have hM := max_rank28 (rawJac r a b c)
  obtain ⟨z,⟨⟨hR,hmax⟩,_,T,ht,hne⟩⟩ :=
    ((hr.and hM).and hopen).nonempty
  obtain ⟨W,_,he,hK,hcert⟩ := triple_conormal z hR hmax T ht hne
  have hW := hcert 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  refine ⟨w,W,hw,hk,he, (fun x => kernel_eval _ _ hK x),?_⟩
  exact (hW.and hopen).mono (fun _ hh => ⟨hh.1.1,hh.2.1⟩)

#print axioms strict_actual_contact_word133
#print axioms strict_common_conormal_contact133
end
end RectangularH3.FortyEight.Mixed
