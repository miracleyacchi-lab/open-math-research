import PacketFilledSection

/-! THIRD_GAP §1: omit j distinct coefficient coordinates at each
evaluation, using the entire j-dimensional full-target kernel, rather
than a single anchored kernel line. The other coordinates survive as
independently prescribable genuine coefficients. -/
namespace RectangularH3.Packet.Overflow
noncomputable section
variable {m k d : ℕ}

abbrev V97 (n : ℕ) := Fin n → ℂ

def manyAnchored97
    (R : V97 k →ₗ[ℂ] V97 m) (W : V97 d →ₗ[ℂ] V97 m)
    (anchor : Fin d ↪ Fin m) (v : V97 k) : V97 m :=
  R v - W (fun l => R v (anchor l))

theorem many_anchored_zero97
    (R : V97 k →ₗ[ℂ] V97 m) (W : V97 d →ₗ[ℂ] V97 m)
    (anchor : Fin d ↪ Fin m) (hW : ∀ u l, W u (anchor l) = u l)
    (v : V97 k) (l : Fin d) :
    manyAnchored97 R W anchor v (anchor l) = 0 := by
  simp [manyAnchored97, hW]

theorem many_anchored_right97
    (F : V97 m →ₗ[ℂ] V97 k) (R : V97 k →ₗ[ℂ] V97 m)
    (hR : ∀ v, F (R v)=v) (W : V97 d →ₗ[ℂ] V97 m) (hK : ∀ u, F (W u)=0)
    (anchor : Fin d ↪ Fin m) (v : V97 k) :
    F (manyAnchored97 R W anchor v) = v := by
  rw [manyAnchored97, map_sub, hK, sub_zero, hR]

theorem many_anchored_recovers97
    (F : V97 m →ₗ[ℂ] V97 k) (R : V97 k →ₗ[ℂ] V97 m)
    (hR : ∀ v, F (R v)=v) (W : V97 d →ₗ[ℂ] V97 m) (hK : ∀ u, F (W u)=0)
    (hker : ∀ u, F u=0 → ∃ t, u=W t)
    (anchor : Fin d ↪ Fin m) (hW : ∀ u l, W u (anchor l) = u l)
    (v : V97 m) (hv : ∀ l, v (anchor l)=0) :
    manyAnchored97 R W anchor (F v) = v := by
  let q := manyAnchored97 R W anchor (F v)
  have hq : F (q-v)=0 := by
    rw [map_sub, show F q=F v from many_anchored_right97 F R hR W hK anchor (F v), sub_self]
  obtain ⟨t,ht⟩ := hker (q-v) hq
  have ht0 : t = 0 := by
    funext l
    have he := congrFun ht (anchor l)
    rw [Pi.sub_apply, show q (anchor l) = 0 from many_anchored_zero97 R W anchor hW _ _,
      hv l, sub_self, hW] at he
    exact he.symm
  rwa [ht0,map_zero,sub_eq_zero] at ht

theorem free_unomitted97
    (F : V97 m →ₗ[ℂ] V97 k) (R : V97 k →ₗ[ℂ] V97 m)
    (hR : ∀ v, F (R v)=v) (W : V97 d →ₗ[ℂ] V97 m) (hK : ∀ u, F (W u)=0)
    (hker : ∀ u, F u=0 → ∃ t, u=W t)
    (anchor : Fin d ↪ Fin m) (hW : ∀ u l, W u (anchor l) = u l)
    {I : Type} (sel : I ↪ Fin m) (hsel : ∀ l, anchor l ∉ Set.range sel) :
    Function.Surjective (fun v : V97 k => fun j => manyAnchored97 R W anchor v (sel j)) := by
  intro val
  let u := Function.extend sel val 0
  have hu (l : Fin d) : u (anchor l)=0 := by
    simp [u, show ¬ ∃ j, sel j=anchor l from hsel l]
  refine ⟨F u,?_⟩
  funext j
  change manyAnchored97 R W anchor (F u) (sel j) = val j
  rw [many_anchored_recovers97 F R hR W hK hker anchor hW u hu]
  exact sel.injective.extend_apply val _ j

#print axioms many_anchored_recovers97
#print axioms free_unomitted97
end
end RectangularH3.Packet.Overflow
