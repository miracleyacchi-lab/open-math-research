import ActualContactOpen133

/-! OLD_CODE_GROWTH §1: a prescribed long list of actual nonstationary
contact directions is independent modulo the radials of those labels.
The tangent word is the same for all selected labels and all openings;
in particular no independence from the other marked pairs is assumed. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators Nat
noncomputable section
variable {r a b c k : ℕ}

abbrev SelectedRadials133 (z : Marks r a b c → ℂ) (s : Fin k ↪ Fin r) :=
  span ℂ (Set.range (fun i => radial (xAt z (s i)) (yAt z (s i))))

theorem selected_radials_eq133 (z : Marks r a b c → ℂ) (s : Fin k ↪ Fin r) :
    selected (xAt z) (yAt z) (Set.range s) = SelectedRadials133 z s := by
  unfold selected
  rw [← Set.range_comp]
  rfl

theorem independent_singletons_of_tests133 (z : Marks r a b c → ℂ) (w : Word133 r a b c)
    (s : Fin k ↪ Fin r)
    (hx : ∀ i, xAt z (s i) ≠ 0)
    (hu : ∀ i, val (uRows133 w) z (s i) ∉ span ℂ {xAt z (s i)})
    (hy : ∀ i, yAt z (s i) ∉ blockers (fun t : Fin 0 => (Fin.elim0 t : Fin b → ℂ))
       (yAt z ∘ s) (val (vRows133 w) z ∘ s) i) :
    LinearIndependent ℂ (fun i =>
      (SelectedRadials133 z s).mkQ (actual z (s i) (eval z ∘ w))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hz
  have hr : (∑ i, coeff i • actual z (s i) (eval z ∘ w)) ∈ SelectedRadials133 z s := by
    have hh : (∑ i, coeff i • actual z (s i) (eval z ∘ w)) ∈
        LinearMap.ker (SelectedRadials133 z s).mkQ := by
      apply LinearMap.mem_ker.mpr
      simpa only [map_smul,map_sum] using hz
    rwa [Submodule.ker_mkQ] at hh
  obtain ⟨d,hd⟩ := (mem_span_range_iff_exists_fun ℂ).mp hr
  let X : Fin 0 → Fin a → ℂ := Fin.elim0
  let Y : Fin 0 → Fin b → ℂ := Fin.elim0
  have hX : Set.range X = ∅ := by
    ext t; simp [X]
  have hx' (i : Fin k) : (xAt z ∘ s) i ∉ span ℂ (Set.range X) := by
    simpa [hX] using hx i
  have hu' (i : Fin k) : (val (uRows133 w) z ∘ s) i ∉ span ℂ (insert ((xAt z ∘ s) i) (Set.range X)) := by
    simpa [hX] using hu i
  have he : (∑ l : Fin 0, (0 : ℂ) • lift (X l) (X l) (Y l) (Y l)) +
      (∑ i, coeff i • lift ((xAt z ∘ s) i) ((val (uRows133 w) z ∘ s) i)
        ((yAt z ∘ s) i) ((val (vRows133 w) z ∘ s) i)) =
      (∑ l : Fin 0, (0 : ℂ) • radial (X l) (Y l)) +
      (∑ i, d i • radial ((xAt z ∘ s) i) ((yAt z ∘ s) i)) := by
    simp only [zero_smul,Finset.sum_const_zero,zero_add]
    exact hd.symm
  have H := peel X Y X Y (fun l => l) (xAt z ∘ s) (val (uRows133 w) z ∘ s)
    (yAt z ∘ s) (val (vRows133 w) z ∘ s) hx' hu' hy (0 : Fin 0 → ℂ) coeff (0 : Fin 0 → ℂ) d he
  exact fun i => (H i).1

theorem singleton_second_mark_open133 (w : Word133 r a b c) (hw : WordEquivariant133 w)
    (s : Fin k ↪ Fin r) (hr : b ≤ r) (hb : 2*(k-1) < b) :
    Contact.Generic (fun z : Marks r a b c → ℂ => ∀ i,
      yAt z (s i) ∉ blockers (fun t : Fin 0 => (Fin.elim0 t : Fin b → ℂ))
       (yAt z ∘ s) (val (vRows133 w) z ∘ s) i) := by
  let ey : Fin r × Fin b ↪ Marks r a b c := ⟨fun ij => .inl (ij.1,.inr ij.2),by
    rintro ⟨i,j⟩ ⟨u,v⟩ he
    simpa using he⟩
  let empty : Fin 0 ↪ Fin r := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  have hb' : 0+2*(k-1) < Fintype.card (Fin b) := by simpa using hb
  have hY : Spanning (@yRows133 r a b c) := axes_span hr ey
  apply Contact.generic_forall
  intro i
  apply (second_axis (@markAction r a b c) yRows133 (vRows133 w)
    hY equiv_y133 (equiv_v133 w hw) empty s i
    (fun ⟨k,_⟩ => Fin.elim0 k) hb').mono
  intro z hz
  rw [val_y133] at hz
  have hE : (yAt z ∘ empty) = (fun t : Fin 0 => (Fin.elim0 t : Fin b → ℂ)) :=
    funext (fun i => Fin.elim0 i)
  rwa [hE] at hz

theorem strict_long_second_axis_room133 (h : Strict a b c) (hlong : L a b < c) :
    b ≤ expected a b c := by
  have ha := h.first
  have hab := h.ordered₁
  have he : a+b+c-2 = L a b+c := by unfold L; omega
  have hpos : 0 < a+b+c-2 := by omega
  have hB : a*b*c ≤ expected a b c * (a+b+c-2) := by
    rw [Nat.mul_comm (expected a b c)]
    exact (ceilDiv_le_iff_le_mul hpos).mp (le_rfl : expected a b c ≤ _)
  have hh : b*(a+b+c-2) ≤ a*b*c := by
    have hS : a+b+c-2 ≤ a*c := by
      rw [he]
      have h₂ : 2*c ≤ a*c := Nat.mul_le_mul_right c (by omega)
      omega
    calc
       _ ≤ b*(a*c) := Nat.mul_le_mul_left b hS
       _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right (hh.trans hB) hpos

theorem strict_actual_singletons133 (h : Strict a b c) (hc : L a b < c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (hex : ActualFirstWord132 (expected a b c) a b c)
    (s : Fin k ↪ Fin (expected a b c)) (hb : 2*(k-1) < b) :
    ∃ (w : Word133 (expected a b c) a b c) (T : ConormalWord133 (expected a b c) a b c),
      WordEquivariant133 w ∧ WordInKernel133 w ∧
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      Contact.Generic (fun z => eval z ∘ T ≠ 0 ∧ ContactWordPoint133 w z ∧
        LinearIndependent ℂ (fun i =>
          (SelectedRadials133 z s).mkQ (actual z (s i) (eval z ∘ w)))) := by
  obtain ⟨w,T,hw,hk,hTe,hTk,ho⟩ := strict_common_conormal_contact133 h hfail hex
  have hB := singleton_second_mark_open133 w hw s (strict_long_second_axis_room133 h hc) hb
  refine ⟨w,T,hw,hk,hTe,hTk,(ho.and hB).mono ?_⟩
  rintro z ⟨⟨hne,hp⟩,hy⟩
  refine ⟨hne,hp,independent_singletons_of_tests133 z w s ?_ ?_ hy⟩
  · exact fun i => (hp.1 (s i)).1
  · exact fun i => (hp.1 (s i)).2

#print axioms strict_actual_singletons133
end
end RectangularH3.FortyEight.Mixed
