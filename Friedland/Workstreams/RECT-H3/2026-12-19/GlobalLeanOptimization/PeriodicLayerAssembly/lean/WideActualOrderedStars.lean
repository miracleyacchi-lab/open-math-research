import PacketTarget

namespace RectangularH3.Packet
open Filter Topology
noncomputable section
variable {a b c r : ℕ}

/-- Earlier owner stars appear before all later stars in the same actual
third-axis perturbation. A shared star uses a sum as its direction. -/
def wideStarPath (Z P : ListOf r c) (e : Fin r → ℕ) (η : ℂ) : ListOf r c :=
  fun i => Z i - η ^ e i • P i

def wideStarLimit (x : ListOf r a) (y : ListOf r b)
    (Z P : ListOf r c) (e : Fin r → ℕ) : Submodule ℂ (Ambient a b c) :=
  limitRows (fun η => tangentRows x y (wideStarPath Z P e η))

private theorem wide_z_zero (Z P : ListOf r c) (e : Fin r → ℕ)
    (he : ∀ i, 0 < e i) (i : Fin r) (k : Fin c) :
    Tendsto (fun η => wideStarPath Z P e η i k) (𝓝[≠] 0) (𝓝 (Z i k)) := by
  simpa [wideStarPath,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,zero_pow (he i).ne']
    using tendsto_const_nhds.sub ((punctured_tendsto.pow (e i)).mul
      (tendsto_const_nhds (x := P i k)))

theorem wide_base_le_limit (x : ListOf r a) (y : ListOf r b)
    (Z P : ListOf r c) (e : Fin r → ℕ) (he : ∀ i, 0 < e i) :
    tangentRows x y Z ≤ wideStarLimit x y Z P e := by
  rintro _ ⟨u,v,w,rfl⟩
  refine ⟨fun η => tang x y (wideStarPath Z P e η) u v w, ?_, ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro p
    simp only [tang]
    apply tendsto_finsetSum
    intro t _
    exact ((tendsto_const_nhds.mul (tendsto_const_nhds.mul (wide_z_zero Z P e he t p.2.2))).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul (wide_z_zero Z P e he t p.2.2)))).add
        tendsto_const_nhds
  · exact Eventually.of_forall fun _ => ⟨u,v,w,rfl⟩

private theorem star_box_sub (v : Coords a) (w : Coords b) (p q : Coords c) :
    box v w p - box v w q = box v w (p-q) := by
  ext k
  simp only [box,Pi.sub_apply]
  ring

private theorem star_box_smul (v : Coords a) (w : Coords b) (p : Coords c) (q : ℂ) :
    box v w (q • p) = q • box v w p := by
  ext k
  simp only [box,Pi.smul_apply,smul_eq_mul]
  ring

private theorem star_cross_limit (x : ListOf r a) (y : ListOf r b)
    (Z P : ListOf r c) (e : Fin r → ℕ) (i j : Fin r)
    (hZ : Z i = Z j) (he : e i < e j) (flip : Bool) :
    box (x (if flip then j else i)) (y (if flip then i else j)) (P i) ∈
      wideStarLimit x y Z P e := by
  let v := x (if flip then j else i)
  let w := y (if flip then i else j)
  let S := fun η => tangentRows x y (wideStarPath Z P e η)
  let f : ℂ → Ambient a b c := fun η =>
    box v w (P i) - η^(e j-e i) • box v w (P j)
  refine ⟨f, ?_, punctured_ne_zero.mono ?_⟩
  · have hp := (punctured_tendsto.pow (e j-e i)).smul
      (tendsto_const_nhds (x := box v w (P j)))
    simpa [f,zero_pow (Nat.sub_pos_of_lt he).ne',zero_smul,sub_zero]
      using tendsto_const_nhds.sub hp
  · intro η hη
    let ζ := wideStarPath Z P e η
    have hi : box v w (ζ i) ∈ S η := by
      cases flip
      · exact middle_mem x y ζ i (y j)
      · exact first_mem x y ζ i (x j)
    have hj : box v w (ζ j) ∈ S η := by
      cases flip
      · exact first_mem x y ζ j (x i)
      · exact middle_mem x y ζ j (y i)
    have hrow : box v w (ζ j) - box v w (ζ i) ∈ S η := (S η).sub_mem hj hi
    have heq : (η^e i) • f η = box v w (ζ j) - box v w (ζ i) := by
      rw [star_box_sub]
      have hp : η ^ e i * η ^ (e j - e i) = η ^ e j := by
        rw [← pow_add,Nat.add_sub_of_le he.le]
      dsimp only [f]
      rw [smul_sub,smul_smul,hp,← star_box_smul,← star_box_smul,star_box_sub]
      rw [show ζ j-ζ i = η^e i • P i-η^e j • P j by
        dsimp only [ζ,wideStarPath]
        rw [hZ]
        abel]
    rw [← heq] at hrow
    simpa only [inv_smul_smul₀ (pow_ne_zero _ hη)] using (S η).smul_mem (η^e i)⁻¹ hrow

theorem wide_ordered_pair_mem (x : ListOf r a) (y : ListOf r b)
    (Z P : ListOf r c) (e : Fin r → ℕ) (i j : Fin r)
    (hZ : Z i = Z j) (he : e i < e j) :
    box (x i) (y j) (P i) ∈ wideStarLimit x y Z P e ∧
      box (x j) (y i) (P i) ∈ wideStarLimit x y Z P e :=
  ⟨star_cross_limit x y Z P e i j hZ he false, star_cross_limit x y Z P e i j hZ he true⟩

def wideOrderedRows (x : ListOf r a) (y : ListOf r b) (Z P : ListOf r c)
    (e : Fin r → ℕ) : Submodule ℂ (Ambient a b c) :=
  tangentRows x y Z ⊔ Submodule.span ℂ {v | ∃ i j, Z i = Z j ∧ e i < e j ∧
    (v = box (x i) (y j) (P i) ∨ v = box (x j) (y i) (P i))}

/-- Discharge only the leading system. The original tangent rows of one
actual marking then span at a single nonzero parameter. -/
theorem wide_grid_of_ordered_rows (x : ListOf r a) (y : ListOf r b)
    (Z P : ListOf r c) (e : Fin r → ℕ) (he : ∀ i, 0 < e i)
    (hspan : wideOrderedRows x y Z P e = ⊤) : GridSpan a b c r := by
  have hle : wideOrderedRows x y Z P e ≤ wideStarLimit x y Z P e := by
    apply sup_le (wide_base_le_limit x y Z P e he)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,hZ,he',rfl|rfl⟩
    · exact (wide_ordered_pair_mem x y Z P e i j hZ he').1
    · exact (wide_ordered_pair_mem x y Z P e i j hZ he').2
  rw [hspan] at hle
  obtain ⟨η,_,ht⟩ := exists_top (top_unique hle)
  exact grid_of_complex (complex_of_top x y (wideStarPath Z P e η) ht)

#print axioms wide_ordered_pair_mem
#print axioms wide_grid_of_ordered_rows
end
end RectangularH3.Packet
