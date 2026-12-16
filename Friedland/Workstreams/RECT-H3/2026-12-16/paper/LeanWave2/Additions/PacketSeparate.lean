import PacketTarget

/-!
# Separating packet centers while retaining all full pivots

Every pair in a plan remains available for cancellation, including
cross-packet pairs. Only their next order rows disappear. A third limit
lifts through the earlier two to actual affine tangent spaces.
-/
namespace RectangularH3.Packet

open Filter Topology

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s : Fin r → ℂ) (V : ListOf r a) (p : Plan J x f s) (d : Fin r → ℂ)

def centered (d s : Fin r → ℂ) (η : ℂ) : Fin r → ℂ := fun i => d i + η * s i

theorem center_difference (η : ℂ) (i j : Fin r) :
    centered d s η j - centered d s η i = (d j - d i) + η * (s j - s i) := by
  unfold centered
  ring

theorem change_limit (i j : Fin r) :
    Tendsto (fun η => centered d s η j - centered d s η i)
      (𝓝[≠] (0 : ℂ)) (𝓝 (d j - d i)) := by
  simp_rw [center_difference]
  simpa only [zero_mul,add_zero] using
    (tendsto_const_nhds (x := d j-d i)).add
      (punctured_tendsto.mul (tendsto_const_nhds (x := s j-s i)))

theorem valid_centers :
    ∀ᶠ η in 𝓝[≠] (0 : ℂ), ∀ q : J, p.mid q = p.eval q ∨
      centered d s η (p.mid q) ≠ centered d s η (p.eval q) := by
  refine eventually_all.mpr fun q => ?_
  rcases p.slope q with h | h
  · exact Eventually.of_forall fun _ => .inl h
  by_cases hd : d (p.mid q) = d (p.eval q)
  · refine punctured_ne_zero.mono fun η hη => .inr (sub_ne_zero.mp ?_)
    rw [center_difference,hd,sub_self,zero_add]
    exact mul_ne_zero hη (sub_ne_zero.mpr h)
  exact ((change_limit s d (p.eval q) (p.mid q)).eventually_ne (sub_ne_zero.mpr hd)).mono
    fun _ ht => .inr (sub_ne_zero.mp ht)

open Classical in
def innerDrift (i j : Fin r) : Ambient a b c :=
  if d j = d i then drift y z s V i j else 0

theorem drift_limit (i j : Fin r) :
    Tendsto (fun η => drift y z (centered d s η) (η • V) i j)
      (𝓝[≠] (0 : ℂ)) (𝓝 (innerDrift y z s V d i j)) := by
  classical
  by_cases hd : d j = d i
  · refine tendsto_const_nhds.congr' (punctured_ne_zero.mono fun η hη => ?_)
    simp only [innerDrift,if_true,drift,center_difference,hd,sub_self,zero_add,
      Pi.smul_apply,← smul_sub,box_smul,mul_inv_rev,mul_smul,inv_smul_smul₀ hη]
  simp only [innerDrift,if_neg hd,drift,Pi.smul_apply,← smul_sub,box_smul]
  have hl := ((change_limit s d i j).inv₀ (sub_ne_zero.mpr hd)).smul
    (punctured_tendsto.smul (tendsto_const_nhds (x := box (V j-V i) (y j) (z i))))
  simpa only [zero_smul,smul_zero] using hl

def innerMap (p : Plan J x f s) : (J → ℂ) →ₗ[ℂ] Ambient a b c :=
  rowMap fun q => innerDrift y z s V d (p.eval q) (p.mid q)

def separated : Submodule ℂ (Ambient a b c) :=
  limitRows fun η => transfer x y z f (centered d s η) (η • V)

theorem front_separated : front x y z f s p ≤ separated x y z f s V d := by
  intro w hw
  refine ⟨fun _ => w,tendsto_const_nhds,?_⟩
  refine (valid_centers x f s p d).mono fun η hη => ?_
  let p' : Plan J x f (centered d s η) := ⟨p.eval,p.mid,p.owner,p.dest,hη⟩
  exact front_le x y z f _ (η • V) p' hw

theorem charge_separated (u : J → ℂ) (hu : u ∈ charges x y z f s p) :
    innerMap x y z f s V d p u ∈ separated x y z f s V d := by
  refine ⟨fun η => ∑ q, u q • drift y z (centered d s η) (η • V) (p.eval q) (p.mid q),?_,?_⟩
  · change Tendsto _ _ (𝓝 (∑ q, u q • innerDrift y z s V d (p.eval q) (p.mid q)))
    exact tendsto_finsetSum _ fun q _ => (drift_limit y z s V d _ _).const_smul (u q)
  refine (valid_centers x f s p d).mono fun η hη => ?_
  let p' : Plan J x f (centered d s η) := ⟨p.eval,p.mid,p.owner,p.dest,hη⟩
  exact overflow x y z f _ (η • V) p' u hu

def packed (p : Plan J x f s) : Submodule ℂ (Ambient a b c) :=
  front x y z f s p ⊔ (charges x y z f s p).map (innerMap x y z f s V d p)

theorem packed_le : packed x y z f s V d p ≤ separated x y z f s V d := by
  refine sup_le (front_separated x y z f s V p d) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact charge_separated x y z f s V p d u hu

theorem grid_of_packed (h : packed x y z f s V d p = ⊤) : GridSpan a b c r := by
  have ht : separated x y z f s V d = ⊤ := top_unique (h ▸ packed_le x y z f s V p d)
  obtain ⟨η,_,hη⟩ := exists_top ht
  obtain ⟨θ,_,hθ⟩ := exists_top hη
  obtain ⟨δ,_,hδ⟩ := exists_top hθ
  exact grid_of_complex (complex_of_top _ y z hδ)

end

#print axioms drift_limit
#print axioms charge_separated
#print axioms grid_of_packed

end RectangularH3.Packet
