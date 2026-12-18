import SplitActual153

/-! A packet-local slope guard. Different packet centers already
separate the actual slopes, even when their monomials coincide. -/
namespace RectangularH3.SmallWide.Split153
open RectangularH3.Packet Filter Topology
noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]

theorem local_center_valid (center s : Fin r → ℂ) (i j : J → Fin r)
    (sep : ∀ l, j l=i l ∨ center (j l)≠center (i l) ∨ s (j l)≠s (i l)) :
    ∀ᶠ η in 𝓝[≠] (0 : ℂ), ∀ l, j l=i l ∨
      centered center s η (j l)≠centered center s η (i l) := by
  refine eventually_all.mpr fun l => ?_
  rcases sep l with hn | hd | hs
  · exact Eventually.of_forall fun _ => Or.inl hn
  · exact ((change_limit s center (i l) (j l)).eventually_ne (sub_ne_zero.mpr hd)).mono
      fun _ he => Or.inr (sub_ne_zero.mp he)
  by_cases hd : center (j l)=center (i l)
  · refine punctured_ne_zero.mono fun η hη => Or.inr (sub_ne_zero.mp ?_)
    rw [center_difference,hd,sub_self,zero_add]
    exact mul_ne_zero hη (sub_ne_zero.mpr hs)
  exact ((change_limit s center (i l) (j l)).eventually_ne (sub_ne_zero.mpr hd)).mono
    fun _ he => Or.inr (sub_ne_zero.mp he)

variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (center : Fin r → ℂ)

theorem charge_separated_local (s : Fin r → ℂ) (V : ListOf r a)
    (i : Fin r) (j : J → Fin r) (ho : ∀ l, x (j l)=x i) (hf : ∀ l, f (j l)=f i)
    (w : J → ℂ) (hw : (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z)
    (sep : ∀ l, j l=i ∨ center (j l)≠center i ∨ s (j l)≠s i) :
    (∑ l, w l • innerDrift y z s V center i (j l)) ∈ separated x y z f s V center := by
  refine ⟨fun η => ∑ l, w l • drift y z (centered center s η) (η • V) i (j l),
    tendsto_finsetSum _ (fun l _ => (drift_limit y z s V center i (j l)).const_smul (w l)),?_⟩
  filter_upwards [local_center_valid center s (fun _ => i) j sep] with η hη
  let p : Plan J x f (centered center s η) := ⟨fun _ => i,j,ho,hf,hη⟩
  exact overflow x y z f (centered center s η) (η • V) p w hw

variable (slope : ℂ → ℂ → Fin r → ℂ) (velocity : ℂ → ℂ → ListOf r a)

theorem front_splitActual_local (s : Fin r → ℂ) (p : Plan J x f s)
    (valid : ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ∀ l, p.mid l=p.eval l ∨ center (p.mid l)≠center (p.eval l) ∨
        slope ρ τ (p.mid l)≠slope ρ τ (p.eval l)) :
    front x y z f s p ≤ splitActual x y z f center slope velocity := by
  intro w hw
  refine ⟨fun _ => w,tendsto_const_nhds,?_⟩
  filter_upwards [valid] with ρ hρ
  refine ⟨fun _ => w,tendsto_const_nhds,?_⟩
  filter_upwards [hρ] with τ hτ
  refine ⟨fun _ => w,tendsto_const_nhds,?_⟩
  filter_upwards [local_center_valid center (slope ρ τ) p.eval p.mid hτ] with η hη
  let p' : Plan J x f (centered center (slope ρ τ) η) := ⟨p.eval,p.mid,p.owner,p.dest,hη⟩
  exact front_le x y z f _ (η • velocity ρ τ) p' hw

theorem genuine_double_local (i : Fin r) (j : J → Fin r)
    (ho : ∀ l, x (j l)=x i) (hf : ∀ l, f (j l)=f i)
    (w : J → ℂ) (hw : (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z)
    (normalization : ℂ → ℂ → ℂ)
    (L : ℂ → J → Ambient a b c) (out : J → Ambient a b c)
    (valid : ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ∀ l, j l=i ∨ center (j l)≠center i ∨ slope ρ τ (j l)≠slope ρ τ i)
    (inner : ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ∀ l,
      Tendsto (fun τ => normalization ρ τ •
        w l • innerDrift y z (slope ρ τ) (velocity ρ τ) center i (j l))
        (𝓝[≠] (0 : ℂ)) (𝓝 (L ρ l)))
    (outer : ∀ l, Tendsto (fun ρ => L ρ l) (𝓝[≠] (0 : ℂ)) (𝓝 (out l))) :
    (∑ l, out l) ∈ splitActual x y z f center slope velocity := by
  refine ⟨fun ρ => ∑ l, L ρ l,tendsto_finsetSum _ fun l _ => outer l,?_⟩
  filter_upwards [valid,inner] with ρ hvalid hinner
  refine ⟨fun τ => ∑ l, normalization ρ τ • w l •
    innerDrift y z (slope ρ τ) (velocity ρ τ) center i (j l),
    tendsto_finsetSum _ fun l _ => hinner l,?_⟩
  filter_upwards [hvalid] with τ hτ
  have hp := charge_separated_local x y z f center (slope ρ τ) (velocity ρ τ) i j ho hf w hw hτ
  rw [← Finset.smul_sum]
  exact (separated x y z f (slope ρ τ) (velocity ρ τ) center).smul_mem (normalization ρ τ) hp

#print axioms local_center_valid
#print axioms front_splitActual_local
#print axioms genuine_double_local
end
end RectangularH3.SmallWide.Split153
