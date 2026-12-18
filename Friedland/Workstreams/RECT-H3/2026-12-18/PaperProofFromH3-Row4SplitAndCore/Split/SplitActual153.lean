import LaurentSecant153
import PacketPlain

/-! Common two-parameter SPLIT_LADDER degeneration over the previously
checked genuine packet-center, owner-pivot, and tangent limits.
Individual requested rows may choose a normalization but never choose
their own slope, color, or mark family. -/
namespace RectangularH3.SmallWide.Split153
open RectangularH3.Packet Filter Topology
noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (center : Fin r → ℂ) (slope : ℂ → ℂ → Fin r → ℂ) (velocity : ℂ → ℂ → ListOf r a)

/-- Outer ρ and then inner τ, before packet centers and earlier pivots. -/
def splitActual : Submodule ℂ (Ambient a b c) :=
  limitRows fun ρ => limitRows fun τ => separated x y z f (slope ρ τ) (velocity ρ τ) center

theorem front_splitActual (s : Fin r → ℂ) (p : Plan J x f s)
    (valid : ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ∀ j, p.mid j=p.eval j ∨ slope ρ τ (p.mid j)≠slope ρ τ (p.eval j)) :
    front x y z f s p ≤ splitActual x y z f center slope velocity := by
  intro w hw
  refine ⟨fun _ => w,tendsto_const_nhds,?_⟩
  filter_upwards [valid] with ρ hρ
  refine ⟨fun _ => w,tendsto_const_nhds,?_⟩
  filter_upwards [hρ] with τ hτ
  let p' : Plan J x f (slope ρ τ) := ⟨p.eval,p.mid,p.owner,p.dest,hτ⟩
  exact front_separated x y z f (slope ρ τ) (velocity ρ τ) p' center hw

/-- Termwise limits of one actual donor-kernel charge give its aggregate
row in the common space.  Zero center-mismatched terms and duplicate
evaluation labels are represented by the same innerDrift as the actual
tangent machinery, not by a synthetic vector of receiving rows. -/
theorem genuine_double_extract (i : Fin r) (j : J → Fin r)
    (ho : ∀ l, x (j l)=x i) (hf : ∀ l, f (j l)=f i)
    (w : J → ℂ) (hw : (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z)
    (normalization : ℂ → ℂ → ℂ)
    (L : ℂ → J → Ambient a b c) (out : J → Ambient a b c)
    (valid : ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ∀ l, j l=i ∨ slope ρ τ (j l)≠slope ρ τ i)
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
  let p : Plan J x f (slope ρ τ) := ⟨fun _ => i,j,ho,hf,hτ⟩
  have hp := charge_separated x y z f (slope ρ τ) (velocity ρ τ) p center w hw
  have h := (separated x y z f (slope ρ τ) (velocity ρ τ) center).smul_mem
    (normalization ρ τ) hp
  rw [← Finset.smul_sum]
  exact h

/-- If the literal common receiver rows span, the limit can be
unwound to one genuine complex tangent point and hence to GridSpan. -/
theorem grid_of_splitActual (h : splitActual x y z f center slope velocity=⊤) :
    GridSpan a b c r := by
  obtain ⟨ρ,_,hρ⟩ := exists_top h
  obtain ⟨τ,_,hτ⟩ := exists_top hρ
  obtain ⟨η,_,hη⟩ := exists_top hτ
  obtain ⟨θ,_,hθ⟩ := exists_top hη
  obtain ⟨δ,_,hδ⟩ := exists_top hθ
  exact grid_of_complex (complex_of_top _ y z hδ)

#print axioms genuine_double_extract
#print axioms front_splitActual
#print axioms grid_of_splitActual
end
end RectangularH3.SmallWide.Split153
