import GenericMarks27
import OwnerUniform27
import FortyEightJetExit25
import Mathlib.Analysis.Real.Cardinality

/-! No outside-evaluation assumption: the pointwise open from the owner
    limit is met by one jointly independent tuple over the rationals.
    All owner and mark coordinates live in its one ambient vector space.
    The numerical test and profile-to-defect analysis remain separate. -/
namespace RectangularH3.FortyEight
open Module
variable {a b c N ρ H p w n q₀ a₀ : ℕ} {scale Kmax : ℝ}

/-- A single contradiction for the entire finite family, allowing
    the profile, numerical test and chart to depend on the marks. -/
theorem not_marked27 {I : Type*} [Finite I] (hs : Strict a b c)
    (H N ρ : I → ℕ) (budget : I → ℝ)
    (out : ∀ i, Fin (N i) ↪ Fin (expected a b c))
    (tests : ∀ i, 0 < ρ i → ρ i ≤ N i →
      ∃ (n q₀ a₀ : ℕ) (scale Kmax : ℝ),
        q₀ ≤ deficit a b c / b ∧ a₀ ≤ a ∧
        0 < scale ∧ 0 ≤ Kmax ∧ 0 < B (n+1) q₀ a₀ ∧
        (∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax) ∧
        PointTest n b q₀ a₀ (H i) (N i) (ρ i) scale Kmax (budget i)) :
    ¬ MarkedIncidence a b (expected a b c) H N ρ budget out := by
  intro hi
  let _ : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨e,he⟩ := strict_owner_limit hs H N ρ budget out hi
  let p' := count a b (deficit a b c)
  have hpa : ∀ i, p' i ≤ a := fun i => Nat.sub_le _ _
  have hop := owner_open27 ℂ p' hpa e.toEmbedding
  obtain ⟨x,⟨⟨_,exit,i,hρ,hn,S,A,hd,hr,hm,_,hinc⟩,hown⟩,hx⟩ :=
    open_independent27 (K := ℚ) (E := ℂ) (he.and hop)
  obtain ⟨n,q₀,a₀,scale,Kmax,hq,ha,hscale,hk,hB,hkq,htest⟩ := tests i hρ hn
  have hq' (j : Fin b) :
      (finrank ℂ (ownerPlane (actualOwners p' e.toEmbedding x j)) : ℝ) ≤ Kmax := by
    rw [(hown j).2]
    refine le_trans ?_ (hkq j)
    exact Nat.cast_le.mpr (by unfold p' count; omega)
  have heval := outside_uniform27 (K := ℚ) (n := n+1) p' e x hx
    (fun j => (hown j).1) (splitCut (graded S)) (out i) Kmax hq'
  exact exit q₀ hq a₀ ha n (H i) (N i) (ρ i) (hρ.trans_le hn) hρ (out i) S A hd hr hm
    scale Kmax _ hscale hk hB heval hinc htest

#print axioms not_marked27

theorem no_jets27 (hs : Strict a b c)
    (out : Fin N ↪ Fin (expected a b c))
    (C : Matrix (Fin N) (Fin ρ) (MvPolynomial (Marks25 (expected a b c) a b) ℂ))
    (hρ : 0 < ρ) (hp : p ≤ H + ρ)
    (hq : q₀ ≤ deficit a b c / b) (ha : a₀ ≤ a)
    (hscale : 0 < scale) (hk : 0 ≤ Kmax) (hB : 0 < B (n+1) q₀ a₀)
    (hkq : ∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax)
    (htest : PointTest n b q₀ a₀ H N ρ scale Kmax ((H + ρ) * w : ℕ)) :
    ¬ Contact.Generic (fun z => JetProfile25 H p w out C z ∧ RowTransport C z) := by
  intro hg
  exact not_marked27 hs _ _ _ _ _
    (fun _ _ _ => ⟨n,q₀,a₀,scale,Kmax,hq,ha,hscale,hk,hB,hkq,htest⟩)
    (marked_of_jets25 out C hρ hp hg)

#print axioms no_jets27
end RectangularH3.FortyEight
