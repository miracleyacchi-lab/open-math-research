import EchoForestCost39
import EchoForestReduced39

/-! Transfer the small test itself, including all nonzero boundary
responses. In particular the copied observations are not counted as
independent equations; they inherit the same tested response. -/
namespace RectangularH3.Wide29.Forest39
open Echo37
noncomputable section
variable {R E K Y F : Type} {q Q T : ℕ} [NeZero q] [NeZero Q] [NeZero T] [Cyclic T]
    [Fintype E] [Fintype K] [Fintype F]
    {B : Frame R E K q} {A : Frame R E (Expanded K F T) Q}
    {holes : Y → E × K} {c : K} {touch : F → K} {index : R → ZMod T}
    {g : E → Expanded K F T → ℂ} {r₀ : R}
    (I : Insert B A holes c touch index)
include I

theorem Insert.descend
    (P : Reduced A.p A.U A.C A.x A.v A.w (plugs holes T) r₀ (.inl c) g) :
    Reduced B.p B.U B.C B.x B.v B.w holes r₀ c (restrict g) := by
  have M : Blocked holes g := block holes P.blocked
  refine ⟨M.old,?_,?_,?_,?_⟩
  · intro r e
    exact (I.integral M r e).symm.trans (P.extra r e)
  · intro r h v
    obtain ⟨H,u,W⟩ := I.gaps h v
    exact (I.observe M r W).symm.trans (P.gap r H u)
  · intro r m n t
    exact (I.cross_real M r m n t).symm.trans (P.cross r m n t)
  exact (I.old_signal M (low r₀) c).symm.trans P.corner

theorem Insert.lift (S : Resolves B.p B.U B.C B.x B.v B.w holes r₀ c) :
    Resolves A.p A.U A.C A.x A.v A.w (plugs holes T) r₀ (.inl c) := by
  intro f P
  have M : Blocked holes f := block holes P.blocked
  rcases S _ (I.descend P) with H|⟨H,K'⟩
  · left
    intro e k
    rcases k with k|z
    · exact H e k
    exact M.new e z
  right
  constructor
  · intro i hi
    change A.signal f i (.inl c)≠0
    rw [I.old_signal M]
    exact H i hi
  intro k hk
  rcases k with k|⟨v,z⟩
  · change A.signal f (low r₀) (.inl k)≠0
    rw [I.old_signal M]
    exact K' k (fun e => hk (congrArg Sum.inl e))
  change A.signal f (.inl (r₀,false)) (.inr (v,z))≠0
  rw [I.new_signal M]
  exact div_ne_zero (K' (touch v) (I.away v)) (ph_ne _ _)

#print axioms Insert.descend
#print axioms Insert.lift
end
end RectangularH3.Wide29.Forest39
