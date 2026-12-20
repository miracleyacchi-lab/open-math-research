import OuterNearCommon24
import OuterNearResidueInstall

namespace RectangularH3.PaperOuter44.Receiver
open Matrix
noncomputable section

/-- The common residue arrays supply actual full-owner vectors. Group
minors and these owner vectors use the same charge array w. -/
theorem near_common_24_owners
    {M B K Kf d : ℕ} (hM : 5000≤M) (hB : M≤B)
    (hK : M≤K+6) (hd : d≤6) (hKf : Kf+d=M) :
    ∃ (s v : Fin M → ℂ) (w : Fin d → Fin M → ℂ) (Y : Fin K → Fin M → ℂ),
      Function.Injective s ∧ (∀ u, ∑ j,w u j=0) ∧
      (∀ g : Fin 24, ∃ q : CollisionIndex (nearGroup M g) (Fin d) ↪ Fin K,
        (nearGroupBlock Subtype.val q s v w Y).det ≠ 0) ∧
      ∃ (β : Fin M ⊕ Fin (B-M) ≃ Fin B)
        (U : Fin (B-Kf) → Fin B → ℂ) (p : Fin d ↪ Fin (B-Kf)),
        LinearIndependent ℂ U ∧
        ∀ u j, U (p u) (β (.inl j)) = w u j := by
  obtain ⟨s,v,w,Y,hs,hw,hall⟩ := near_common_24_source hM hK hd
  let i₀ : nearGroup M (0:Fin 24) := ⟨⟨0,by omega⟩,rfl⟩
  obtain ⟨q,hq⟩ := hall (0:Fin 24)
  have hli : LinearIndependent ℂ w := by
    apply near_residue_owner_independent (nearGroupBlock Subtype.val q s v w Y) w
      (fun i c j => ((v j-v i.val)/(s j-s i.val))*Y (q c) j) i₀ hq
    intro u i c
    simp only [nearGroupBlock,mul_assoc]
  have hc : Kf+Fintype.card (Fin d)=M := by simpa only [Fintype.card_fin] using hKf
  obtain ⟨β,U,p,hU,hp⟩ := near_install_residue_owners hB hc w hli
  refine ⟨s,v,w,Y,hs,hw,hall,β,U,p,hU,fun u j => ?_⟩
  exact (congrFun (hp u) (β (.inl j))).trans (near_residue_owner_eval _ _ _)

#print axioms near_common_24_owners
end
end RectangularH3.PaperOuter44.Receiver
