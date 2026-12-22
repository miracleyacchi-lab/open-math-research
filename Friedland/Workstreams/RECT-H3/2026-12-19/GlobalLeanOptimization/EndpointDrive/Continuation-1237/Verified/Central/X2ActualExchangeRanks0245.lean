import X2ActualExchangeSets0245
import X2NativeRadoConsume0245
import X1WitnessedRankEnvelope0113

namespace RectangularH3.X2
open RectangularH3.X1 Module
variable {K G I J : Type*} [Field K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

/-- The actual adjacent exchange on one original roster produces the
submodules required by the accepted X.1 envelope. No rank-concavity or
abstract exchange witness is separately assumed. -/
theorem literal_rank_exchange0245
    (A : X2RawReceiver0134 K G I J B Q T W WP WC) (i j : G)
    (roster : Finset (rawBasic0134 (B:=B))) (f : (G→ℕ)→ℕ)
    (hProfile : ∀ s,s⊆roster → literalAugProfile0245 A i j s=f (ownerCounts0113 Sigma.fst s))
    (x : G→ℕ) (u : G) (a : ℕ)
    (h : ∀ v,Function.update x u (a+2) v≤ownerCounts0113 Sigma.fst roster v) :
    let H0 := Submodule.span K (Set.range (A.core i j))
    ∃ P Q U T : Submodule K (I×J→K), P⊔Q=U ∧ T≤P⊓Q ∧
      finrank K P=finrank K H0+f (Function.update x u (a+1)) ∧
      finrank K Q=finrank K H0+f (Function.update x u (a+1)) ∧
      finrank K U=finrank K H0+f (Function.update x u (a+2)) ∧
      finrank K T=finrank K H0+f (Function.update x u a) := by
  obtain ⟨s,l,m,hs,hL,hM,_,_,_,hc,hcl,hcm,hclm⟩ := actual_roster_exchange0245 roster x u a h
  let S (l : rawBasic0134 (B:=B)) : Submodule K (I×J→K) := (freeThirdColumn0134 (A.freeBasicY l)).range
  let H0 := Submodule.span K (Set.range (A.core i j))
  let H (t : Finset (rawBasic0134 (B:=B))) : Submodule K (I×J→K) := H0 ⊔ (t.sup S)
  have hdim (t : Finset (rawBasic0134 (B:=B))) (ht : t⊆roster) :
      finrank K ↑(H t)=finrank K H0+f (ownerCounts0113 Sigma.fst t) := by
    rw [← hProfile t ht, literal_profile_quotient_read0245,finite_sup_map_mkQ0113]
    change finrank K ↑(H0 ⊔ t.sup S) = finrank K H0 + finrank K ↑((t.sup S).map H0.mkQ)
    rw [sup_comm,← quotient_rank_add_base0113, Nat.add_comm]
  have hls : insert l s⊆roster := Finset.insert_subset hL hs
  have hms : insert m s⊆roster := Finset.insert_subset hM hs
  have hlms : insert l (insert m s)⊆roster := Finset.insert_subset hL hms
  refine ⟨H (insert l s),H (insert m s),H (insert l (insert m s)),H s,?_,?_,?_,?_,?_,?_⟩
  · simp [H,Finset.sup_insert,sup_left_comm]
  · exact le_inf (sup_le_sup_left
        (Finset.sup_mono (Finset.subset_insert _ _) : s.sup S≤(insert l s).sup S) _)
      (sup_le_sup_left
        (Finset.sup_mono (Finset.subset_insert _ _) : s.sup S≤(insert m s).sup S) _)
  · rw [hdim _ hls,hcl]
  · rw [hdim _ hms,hcm]
  · rw [hdim _ hlms,hclm]
  · rw [hdim _ hs,hc]

#print axioms literal_rank_exchange0245
end RectangularH3.X2
