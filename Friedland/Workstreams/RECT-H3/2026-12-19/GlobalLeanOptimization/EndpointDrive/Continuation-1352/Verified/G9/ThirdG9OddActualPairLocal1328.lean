import ThirdG9OddActualPSlice1328
import ThirdG9OddActualQSlice1328
import ThirdG9OddBridgeLiteralTests1300
import ThirdG9OddPairPhysicalRange1300
import ThirdG9NormalizedPairPoint0945
import ThirdG9PairFibre0857

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
noncomputable section

/-- Two normalized witness books give one physical raw hLocal for the
actual paired bin. Both sides use the same original column labels and
target, the same collapse, and the same restored nonzero parameter. -/
theorem g9_odd_actual_pair_local1328 {a b c r u v : ℕ} {S B OP OQ EP EQ IP JP IQ JQ : Type*}
    [Fintype S] [DecidableEq B] [Fintype OP] [Fintype OQ] [Fintype EP] [Fintype EQ]
    [Fintype IP] [Fintype JP] [Fintype IQ] [Fintype JQ]
    (recv : Fin c → B) (b0 : B) (P Q : Fin c) (hne : P≠Q)
    (hP : recv P=b0) (hQ : recv Q=b0)
    (own : Fin r → Fin c) (star : Fin r → Option B) (target : Fin r → Finset (Fin c))
    (ht : ∀ i k, k∈target i → star i=some (recv k))
    (l k : S → Fin r) (rev : S → Bool) (i j : Fin r)
    (σP : Fin u ⊕ IP ≃ Fin a) (τP : Fin u ⊕ JP ≃ Fin b)
    (σQ : Fin v ⊕ IQ ≃ Fin a) (τQ : Fin v ⊕ JQ ≃ Fin b)
    (tagP : Fin u ⊕ (OP ⊕ Fin 3) ↪ Fin r) (tagQ : Fin v ⊕ (OQ ⊕ Fin 3) ↪ Fin r)
    (α : Fin u) (β : Fin v)
    (hP0 : tagP (.inr (.inr 0))=tagQ (.inl β))
    (hQ0 : tagQ (.inr (.inr 0))=tagP (.inl α))
    (hP1 : tagP (.inr (.inr 1))=j) (hQ1 : tagQ (.inr (.inr 1))=j)
    (hP2 : tagP (.inr (.inr 2))=i) (hQ2 : tagQ (.inr (.inr 2))=i)
    (brP : EP → S) (LP KP : EP → OP) (dP : EP → Bool)
    (brQ : EQ → S) (LQ KQ : EQ → OQ) (dQ : EQ → Bool)
    (hOwnP : ∀ j, own (tagP (.inl j))=P) (hOwnQ : ∀ j, own (tagQ (.inl j))=Q)
    (hLP : ∀ e, l (brP e)=tagP (.inr (.inl (LP e))))
    (hKP : ∀ e, k (brP e)=tagP (.inr (.inl (KP e))))
    (hRP : ∀ e, rev (brP e)=dP e) (hTP : ∀ e, target (l (brP e))={P})
    (hLQ : ∀ e, l (brQ e)=tagQ (.inr (.inl (LQ e))))
    (hKQ : ∀ e, k (brQ e)=tagQ (.inr (.inl (KQ e))))
    (hRQ : ∀ e, rev (brQ e)= !dQ e) (hTQ : ∀ e, target (l (brQ e))={Q})
    (eP eQ : S) (hBridge : target i={P,Q})
    (heL : l eP=i ∧ l eQ=i) (heK : k eP=j ∧ k eQ=j)
    (heR : rev eP=true ∧ rev eQ=false)
    (hRankP : ∃ w, Function.Surjective ((g9NormalizedFamily0945 (I:=IP) (J:=JP) LP KP dP).map
      (eval w)).mulVec)
    (hRankQ : ∃ w, Function.Surjective ((g9NormalizedFamily0945 (I:=JQ) (J:=IQ) LQ KQ dQ).map
      (eval w)).mulVec) :
    ∃ p : G9SameOriginalRaw0412 a b r → ℂ,
      Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target) l k rev
        {P,Q} (g9OddPairSelect1328 recv own star l b0)).map (eval p)).mulVec := by
  classical
  obtain ⟨raw,hx,hy,hGP,hGQ,hRankP',hRankQ'⟩ :=
    g9_normalized_pair_point0945 σP τP σQ τQ tagP tagQ α β (hP2.trans hQ2.symm)
      LP KP dP LQ KQ dQ hRankP hRankQ
  let x (m : Fin r) (j : Fin a) := raw (.inl (.inl (m,j)))
  let y (m : Fin r) (j : Fin b) := raw (.inl (.inr (m,j)))
  let z := fun h => raw (.inr (.inr h))
  let vel := fun h => raw (.inr (.inl h))
  let a0 := tagP (.inl α)
  let b1 := tagQ (.inl β)
  let U := G9LiteralBinColumns0857 (a:=a) (b:=b) recv own star l b0
  let sel : U → G9Col0412 a b c r S := g9OddPairSelect1328 recv own star l b0
  let g := g9LiteralMaskedExtra0857 target
  have hx' : x i=x a0 := by funext d; simpa only [x,a0,←hP2] using hx d
  have hy' : y i=y b1 := by funext d; simpa only [y,b1,←hQ2] using hy d
  have ha : i≠a0 := fun he => by
    rw [←hP2] at he
    cases tagP.injective he
  have hb : i≠b1 := fun he => by
    rw [←hQ2] at he
    cases tagQ.injective he
  have hR (o : Fin r) (ho : recv (own o)=b0) := g9_odd_pair_select_arms1328 (a:=a) (b:=b)
    recv own star l b0 o ho
  have hFirst (o : Fin r) (t : Fin a) (hh : own o∈({P,Q} : Finset (Fin c))) :
      ∃ q, sel q = .inl (o,.inl t) :=
    (hR o (by rcases Finset.mem_insert.mp hh with h|h <;>
        first | rw [h,hP] | rw [Finset.mem_singleton.mp h,hQ])).1 t
  have hSecond (a0' : Fin r) (t : Fin b) (hh : own a0'∈({P,Q} : Finset (Fin c))) :
      ∃ q, sel q = .inl (a0',.inr (.inl t)) :=
    (hR a0' (by rcases Finset.mem_insert.mp hh with h|h <;>
        first | rw [h,hP] | rw [Finset.mem_singleton.mp h,hQ])).2 t
  have hBr : star i=some b0 := by
    rw [←hP]
    apply ht
    simp [hBridge]
  let qP : U := ⟨.inr eP, by change star (l eP)=some b0; rw [heL.1]; exact hBr⟩
  let qQ : U := ⟨.inr eQ, by change star (l eQ)=some b0; rw [heL.2]; exact hBr⟩
  let M := g9PairAugment0857 {P,Q} sel x y own g l k rev i P Q vel z
  have hA (w) (h : Mᵀ.mulVec w=0) :=
    g9_odd_bridge_literal_tests1300 sel x y own g l k rev i j a0 b1 P Q hne vel z hx' hy'
      (hOwnP α) (hOwnQ β) (by simp [g,g9LiteralMaskedExtra0857,hBridge])
      (by simp [g,g9LiteralMaskedExtra0857,hBridge]) eP eQ qP qQ rfl rfl
      heL.1 heL.2 heK.1 heK.2 heR.1 heR.2 w h
      (fun o t hh => hFirst o t hh) (fun o t hh => hSecond o t hh)
  have hp (w) (h : Mᵀ.mulVec w=0) : ∀ j k, w ⟨(j,k,P),by simp⟩=0 := by
    have hh := hA w h
    exact g9_odd_actual_p_slice1328 recv b0 P Q hne hP hQ own star target ht l k rev i
      σP τP tagP brP LP KP dP hOwnP hLP hKP hRP hTP raw hGP hRankP' w h
      (by simpa only [hP0] using hh.2.2.1) (by simpa only [hP0,hP1] using hh.1)
  have hq (w) (h : Mᵀ.mulVec w=0) : ∀ j k, w ⟨(j,k,Q),by simp⟩=0 := by
    have hh := hA w h
    exact g9_odd_actual_q_slice1328 recv b0 P Q hne hP hQ own star target ht l k rev i
      σQ τQ tagQ brQ LQ KQ dQ hOwnQ hLQ hKQ hRQ hTQ raw hGQ hRankQ' w h
      (by simpa only [hQ0] using hh.2.2.2) (by simpa only [hQ0,hQ1] using hh.2.1)
  have hRank := g9_odd_pair_physical_range1300 M hp hq
  apply g9_pair_hlocal_of_augmented_zero0857 {P,Q} sel x y own g l k rev i a0 b1 P Q vel z
    (hOwnP α) (hOwnQ β) ha hb hx' hy' _ _ _ _ hRank
  · exact (hR a0 (by rw [hOwnP α,hP])).2
  · exact (hR b1 (by rw [hOwnQ β,hQ])).1
  · exact ⟨⟨.inl (i,.inr (.inr P)),congrArg some hP⟩,rfl⟩
  · exact ⟨⟨.inl (i,.inr (.inr Q)),congrArg some hQ⟩,rfl⟩

end
end RectangularH3.ThirdG9
