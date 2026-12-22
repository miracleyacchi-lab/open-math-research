import X2FixedBSameMarkerH01419
import X2SameExceptionalFrame1207

namespace RectangularH3.X2
open Submodule Module LinearMap RectangularH3.X1
open scoped Classical

variable {k H F Q T C Q' S I J R : Type*} [Field k] [Infinite k]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [Fintype F] [Fintype Q] [Fintype T] [Fintype C] [Fintype Q'] [Fintype S] [Fintype I] [Fintype J] [Fintype R]
variable {WPi Wj WCj : Type*}

/-- A physical local H₀-saturation witness with the same three objects:
one fixed receiver P, one primary plane Ui, and one exceptional basic
image B′. First attach the exceptional frame to Ui and P and read B′
from its actual basic labels; then choose the stripe colouring over
that measured B′. All marks' pre-existing slopes, speeds and third
vectors are kept. The primary source Next/Out planes are constructed,
not arbitrarily assigned. -/
theorem same_marker_two_owner_H01352
    (Ui : Submodule k H) (P : H →ₗ[k] (I → k))
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hdim : finrank k Ui = finrank k (F⊕(Q⊕T)→k))
    (D : LiteralDonor0134 k F (Q⊕T) I J) (D' : LiteralDonor0134 k C (Q'⊕S) I J)
    (wp : WPi → F → k)
    (v : Wj → C → k) (vc : WCj → C → k) (s₀ : k)
    (a : R ↪ F) (b : R → F) (hb : ∀ r,b r∉Set.range a)
    (l₀ : F) (h₀ : l₀∉Set.range a)
    (t : J ↪ F)
    (hs : Function.Injective (D.slope ∘ Sum.inl))
    (hv : ∀ f,D.speed (.inl f)=D.slope (.inl f))
    (hz : ∀ j,D.z (.inl (t j))=Pi.basisFun k J j)
    (W N : Submodule k (F⊕(Q⊕T)→k))
    (hWMass : W = Submodule.span k (Set.range (fun r : R =>
      Sum.elim (massStripeW1352 a b r) (fun _ : Q⊕T => (0 : k)))))
    (dNext dOut : ℕ)
    (hW : finrank k W≤dNext) (hN : finrank k N≤dOut)
    (hNext : finrank k Ui + (dNext-finrank k W) ≤ finrank k H)
    (hOut : finrank k Ui + (dOut-finrank k N) ≤ finrank k H)
    (Wj₀ WjA WjS Sj : Submodule k (C⊕(Q'⊕S)→k)) (m : ℕ)
    (hDimj : finrank k ((C⊕(Q'⊕S)→k) ⧸ Wj₀) ≤ finrank k (H ⧸ Ui))
    (hV : finrank k (I→k) = finrank k (C⊕(Q'⊕S)→k) - m)
    (hSj : Sj≤WjS) (hSjB : Sj≤Submodule.span k
      (Set.range (fun c : C => Pi.basisFun k (C⊕(Q'⊕S)) (.inl c))))
    (hWj : Disjoint Sj Wj₀) (hAj : Disjoint Sj WjA)
    (hWL : finrank k Wj₀ + m ≤ finrank k (C⊕(Q'⊕S)→k))
    (hAL : finrank k WjA + m ≤ finrank k (C⊕(Q'⊕S)→k))
    (hSL : finrank k WjS + m ≤ finrank k (C⊕(Q'⊕S)→k))
    (hm : finrank k Sj≤m)
    (hBj : finrank k (I→k) - min (finrank k (I→k))
      (finrank k (Submodule.span k
        (Set.range (fun c : C => Pi.basisFun k (C⊕(Q'⊕S)) (.inl c)))) - finrank k Sj)
        ≤ finrank k (Option R→k)) :
    ∃ (Ψ : (F⊕(Q⊕T)→k) ≃ₗ[k] Ui) (Ji : (C⊕(Q'⊕S)→k) →ₗ[k] H)
      (Next Out : Submodule k H),
      let X := Ui.subtype.comp Ψ.toLinearMap
      let Y := fun l => P (X (Pi.basisFun k (F⊕(Q⊕T)) l))
      let Y' := fun l => P (Ji (Pi.basisFun k (C⊕(Q'⊕S)) l))
      let A := { D with y := Y }
      let A' := { D' with y := Y' }
      Function.Injective Ji ∧
      (Next.mkQ.comp X).ker=W ∧ (Out.mkQ.comp X).ker=N ∧
      (Ui.mkQ.comp Ji).ker=Wj₀ ∧ Disjoint (P.comp Ji).ker Wj₀ ∧
      (P.comp Ji).ker ⊓ WjA=⊥ ∧ (P.comp Ji).ker ⊓ WjS=Sj ∧
      Submodule.span k (Set.range (literalCoreColumn0134 A A' (massStripeW1352 a b) wp s₀ v vc)) ⊔
        Finset.univ.sup (fun c : C => (freeThirdColumn0134 (J:=J) (A'.y (.inl c))).range) = ⊤ := by
  classical
  let B := Submodule.span k (Set.range (fun c : C => Pi.basisFun k (C⊕(Q'⊕S)) (.inl c)))
  obtain ⟨J',hJ',hQi,hW',hA',hS',hB'⟩ :=
    x2_same_exceptional_frame1207 Ui P Wj₀ WjA WjS Sj B m hP hDimj
      hV hSj hSjB hWj hAj hWL hAL hSL hm
  let B' := B.map (P.comp J')
  have hquot : finrank k ((I→k) ⧸ B') ≤ finrank k (Option R→k) := by
    have hd := B'.finrank_quotient_add_finrank
    change finrank k B' = _ at hB'
    change finrank k (I→k) - min (finrank k (I→k)) (finrank k B - finrank k Sj) ≤ _ at hBj
    omega
  let A' := { D' with y := fun l => P (J' (Pi.basisFun k (C⊕(Q'⊕S)) l)) }
  let y := fun c : C => A'.y (.inl c)
  have hSpan : Submodule.span k (Set.range (fun c : (Finset.univ : Finset C) => y c)) = B' := by
    change _ = B.map (P.comp J')
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨Pi.basisFun k (C⊕(Q'⊕S)) (.inl c.val),⟨c.val,rfl⟩,rfl⟩
    · rintro ⟨_,⟨c,rfl⟩,rfl⟩
      exact ⟨⟨c,Finset.mem_univ _⟩,rfl⟩
  have hqu : finrank k ((I→k) ⧸ Submodule.span k
      (Set.range (fun c : (Finset.univ : Finset C) => A'.y (.inl c.val)))) ≤
        finrank k (Option R→k) := by
    change finrank k ((I→k) ⧸ Submodule.span k
      (Set.range (fun c : (Finset.univ : Finset C) => y c))) ≤ _
    rw [hSpan]
    exact hquot
  obtain ⟨Ψ,Next,Out,hNk,hOk,hFull⟩ :=
    fixed_B_same_marker_H01419 Ui P hP hdim D A' wp v vc s₀ a b hb l₀ h₀ t
      hs hv hz Finset.univ hqu W N hWMass dNext dOut hW hN hNext hOut
  exact ⟨Ψ,J',Next,Out,hJ',hNk,hOk,hQi,hW',hA',hS',hFull⟩

#print axioms same_marker_two_owner_H01352
end RectangularH3.X2
