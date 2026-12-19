import CoreFanLowTransverseLiteral311
import CoreFanRawWordRelabel308
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "A" => Arm293 a b c r

theorem literal_low_raw_transverse312 (hb : b ≤ r) (n : ℕ)
    (e : I ⊕ J ≃ Fiber293 a b c)
    (good : (A ⊕ J → ℂ) → Prop) (hg : Generic good)
    (hD : fanRawPolyDen307 (r:=r) e ≠ 0)
    (hsmall : ∀ u, good u → ∀ i,
      n + finrank ℂ (extendedLow309 Sum.inl (fanRawWord307 e) u i) ≤ b) :
    ∃ d : Fin r → ℕ, ∃ Q : ∀ i, Matrix (Fin (d i)) (Fin b) (MvPolynomial (A ⊕ J) ℂ),
      Generic (fun u => (good u ∧ eval u (fanRawPolyDen307 e) ≠ 0) ∧ ∀ i,
        ker ((Q i).map (eval u)).mulVecLin = extendedLow309 Sum.inl (fanRawWord307 e) u i ∧
        ∀ t : Fin n ↪ {j : Fin r // j ≠ i},
          LinearIndependent ℂ (fun q => ((Q i).map (eval u)).mulVecLin
            ((literalMarkOf294 (u ∘ Sum.inl)).y (t q).val))) := by
  have hd : Generic (fun u => eval u (fanRawPolyDen307 e) ≠ 0) :=
    ⟨fanRawPolyDen307 e,hD,fun _ h => h⟩
  exact literal_low_transverse311 hb n (fanRawWord307 e) _ (hg.and hd)
    (fun u π h _ j => congrFun (fan_raw_word_relabel308 e π u h.2) j)
    (fun u h => hsmall u h.1)

#print axioms literal_low_raw_transverse312
end
end RectangularH3.FortyEight.SmallWide
