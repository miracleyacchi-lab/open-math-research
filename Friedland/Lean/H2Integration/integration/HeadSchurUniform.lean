import HeadSchur

/-! Use only the retained equations on both sides of the Schur complement.
The number of remaining local rows may vary with the anchor. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
open Matrix GroupedCollisionGlue HeadCoreFiniteKernel
open HeadCoreSupport (crossRegion)
variable {a q h k : ℕ}

theorem spans_of_schur {r : ℕ} (D : Data)
    (cert : HeadSchur a q h k r D)
    (Hcross : ∀ b c : Fin q,b≠c → IsUnit
      ((crossMatrix (a:=a) (h:=h) (k:=k) D b c).map (Int.castRingHom ℂ))) :
    GenericSquareGrowth.Spans (Fin a) (Axis q h) (Point q a k) := by
  classical
  obtain ⟨U,V,R,Z,hu,hv,hr,hz⟩ := schur_products _ _ _ cert
  apply HeadCoreSupport.spans axisBlock pointOwner (Xc (h:=h) D) (Yc D) (Zc D)
    (supportedY D) (supportedZ D)
  · intro f H j hj
    obtain ⟨hc,hl⟩ := local_from_tests D f H
    obtain ⟨hv,hz⟩ := HeadCoreJointLift.complex_local_zero
      (coreMatrix (q:=q) D) (localMatrix D)
      (local_by_products _ _ U V R Z hu hv hr hz)
      (fun j => f (coreAt j)) (fun b j => f (borderAt b j)) hc hl
    rcases j with ⟨i,u,v⟩
    rcases u with ⟨b,u⟩|u <;> rcases v with ⟨c,v⟩|v
    · have he : b=c := by simpa [HeadCoreSupport.covered,axisBlock] using hj
      subst c
      have hh := congrFun (hz b) (brCode (i,.inl (u,.inl v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz b) (brCode (i,.inl (u,.inr v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz c) (brCode (i,.inr (u,v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun hv (crCode (i,u,v))
      simpa [coreAt] using hh
  · intro b c hbc f hsupport H
    have h0 := (Matrix.mulVec_injective_iff_isUnit.mpr (Hcross b c hbc))
      ((cross_from_test D b c f H hsupport).trans (Matrix.mulVec_zero _).symm)
    funext j
    by_cases hj : crossRegion axisBlock b c j.2.1 j.2.2
    · obtain ⟨i,rfl⟩ := cross_range b c j hj
      exact congrFun h0 i
    · exact hsupport j hj

theorem bounded_of_schur {r : ℕ} (a m q h k : ℕ) (D : Data) (hm : m=q*2+h)
    (hr : SquareWidthAnchors.expected a m=q*a+k)
    (cert : HeadSchur a q h k r D)
    (Hcross : ∀ b c : Fin q,b≠c → IsUnit
      ((crossMatrix (a:=a) (h:=h) (k:=k) D b c).map (Int.castRingHom ℂ))) :
    SquareWidthAnchors.BoundedSquare a m := by
  let eb : Axis q h ≃ Fin m := (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hm.symm))
  let er : Point q a k ≃ Fin (SquareWidthAnchors.expected a m) :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hr.symm))
  exact GenericSquareGrowth.bounded_of_spans a m
    (GenericSquareGrowth.reindex (Equiv.refl _) eb.symm er.symm
      (spans_of_schur D cert Hcross))


theorem reduced13 (h : HeadSchur 13 8 7 17 29 HeadCoreAnchor13_23.data) :
    SquareWidthAnchors.BoundedSquare 13 23 :=
  bounded_of_schur 13 23 8 7 17 HeadCoreAnchor13_23.data
    (by decide) (by decide) h CrossWords13.all_cross

#print axioms bounded_of_schur
#print axioms reduced13
end ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
