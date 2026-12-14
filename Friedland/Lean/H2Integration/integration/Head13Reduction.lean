import CrossVerified

/-! Archived head-core proof, replacing the cross-check Boolean with
the exact consequence needed by the column argument. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
open Matrix GroupedCollisionGlue HeadCoreFiniteKernel
open HeadCoreSupport (crossRegion)
variable {a q h k : ℕ}

def Certificate (a q h k : ℕ) (D : Data) : Prop :=
  ∃ (U : Fin q → Matrix (Fin (nb a h)) (Fin (nl a h k)) F)
    (V : Fin q → Matrix (Fin 55) (Fin (nl a h k)) F)
    (R : Fin q → Matrix (Fin 55) (Fin (nc a h)) F)
    (Z : Matrix (Fin (nc a h)) (Fin (ns a h k) ⊕ Fin q × Fin 55) F),
    let A := fun i : Fin q => modM (localMatrix (a:=a) (h:=h) (k:=k) D i)
    let C := modM (coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D)
    (∀ i,U i * border (b:=nb a h) (c:=nc a h) (A i) = 1) ∧
    (∀ i,V i * border (b:=nb a h) (c:=nc a h) (A i) = 0) ∧
    (∀ i,V i * center (b:=nb a h) (c:=nc a h) (A i) = R i) ∧
    Z * reduced C R = 1

theorem spans_of_products (D : Data)
    (cert : Certificate a q h k D)
    (Hcross : ∀ b c : Fin q,b≠c → IsUnit
      ((crossMatrix (a:=a) (h:=h) (k:=k) D b c).map (Int.castRingHom ℂ))) :
    GenericSquareGrowth.Spans (Fin a) (Axis q h) (Point q a k) := by
  classical
  obtain ⟨U,V,R,Z,hu,hv,hr,hz⟩ := cert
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

theorem bounded_of_products (a m q h k : ℕ) (D : Data) (hm : m=q*2+h)
    (hr : SquareWidthAnchors.expected a m=q*a+k)
    (cert : Certificate a q h k D)
    (Hcross : ∀ b c : Fin q,b≠c → IsUnit
      ((crossMatrix (a:=a) (h:=h) (k:=k) D b c).map (Int.castRingHom ℂ))) :
    SquareWidthAnchors.BoundedSquare a m := by
  let eb : Axis q h ≃ Fin m := (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hm.symm))
  let er : Point q a k ≃ Fin (SquareWidthAnchors.expected a m) :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hr.symm))
  exact GenericSquareGrowth.bounded_of_spans a m
    (GenericSquareGrowth.reindex (Equiv.refl _) eb.symm er.symm
      (spans_of_products D cert Hcross))

theorem reduce13 (h : Certificate 13 8 7 17 HeadCoreAnchor13_23.data) :
    SquareWidthAnchors.BoundedSquare 13 23 :=
  bounded_of_products 13 23 8 7 17 HeadCoreAnchor13_23.data
    (by decide) (by decide) h CrossWords13.all_cross
#print axioms bounded_of_products
#print axioms reduce13
end ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
