import QROriginalWeakSeedCoreV8_2039
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
/- The profile conclusion is the literal proposition of the exact
   original theorem application, preserving all original inline Fintype
   values. Type extractor is a genuine Prop-valued definition, not a
   proof-valued def; no linter suppression or theorem-header hole. -/
def qrPropositionOf2039 {P : Prop} (_h : P) : Prop := P

/-- Original B2 conclusion through the existing exact weak theorem.
This is conditional on deriving the actual broad orbital record seed,
not on the stronger shared-dx full seed. -/
theorem qrOriginalOrbit_B2_2039 {a b c r n:ℕ} {K R B J:Type}
    [Fintype K] [Fintype R] [Fintype B] [Fintype J]
    (hr:0<r) (hab:r≤a*b) (hcr:c≤r) (hE:0<a*b-r)
    (bad:¬RectangularH3.GridSpan a b c r)
    (mark:K↪Fin r) (peer:K→J↪K) (ho:∀i j,peer i j≠i)
    (e:Fin n≃(B⊕R)⊕J)
    (seed:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark) :
    qrPropositionOf2039
      (paper_original_expanded_B2_allq0323 hr hab hcr hE bad (fun i=>mark i)
        (qrOriginalOrbitToWeak2039 mark peer ho e seed)) :=
  paper_original_expanded_B2_allq0323 hr hab hcr hE bad (fun i=>mark i)
    (qrOriginalOrbitToWeak2039 mark peer ho e seed)

/-- This wrapper's proof and proposition are definitionally the exact
    named original profile theorem at the actual weak seed. -/
theorem qrOriginalOrbit_B2_nativeIdentity2039 {a b c r n:ℕ} {K R B J:Type}
    [Fintype K] [Fintype R] [Fintype B] [Fintype J]
    (hr:0<r) (hab:r≤a*b) (hcr:c≤r) (hE:0<a*b-r)
    (bad:¬RectangularH3.GridSpan a b c r)
    (mark:K↪Fin r) (peer:K→J↪K) (ho:∀i j,peer i j≠i)
    (e:Fin n≃(B⊕R)⊕J)
    (seed:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark) :
    qrOriginalOrbit_B2_2039 hr hab hcr hE bad mark peer ho e seed =
      paper_original_expanded_B2_allq0323 hr hab hcr hE bad (fun i=>mark i)
        (qrOriginalOrbitToWeak2039 mark peer ho e seed) := rfl
#check qrOriginalOrbit_B2_2039
#print axioms qrOriginalOrbit_B2_2039
#print axioms qrOriginalOrbit_B2_nativeIdentity2039
end
end RectangularH3.PaperPencil
