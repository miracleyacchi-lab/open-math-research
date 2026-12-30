import QROriginalWeakProfileV10_2039

/- SOURCE ONLY. Exact native inferred profile to the original same-peak
   consumer syntax. Isolate the cap/peak/subset/attainment fields so a
   hidden original Fintype mismatch cannot pass unnoticed. No new
   profile choice, no replacement scalar bound, no proof of the orbit. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Preserve the exact original native maximum/subset profile, without
    using its weaker B2 scalar inequality. This is the precise bridge
    to the independently accepted same-peak original 49/50 consumers. -/
theorem qrNativeProfileOfOrbit2039 {a b c r k:ℕ}
    (hr:0<r)(hab:r≤a*b)(cr:c≤r)(E0:0<a*b-r)(hk:0<k)
    (bad:¬GridSpan a b c r)
    (mark:Fin k↪Fin r)
    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)
      (R:=Fin (a-k)) (B:=Fin (b-k)) mark) :
    ∃ (mu p0 w p:ℕ) (mx:Fin (r+1)→ℕ),
      (∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,
        ((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu) ∧
      HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w ∧
      p0≤c ∧ w≤p ∧ p≤a*b-r ∧ p=a*b-r+r*w+r-mx 0 ∧
      (∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
        ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
          ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx j) ∧
      (∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
        ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
          ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx j) := by
  classical
  cases k with
  | zero => exact False.elim (lt_irrefl (0:ℕ) hk)
  | succ h =>
    let K:=Fin (h+1)
    let R:=Fin (a-(h+1))
    let B:=Fin (b-(h+1))
    let J:=Fin h
    let peer:K→J↪K:=fun i=>i.succAboveEmb
    have other (i:K)(j:J):peer i j≠i:=Fin.succAbove_ne i j
    let n:=Fintype.card ((B⊕R)⊕J)
    let e:Fin n≃((B⊕R)⊕J):=(Fintype.equivFin _).symm
    have native:=qrOriginalOrbit_B2_2039 hr hab cr E0 bad mark peer other e offer
    simp only [qrPropositionOf2039] at native
    obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,_⟩:=native
    refine ⟨mu,p0,w,p,mx,?_,?_,pc,wp,pe,fix,?_,?_⟩
    · exact cap
    · exact peak
    · exact ub
    · exact att

#print axioms qrNativeProfileOfOrbit2039
end
end RectangularH3.PaperPencil
