import QROriginalWeakRows2039

/- Source-only exact same-peak replacement of the old native bank lemma.
   The accepted arbitrary weak-row theorem already returns the ENTIRE
   original mu,p0,w,p,mx profile. The rest is only the literal cardinality
   of the private cross roster and a signed natural-number rearrangement.
   This is not a claim that weak B2 alone closes any row. -/
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial RectangularH3.SharedSpine
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem fbWeakB2SamePeak2039 {a b c r k:ℕ}
    (hr:0<r) (rb:r≤a*b) (cr:c≤r) (E0:0<a*b-r)
    (ka:k+1≤a) (kb:k+1≤b) (bad:¬GridSpan a b c r)
    (mark:Fin (k+1)↪Fin r)
    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)
      (R:=Fin (a-(k+1))) (B:=Fin (b-(k+1))) mark) :
    ∃ (mu p0 w p:ℕ) (mx:Fin (r+1)→ℕ),
      (∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,
        ((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu) ∧
      HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w ∧
      p0≤c ∧ w≤p ∧ p≤a*b-r ∧ p=a*b-r+r*w+r-mx 0 ∧
      (∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
        ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),
          ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t) ∧
      (∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
        ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),
          ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t) ∧
      (w≤a+b-2 → 1+r*w-c*p+(k+1)*(a+b-2-w)*(p-w)≤
        p*(a*b-r-p)+(k+1)*k*(p-w)) := by
  classical
  let L:=a+b-2
  let peer : Fin (k+1)→Fin k↪Fin (k+1) :=fun i=>i.succAboveEmb
  have ho (i:Fin (k+1)) (j:Fin k):peer i j≠i:=Fin.succAbove_ne _ _
  have card: Fintype.card (Fin (L-k))=Fintype.card ((Fin (b-(k+1))⊕Fin (a-(k+1)))⊕Fin k) := by
    simp only [Fintype.card_fin,Fintype.card_sum]
    dsimp only [L]
    omega
  let equivalence : Fin (L-k)≃((Fin (b-(k+1))⊕Fin (a-(k+1)))⊕Fin k) :=
    Fintype.equivOfCardEq card
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,weak⟩:=
    qrOriginalOrbit_B2_2039 hr rb cr E0 bad mark peer ho equivalence offer
  refine ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,?_⟩
  intro wl
  let D:=1+r*w-c*p
  let G:=p-w
  let B:=p*(a*b-r-p)
  simp only [Fintype.card_fin] at weak
  change D+(k+1)*(L-k)*G≤B+(k+1)*w*G at weak
  have hk:k≤L:=by dsimp only [L];omega
  have lw:w≤L:=wl
  have e1:(k+1)*(L-k)*G+(k+1)*k*G=(k+1)*L*G:=by
    rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel hk]
  have e2:(k+1)*(L-w)*G+(k+1)*w*G=(k+1)*L*G:=by
    rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel lw]
  have aug:=Nat.add_le_add_right weak ((k+1)*k*G)
  change D+(k+1)*(L-w)*G≤B+(k+1)*k*G
  apply Nat.le_of_add_le_add_right (c:=(k+1)*w*G)
  calc
    D+(k+1)*(L-w)*G+(k+1)*w*G = D+((k+1)*(L-w)*G+(k+1)*w*G) := by ac_rfl
    _ = D+(k+1)*L*G := by rw [e2]
    _ = D+((k+1)*(L-k)*G+(k+1)*k*G) := by rw [e1]
    _ = D+(k+1)*(L-k)*G+(k+1)*k*G := by ac_rfl
    _ ≤ B+(k+1)*w*G+(k+1)*k*G := aug
    _ = B+(k+1)*k*G+(k+1)*w*G := by ac_rfl

#print axioms fbWeakB2SamePeak2039
end RectangularH3.PaperPencil
