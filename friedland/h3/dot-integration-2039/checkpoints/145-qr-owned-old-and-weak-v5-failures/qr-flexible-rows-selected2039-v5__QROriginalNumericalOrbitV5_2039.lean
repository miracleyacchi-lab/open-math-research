import QROriginalWeakRowsV5_2039

/-!
Source candidate: connect the geometric *numerical* broad all-q record
to the polynomial weak seed by freezing each row's real physical
direction vectors. All raw factor assignments and marked cross entries
are explicit; no stronger common-dx hypothesis. This is a transport of
a genuine actual orbit witness, not a proof of density itself.
-/
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
noncomputable section
set_option Elab.async false

def qrRawAssign2039 {a b r:Nat} {O:Type}
    (X:Fin r→Fin a→ℂ) (Y:Fin r→Fin b→ℂ)
    (C:O→Fin r→ℂ) : QRRawS2039 a b r O→ℂ :=
  Sum.elim (Sum.elim (fun t=>X t.1 t.2) (fun t=>Y t.1 t.2)) (fun t=>C t.1 t.2)

theorem qrRawAssignX2039 {a b r:Nat} {O:Type}
    (X:Fin r→Fin a→ℂ) (Y:Fin r→Fin b→ℂ) (C:O→Fin r→ℂ) :
    paperRawX1716 (qrRawAssign2039 X Y C)=X := rfl

theorem qrRawAssignY2039 {a b r:Nat} {O:Type}
    (X:Fin r→Fin a→ℂ) (Y:Fin r→Fin b→ℂ) (C:O→Fin r→ℂ) :
    paperRawY1716 (qrRawAssign2039 X Y C)=Y := rfl

/-- The original broad physical record property, expressed without
polynomial row variables. A private row belongs to its owner's true
sum of arms; a shared row is the literal crossing tensor, unchanged. -/
def QRActualOrbitRecords2039 {a b r:Nat} {K R B:Type}
    (mark:K↪Fin r) : Prop :=
  ∀ q:MvPolynomial (HighRealRows2227 K R B×Fin (a*b-r)) ℂ,q≠0→
  ∃ (X:Fin r→Fin a→ℂ) (Y:Fin r→Fin b→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)
    (V:Matrix (HighRealRows2227 K R B) (Fin a×Fin b) ℂ),
    (SharedSpine.highRadial2135 (a:=a) (b:=b) (r:=r) X Y).rank=r ∧
    Function.Injective N.mulVec ∧
    LinearMap.range N.mulVecLin =
      LinearMap.ker (SharedSpine.highRadial2135 (a:=a) (b:=b) (r:=r) X Y).mulVecLin ∧
    (∀ (i:K) (j:B),∃ (dx:Fin a→ℂ) (dy:Fin b→ℂ),∀ t:Fin a×Fin b,
      V (.inl (i,j)) t=X (mark i) t.1*dy t.2+dx t.1*Y (mark i) t.2) ∧
    (∀ (j:R) (i:K),∃ (dx:Fin a→ℂ) (dy:Fin b→ℂ),∀t:Fin a×Fin b,
      V (.inr (.inl (j,i))) t=X (mark i) t.1*dy t.2+dx t.1*Y (mark i) t.2) ∧
    (∀ (ij:HighOff2227 K) (t:Fin a×Fin b),
      V (.inr (.inr ij)) t=X (mark ij.val.1) t.1*Y (mark ij.val.2) t.2) ∧
    MvPolynomial.eval (fun t=>(V*N) t.1 t.2) q≠0

/-- Freeze the direction coefficients selected in the actual broad
record, then evaluate the single rowwise polynomial matrix. -/
theorem qrNumericalOrbit_to_poly2039 {a b c r:Nat} {K R B:Type}
    (mark:K↪Fin r)
    (orb:QRActualOrbitRecords2039 (a:=a) (b:=b) (R:=R) (B:=B) mark) :
    QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark := by
  classical
  intro q hq
  obtain ⟨X,Y,N,V,rank,inj,ker,hL,hR,hS,ev⟩:=orb q hq
  choose dl yl el using hL
  choose dr yr er using hR
  let u := qrRawAssign2039 X Y (0:Fin (r-c)→Fin r→ℂ)
  have xeq:paperRawX1716 u=X := rfl
  have yeq:paperRawY1716 u=Y := rfl
  have eq:(qrFullOwnedPoly2039 (O:=Fin (r-c)) mark dl yl dr yr).map
        (MvPolynomial.eval u)=V := by
    ext i t
    rcases i with ib|(ri|ij)
    · rcases ib with ⟨i,b⟩
      change MvPolynomial.eval u (qrOwnerPoly2039 mark i (dl i b) (yl i b) t)=
        V (.inl (i,b)) t
      rw [qrOwnerPoly_eval2039,xeq,yeq]
      exact (el i b t).symm
    · rcases ri with ⟨x,i⟩
      change MvPolynomial.eval u (qrOwnerPoly2039 mark i (dr x i) (yr x i) t)=
        V (.inr (.inl (x,i))) t
      rw [qrOwnerPoly_eval2039,xeq,yeq]
      exact (er x i t).symm
    · change MvPolynomial.eval u (qrSharedPoly2039 mark ij.val.1 ij.val.2 t)=
        V (.inr (.inr ij)) t
      rw [qrSharedPoly_eval2039,xeq,yeq]
      exact (hS ij t).symm
  refine ⟨dl,yl,dr,yr,u,N,?_,inj,?_,?_⟩
  · rwa [xeq,yeq]
  · rwa [xeq,yeq]
  · rw [eq]
    exact ev

theorem qrNumericalOrbit_B2_2039 {a b c r n:Nat} {K R B J:Type}
    [Fintype K] [Fintype R] [Fintype B] [Fintype J]
    (hr:0<r) (hab:r≤a*b) (hcr:c≤r) (hE:0<a*b-r)
    (bad:¬RectangularH3.GridSpan a b c r)
    (mark:K↪Fin r) (peer:K→J↪K) (ho:∀i j,peer i j≠i)
    (e:Fin n≃(B⊕R)⊕J)
    (orb:QRActualOrbitRecords2039 (a:=a) (b:=b) (R:=R) (B:=B) mark) :
    ∃ mu p0 w p (mx:Fin (r+1)→ℕ),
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
      1+r*w-c*p+(Fintype.card K*n)*(p-w)≤p*(a*b-r-p)+(Fintype.card K*w)*(p-w) :=
  qrOriginalOrbit_B2_2039 hr hab hcr hE bad mark peer ho e
    (qrNumericalOrbit_to_poly2039 (c:=c) mark orb)

#print axioms qrRawAssignX2039
#print axioms qrRawAssignY2039
#print axioms qrNumericalOrbit_to_poly2039
#print axioms qrNumericalOrbit_B2_2039
end
end RectangularH3.PaperPencil
