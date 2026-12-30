import QROriginalWeakRows2039
import FBOwnerRowsInImagesV3

/- Source-only: exact abstract original strong50 count, with the broad
   physical row seed in place of the stronger common-dx native bank.
   The original raw profile, upper/attainment, true-fibre theorem, and
   numerical count are unchanged. Actual owner-image and joint-injectivity
   adapters are explicit proof obligations, not synthetic directions.
   Application order matches pinned Proof38 Joint34.lean lines 194--235. -/
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial RectangularH3.SharedSpine
set_option Elab.async false
set_option maxHeartbeats 4000000

abbrev FBRaw2039 (a b c r:ℕ) := PaperRawPairVars1716 a b r (Fin (r-c)) → ℂ
abbrev FBFraw2039 (a b r:ℕ) := PaperRawFVars1716 a b r → ℂ
abbrev FBQmat2039 (a b r:ℕ) := Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ
abbrev FBMarkRows2039 (K R B:Type) (a b r:ℕ) := Matrix (HighRealRows2227 K R B) (Fin (a*b-r)) ℂ

/-- All-q actual strong50 count using the original physical profile.
The two final local implications are precisely the two proof pieces
that differ from the native shared-dx proof, while a supplied Good
family may be the actual paired-minor or the actual one-sided gain. -/
theorem fbBroadStrong50Count2039 {a b c r mu p0 w p m n qcount:ℕ}
    {K R B L:Type} [Fintype K] [Fintype R] [Fintype B] [Fintype L]
    [Fintype (HighRealRows2227 K R B)]
    [DecidableEq K] [DecidableEq (HighRealRows2227 K R B)]
    (rb:r≤a*b) (cr:c≤r) (hr:0<r) (bad:¬GridSpan a b c r)
    (pc:p0≤c) (pe:p≤a*b-r)
    (mx:Fin (r+1)→ℕ) (fix:p=a*b-r+r*w+r-mx 0)
    (mark:K↪Fin r) (idx:K→L↪HighRealRows2227 K R B)
    (left:Fintype.card L=m+w)
    (right:Fintype.card (HighRealRows2227 K R B)=Fintype.card K*m+n)
    (cc:Fintype.card (Fin p→Fin (a*b-r))=1+qcount)
    (cap:∀u:FBRaw2039 a b c r,((paperRawKernelPoly1716 a b r (Fin (r-c))).map
      ⇑(MvPolynomial.eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀ (u:FBRaw2039 a b c r) (F:FBFraw2039 a b r),paperRawPairLayer1716 mu u F→
      ∀ (t:Fin (r+1)) (s:Fin t.val↪Fin r),
      ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃ (u:FBRaw2039 a b c r) (F:FBFraw2039 a b r),paperRawPairLayer1716 mu u F∧
      ∀ (t:Fin (r+1)) (s:Fin t.val↪Fin r),
      ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (seed:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark)
    (Good:FBRaw2039 a b c r→FBFraw2039 a b r→Prop)
    (supplier:∀ q, paperKernelHit1550 (paperRawKernelPoly1716 a b r (Fin (r-c))) mu q →
      ∃u F,paperRawPairLayer1716 mu u F ∧ Good u F ∧ eval (Sum.elim u F) q≠0)
    (supOwn:∀ u F,Good u F→paperRawSupportRank1716 u F=p0 ∧
      ∀i:Fin r,paperRawOwnerRank1716 u F i=w)
    (owner:∀ (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
      (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ)
      (u:FBRaw2039 a b c r) (N:FBQmat2039 a b r) (i:K),
      ((Matrix.of fun e l=> (((qrFullOwnedPoly2039 (O:=Fin (r-c)) mark dl yl dr yr).map
        (eval u))*N) (idx i l) e):Matrix (Fin (a*b-r)) L ℂ).mulVecLin.range≤
      (N.transpose*paperRawArms2135 u (mark i)).mulVecLin.range)
    (joint:∀ (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
      (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ)
      (u:FBRaw2039 a b c r) (F:FBFraw2039 a b r) (N:FBQmat2039 a b r)
      (Label:Matrix (Fin (a*b-r)) (Fin r) ℂ),Good u F→N*Label=paperLiteralSupport1550 F→
      Function.Injective ((highJointBlockPoly2227 idx
        (((qrFullOwnedPoly2039 (O:=Fin (r-c)) mark dl yl dr yr).map (eval u))*N)).map
        (eval fun t=>Label t.1 t.2)).mulVec) :
    1+r*w-c*p+Fintype.card K*m*p ≤ p*(a*b-r-p)+Fintype.card K*w*m := by
  classical
  let E:=a*b-r
  let D:=1+r*w-c*p
  have go := paper_native_strong50_only_original_row_annihilation
    (M:=Fin m) (W:=Fin w) (N:=Fin n) (H:=Fin p) (D:=Fin D)
    (Z:=Fin (E-p)) (E:=Fin E) (Q:=Fin qcount) (O:=Fin (r-c)) (TRow:=MarkPairArm a b r)
    c p0 w mark idx ⟨⟨0,hr⟩⟩
    (by simp only [Fintype.card_fin];omega) pc (Fintype.card_fin w)
    (by simpa only [Fintype.card_fin] using left)
    (by simpa only [Fintype.card_fin] using right)
    (by simp only [Fintype.card_fin]; unfold E;omega)
    (by rw [Fintype.card_fin]; exact cc)
  simp only [Fintype.card_fin] at go
  apply go
  intro q hq
  obtain ⟨dl,yl,dr,yr,v,N0,rad0,inj0,ran0,pass⟩:=seed q hq
  let B0:=qrFullOwnedPoly2039 (O:=Fin (r-c)) mark dl yl dr yr
  obtain ⟨u,F,N,ready,layer,allp,good,inj,rad,hC⟩:=
    paper_same_raw_record_full_profile_and_mixed_gains mx cap ub att Good supplier B0 q v N0 rad0 inj0 ran0 pass
  let K0 := fun i=> (rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i * N).mulVecLin.ker
  let T0 := fun i=> N.transpose * paperRawArms2135 u i
  obtain ⟨ff,k,dim,S,old,mode,phys,mx',delta,sameS,dimP,sameF⟩:=
    paper_same_fibre_original_expanded_strong_count_data rb cr bad mx cap peak ub u F N layer
      (supOwn u F ready).1 (supOwn u F ready).2 inj rad hC allp
  refine ⟨B0.map (MvPolynomial.eval u) * N,K0,T0,paperRawGamma1716 u,ff,k,dim,S,
    good,old,mode,phys,mx',delta,sameS,?_,?_,?_,?_⟩
  · rw [fix]
    exact dimP
  · exact le_rfl
  · exact owner dl yl dr yr u N
  · exact joint dl yl dr yr u F N (paperLabelMatrix2135 K0 ff) ready sameF

#print axioms fbBroadStrong50Count2039
end RectangularH3.PaperPencil
