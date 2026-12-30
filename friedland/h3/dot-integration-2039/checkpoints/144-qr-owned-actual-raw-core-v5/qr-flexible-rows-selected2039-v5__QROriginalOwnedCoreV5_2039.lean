import SelectedActualFlexibleV4Core2039

/-!
SOURCE CANDIDATE: The original broad arm-preserving orbit feeds exactly
the accepted weak B2 row interface. Each private row may have its own
frozen two direction vectors; no common-dx strong alias bank asserted.
All project declarations below use the recovered original raw types.
No execution until the exact selected providers/import closure is ready.
-/
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Literal computational spelling of the recovered original raw index.
The two type identities immediately below are definitional `rfl`, not
new assumptions or a replacement kernel. Avoid semireducible aliases
inside ring/Matrix.map instance inference. -/
abbrev QRRawS2039 (a b r:ℕ) (O:Type) :=
  ((Fin r×Fin a) ⊕ (Fin r×Fin b)) ⊕ (O×Fin r)
abbrev QRRawP2039 (a b r:ℕ) (O:Type) := MvPolynomial (QRRawS2039 a b r O) ℂ

theorem qrRawIndexIdentity2039 (a b r:ℕ) (O:Type) :
    QRRawS2039 a b r O=HighS2135 a b r O := rfl

theorem qrRawPolynomialIdentity2039 (a b r:ℕ) (O:Type) :
    QRRawP2039 a b r O=HighP2135 a b r O := rfl

/-- Literal true left+right physical arm. Each private row has its own
frozen two real direction vectors. -/
def qrOwnerPoly2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i:K) (dx:Fin a→ℂ) (dy:Fin b→ℂ) :
    (Fin a×Fin b)→QRRawP2039 a b r O :=
  fun t=>X ((.inl (.inl (mark i,t.1))):QRRawS2039 a b r O)*C (dy t.2)+
    C (dx t.1)*X ((.inl (.inr (mark i,t.2))):QRRawS2039 a b r O)

/-- Literal shared cross tensor (unchanged by private direction choices). -/
def qrSharedPoly2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K) :
    (Fin a×Fin b)→QRRawP2039 a b r O :=
  fun t=>X ((.inl (.inl (mark i,t.1))):QRRawS2039 a b r O)*
    X ((.inl (.inr (mark j,t.2))):QRRawS2039 a b r O)

/-- Verify the chosen concrete computational spelling agrees exactly
with the recovered native polynomial arms. -/
theorem qrOwnerPoly_nativeIdentity2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i:K) (dx:Fin a→ℂ) (dy:Fin b→ℂ) (t:Fin a×Fin b) :
    qrOwnerPoly2039 (O:=O) mark i dx dy t =
      (show QRRawP2039 a b r O from
        high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
          mark (fun _ _=>dy) (fun _=>dx) (.inl (i,())) t)+
      (show QRRawP2039 a b r O from
        high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
          mark (fun _ _=>dy) (fun _=>dx) (.inr (.inl ((),i))) t) := rfl

theorem qrSharedPoly_nativeIdentity2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K) (t:Fin a×Fin b) :
    qrSharedPoly2039 (O:=O) mark i j t =
      (show QRRawP2039 a b r O from
        high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
          mark (fun _ _=>0) (fun _=>0) (.inr (.inr (i,j))) t) := rfl

theorem qrOwnerPoly_eval2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i:K) (dx:Fin a→ℂ) (dy:Fin b→ℂ)
    (u:QRRawS2039 a b r O→ℂ) (t:Fin a×Fin b) :
    MvPolynomial.eval u (qrOwnerPoly2039 mark i dx dy t)=
      paperRawX1716 u (mark i) t.1*dy t.2+
      dx t.1*paperRawY1716 u (mark i) t.2 := by
  change MvPolynomial.eval u
    (X ((.inl (.inl (mark i,t.1))):QRRawS2039 a b r O)*C (dy t.2)+
      C (dx t.1)*X ((.inl (.inr (mark i,t.2))):QRRawS2039 a b r O)) =
    u (.inl (.inl (mark i,t.1)))*dy t.2+dx t.1*u (.inl (.inr (mark i,t.2)))
  rw [MvPolynomial.eval_add,MvPolynomial.eval_mul,MvPolynomial.eval_mul,
    MvPolynomial.eval_X,MvPolynomial.eval_C,MvPolynomial.eval_C,MvPolynomial.eval_X]

theorem qrSharedPoly_eval2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K) (u:QRRawS2039 a b r O→ℂ) (t:Fin a×Fin b) :
    MvPolynomial.eval u (qrSharedPoly2039 mark i j t)=
      paperRawX1716 u (mark i) t.1*paperRawY1716 u (mark j) t.2 := by
  change MvPolynomial.eval u
    (X ((.inl (.inl (mark i,t.1))):QRRawS2039 a b r O)*
      X ((.inl (.inr (mark j,t.2))):QRRawS2039 a b r O)) =
      u (.inl (.inl (mark i,t.1)))*u (.inl (.inr (mark j,t.2)))
  rw [MvPolynomial.eval_mul,MvPolynomial.eval_X,MvPolynomial.eval_X]

/-- Native actual annihilation at each raw evaluation, transported by
literal definitional equality to a concrete MvPolynomial ring. -/
theorem qrOwnerPoly_ann2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i:K) (dx:Fin a→ℂ) (dy:Fin b→ℂ)
    (u:QRRawS2039 a b r O→ℂ) (z:(Fin a×Fin b)→ℂ)
    (hz:z∈paperRawPairK1716 (O:=O) (a:=a) (b:=b) (r:=r) u (mark i)) :
    (∑ t, MvPolynomial.eval u (qrOwnerPoly2039 mark i dx dy t)*z t)=0 := by
  have h:=high_true_arm_rows_annihilate2227 (I:=K) (B:=Unit) (R:=Unit)
    (O:=O) mark (fun _ _=>dy) (fun _=>dx) u i z hz
  let L : (Fin a×Fin b)→QRRawP2039 a b r O := fun t=>
    high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
      mark (fun _ _=>dy) (fun _=>dx) (.inl (i,())) t
  let R : (Fin a×Fin b)→QRRawP2039 a b r O := fun t=>
    high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
      mark (fun _ _=>dy) (fun _=>dx) (.inr (.inl ((),i))) t
  have hL:=h.1 ()
  have hR:=h.2.1 ()
  change (∑ t:Fin a×Fin b,MvPolynomial.eval (σ:=QRRawS2039 a b r O) u (L t)*z t)=0 at hL
  change (∑ t:Fin a×Fin b,MvPolynomial.eval (σ:=QRRawS2039 a b r O) u (R t)*z t)=0 at hR
  have row(t:Fin a×Fin b):qrOwnerPoly2039 (O:=O) mark i dx dy t=L t+R t :=
    qrOwnerPoly_nativeIdentity2039 (O:=O) mark i dx dy t
  change (∑ t:Fin a×Fin b,MvPolynomial.eval (σ:=QRRawS2039 a b r O) u (qrOwnerPoly2039 mark i dx dy t)*z t)=0
  simp only [row,MvPolynomial.eval_add,add_mul,Finset.sum_add_distrib,hL,hR,add_zero]

theorem qrSharedPoly_ann_first2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K)
    (u:QRRawS2039 a b r O→ℂ) (z:(Fin a×Fin b)→ℂ)
    (hz:z∈paperRawPairK1716 (O:=O) (a:=a) (b:=b) (r:=r) u (mark i)) :
    (∑ t,MvPolynomial.eval u (qrSharedPoly2039 mark i j t)*z t)=0 := by
  have h:=high_true_arm_rows_annihilate2227 (I:=K) (B:=Unit) (R:=Unit)
    (O:=O) mark (fun _ _=>0) (fun _=>0) u i z hz
  have h0:=h.2.2.1 j
  change (∑ t:Fin a×Fin b,MvPolynomial.eval u (qrSharedPoly2039 mark i j t)*z t)=0 at h0
  exact h0

theorem qrSharedPoly_ann_second2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K)
    (u:QRRawS2039 a b r O→ℂ) (z:(Fin a×Fin b)→ℂ)
    (hz:z∈paperRawPairK1716 (O:=O) (a:=a) (b:=b) (r:=r) u (mark j)) :
    (∑ t,MvPolynomial.eval u (qrSharedPoly2039 mark i j t)*z t)=0 := by
  have h:=high_true_arm_rows_annihilate2227 (I:=K) (B:=Unit) (R:=Unit)
    (O:=O) mark (fun _ _=>0) (fun _=>0) u j z hz
  have h0:=h.2.2.2 i
  change (∑ t:Fin a×Fin b,MvPolynomial.eval u (qrSharedPoly2039 mark i j t)*z t)=0 at h0
  exact h0

/-- Full original broad record: each private row has its own two
coefficients; shared off-diagonal cells remain actual literal crosses. -/
def qrFullOwnedPoly2039 {a b r:ℕ} {K R B O:Type}
    (mark:K→Fin r)
    (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
    (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ) :
    Matrix (HighRealRows2227 K R B) (Fin a×Fin b) (QRRawP2039 a b r O) :=
  fun row t=>match row with
    | .inl ib => qrOwnerPoly2039 mark ib.1 (dl ib.1 ib.2) (yl ib.1 ib.2) t
    | .inr (.inl ri) => qrOwnerPoly2039 mark ri.2 (dr ri.1 ri.2) (yr ri.1 ri.2) t
    | .inr (.inr ij) => qrSharedPoly2039 mark ij.val.1 ij.val.2 t

/-- The broad all-polynomial seed explicitly retains the actual radial
rank and common quotient N. This is the target to derive from the
original physical orbit; it is not asserted here for arbitrary formats. -/
def QROriginalOrbitSeed2039 {a b c r:ℕ} {K R B:Type}
    (mark:K↪Fin r) : Prop :=
  ∀ q:MvPolynomial (HighRealRows2227 K R B×Fin (a*b-r)) ℂ,q≠0→
  ∃ (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
    (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ)
    (v:QRRawS2039 a b r (Fin (r-c))→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
    (SharedSpine.highRadial2135 (a:=a) (b:=b) (r:=r) (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧
    Function.Injective N.mulVec ∧
    LinearMap.range N.mulVecLin =
      LinearMap.ker (SharedSpine.highRadial2135 (a:=a) (b:=b) (r:=r)
        (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
    MvPolynomial.eval (fun t=> (((qrFullOwnedPoly2039 mark dl yl dr yr).map
      (MvPolynomial.eval v))*N) t.1 t.2) q≠0

#print axioms qrRawIndexIdentity2039
#print axioms qrRawPolynomialIdentity2039
#print axioms qrOwnerPoly_nativeIdentity2039
#print axioms qrSharedPoly_nativeIdentity2039
#print axioms qrOwnerPoly_eval2039
#print axioms qrSharedPoly_eval2039
#print axioms qrOwnerPoly_ann2039
#print axioms qrSharedPoly_ann_first2039
#print axioms qrSharedPoly_ann_second2039
end
end RectangularH3.PaperPencil
