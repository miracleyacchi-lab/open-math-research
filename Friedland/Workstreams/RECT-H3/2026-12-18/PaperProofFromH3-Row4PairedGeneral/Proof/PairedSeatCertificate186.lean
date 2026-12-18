import PairedJointReady186
import PairedCyclicThird186
import PairedMiddleGate186
import SplitPairedReceiptOpen186
import SplitCyclicGates165

namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46 RectangularH3.Centered.AmbientCharge
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split186
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ}

abbrev ChartsAt (R : (Σ i, Fin (M i)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (F : MidFrames b M) (x : RawVar r b → ℂ) : Prop :=
  (∀ g, QuotientSplit (labels (middleRaw x) (lab R g)) (middleChart R F x g)) ∧
  (∀ g (j : MidPick b M next g),
    (((labels (middleRaw x) (lab R g))*middleChart R F x (next g)).submatrix j id).det≠0)

theorem incoming_of_receipt_chart
    (R : (Σ i, Fin (M i)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (F : MidFrames b M) (x : RawVar r b → ℂ) (g : Fin a)
    (size : ∀ i, b-M (next i)≤M i) (hx : ChartsAt R next F x) :
    Function.Surjective (fun u : Fin (M (next.symm g)) → ℂ =>
      vecMul u (labelRows (middleRaw x) (lab R (next.symm g))*middleChart R F x g)) := by
  obtain ⟨i,rfl⟩ := next.surjective g
  rw [next.symm_apply_apply]
  let j : MidPick b M next i := Fin.castLEEmb (size i)
  exact incoming_of_selected (b:=b) (s:=M (next i)) (n:=M i)
    (labels (middleRaw x) (lab R i)*middleChart R F x (next i)) j (hx.2 i j)

/-- Final-facing connector: a chart-specific physical receipt and
local middle seat ranks yield a reusable heterogeneous certificate.
The only geometric assumptions are the literal middle readback and the
actual membership of each listed row. -/
theorem paired_certificate_of_seats {I : Type} [Fintype I]
    (R : (Σ i, Fin (M i)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (nf : ∀ i, next i≠i) (D : SplitAddress a r) (g : Fin a)
    (F : MidFrames b M)
    (T : Fin (thirdDim M next g) ⊕ Fin (c-thirdDim M next g) ≃ Fin c)
    (A : I → Matrix (Fin (b-M g)) (Fin (b-M g)) (MvPolynomial (RawVar r b) ℂ))
    (label : I → Fin (b-M g) → Fin r)
    (seats : I ≃ Fin (c-thirdDim M next g))
    (slot : Fin r → Fin (c-thirdDim M next g))
    (size : ∀ i, b-M (next i)≤M i)
    (extMark : ∀ s j, (R.symm (label s j)).1≠g ∧
      (R.symm (label s j)).1≠next.symm g)
    (slotMark : ∀ s j, slot (label s j)=seats s)
    (localMid : ∃ x : RawVar r b → ℂ, ∀ s,
      Function.Surjective (((A s).map (eval x)).mulVec))
    (Y : (RawVar r b → ℂ) → I → Fin (b-M g) → Coords b)
    (hY : ∀ x, ChartsAt R next F x → ∀ s j,
      vecMul (Y x s j) (middleChart R F x g) = ((A s).map (eval x)).col j)
    (hO : ∀ (x : RawVar r b → ℂ) (q : RawVar r c → ℂ), ChartsAt R next F x → ∀ s j,
      box (axis g) (Y x s j) (fun l => q (label s j,l)) ∈
        splitActual (cyclicPivotFirst97 R) (middleRaw x) (fun i l => q (i,l))
          (cyclicPivotFull97 R next) D.center D.slope D.velocity) :
    Nonempty (PairedReceiptCertificate (b:=b) (c:=c) R next D g) := by
  let head := thirdHead R next nf g
  let G := polyHead T (markRows head)
  let e := (markedPivot head (inPart T)).det
  have he : e≠0 := markedPivot_nonzero _ _
  obtain ⟨m,hm,hguard⟩ := middle_chart_gate R next nf F
  let d : MvPolynomial (PairedRawVars r b c) ℂ := rename Sum.inl m * rename Sum.inr e
  have hd : d≠0 := by
    apply mul_ne_zero
    · exact fun hz => hm (rename_injective Sum.inl Sum.inl_injective (hz.trans (map_zero _).symm))
    · exact fun hz => he (rename_injective Sum.inr Sum.inr_injective (hz.trans (map_zero _).symm))
  obtain ⟨x,hx⟩ := localMid
  obtain ⟨q,_,hq⟩ := specialize_receipt_third R next nf g T slot seats label extMark slotMark
  have hlocal : ∃ p, Function.Surjective (((pairedJoint G A label).map (eval p)).mulVec) :=
    ⟨Sum.elim x q,paired_joint_surj G A label seats x q hx hq⟩
  refine ⟨pairedReceiptCertificate_of_matrix R next D (pairedJoint G A label) d hd hlocal ?_⟩
  intro p hp hr
  let x := p ∘ Sum.inl
  let q := p ∘ Sum.inr
  have hsplit : Sum.elim x q=p := by
    funext t; cases t <;> rfl
  have hp' : eval x m * eval q e≠0 := by
    simpa only [d,x,q,map_mul,eval_rename] using hp
  have hx : ChartsAt R next F x := hguard x (left_ne_zero_of_mul hp')
  have hG : QuotientSplit (labelRows (fun i l => q (i,l)) (cyclicThirdLabel97 R next g))
      (G.map (eval q)) := by
    have hh := eval_polyHead_split q T (markRows head) (right_ne_zero_of_mul hp')
    have hhead : (markRows (b:=c) head).map (eval q) =
        labelRows (fun i l => q (i,l)) (cyclicThirdLabel97 R next g) := by
      funext i l
      change eval q (rawPoly (cyclicThirdLabel97 R next g i) l) =
        q (cyclicThirdLabel97 R next g i,l)
      simp only [rawPoly,eval_X]
    exact (congrArg (fun U => QuotientSplit U (G.map (eval q))) hhead).mp hh
  exact ⟨ready_of_paired_joint R next D g x q (middleChart R F x g) G A label (Y x)
    (hx.1 g) hG (incoming_of_receipt_chart R next F x g size hx) (hO x q hx) (hY x hx)
    (hsplit.symm ▸ hr)⟩

#print axioms paired_certificate_of_seats
end
end RectangularH3.SmallWide.Paired186
