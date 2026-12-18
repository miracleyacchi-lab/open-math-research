import PairedSeatAssembly187

namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split186
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ} {g : Fin a}

/-- Per-receiver close: pure rows have a literal middle mark, while
the remaining positions must be justified by a masked-combination proof
on every valid common chart. All data and all local ranks share the
same physical label roster, even when their rank witnesses differ. -/
theorem paired_certificate_of_tagged_middle
    (R : (Σ i,Fin (M i)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (nf : ∀ i, next i≠i) (D : SplitAddress a r) (F : MidFrames b M)
    (T : Fin (thirdDim M next g) ⊕ Fin (c-thirdDim M next g) ≃ Fin c)
    (label : Fin (c-thirdDim M next g) → Fin (b-M g) → Fin r)
    (slot : Fin r → Fin (c-thirdDim M next g))
    (size : ∀ i, b-M (next i)≤M i)
    (outside : ∀ s j, (R.symm (label s j)).1≠g ∧
      (R.symm (label s j)).1≠next.symm g)
    (fits : ∀ s j, slot (label s j)=s)
    (A : Fin (c-thirdDim M next g) →
      Matrix (Fin (b-M g)) (Fin (b-M g)) (MvPolynomial (RawVar r b) ℂ))
    (rows : (RawVar r b → ℂ) → Fin (c-thirdDim M next g) → Fin (b-M g) → Coords b)
    (rank : ∀ s, ∃ x : RawVar r b → ℂ, Function.Surjective (((A s).map (eval x)).mulVec))
    (project : ∀ x, ChartsAt R next F x → ∀ s j,
      vecMul (rows x s j) (middleChart R F x g) = ((A s).map (eval x)).col j)
    (tag : Fin (c-thirdDim M next g) → Fin (b-M g) → Option (Fin r))
    (rawRead : ∀ x s j l, tag s j=some l → rows x s j=middleRaw x l)
    (rawOrigin : ∀ (x : RawVar r b → ℂ) (z : ListOf r c), ChartsAt R next F x →
      ∀ s j l, tag s j=some l → box (axis g) (middleRaw x l) (z (label s j)) ∈
        sameRaw R next D (middleRaw x) z)
    (comboOrigin : ∀ (x : RawVar r b → ℂ) (z : ListOf r c), ChartsAt R next F x →
      ∀ s j, tag s j=none → box (axis g) (rows x s j) (z (label s j)) ∈
        sameRaw R next D (middleRaw x) z) :
    Nonempty (PairedReceiptCertificate (b:=b) (c:=c) R next D g) := by
  apply paired_certificate_of_physical_seats R next D F g nf T label slot size outside fits
  intro s
  refine ⟨A s,fun x => rows x s,rank s,fun x hx => project x hx s,?_⟩
  intro x z hx j
  cases ht : tag s j with
  | none => exact comboOrigin x z hx s j ht
  | some l =>
    rw [rawRead x s j l ht]
    exact rawOrigin x z hx s j l ht

#print axioms paired_certificate_of_tagged_middle
end
end RectangularH3.SmallWide.Paired186
