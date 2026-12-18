import SplitCommon154

/-! Data-independent same-mark assembly. The matrix sizes, minor witnesses
and chart guards can vary by receiver; the raw parameter variables cannot. -/
namespace RectangularH3.SmallWide.Split186

open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46 RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154

noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ} {V : Type*}
variable (roster : (Σ g, Fin (M g)) ≃ Fin r)
variable (next : Equiv.Perm (Fin a)) (D : SplitAddress a r)
variable (y : (V → ℂ) → ListOf r b) (z : (V → ℂ) → ListOf r c)

/-- Heterogeneous local polynomial certificate. The final field is an
actual readback at the candidate shared point, not merely at the local
full-rank witness. -/
structure ReceiverPolynomialCertificate (g : Fin a) where
  Rows : Type
  Cols : Type
  [rowsFinite : Fintype Rows]
  [colsFinite : Fintype Cols]
  matrix : Matrix Rows Cols (MvPolynomial V ℂ)
  chart : MvPolynomial V ℂ
  chart_ne : chart ≠ 0
  local_rank : ∃ p : V → ℂ, Function.Surjective ((matrix.map (eval p)).mulVec)
  readback : ∀ p : V → ℂ, eval p chart ≠ 0 →
    Function.Surjective ((matrix.map (eval p)).mulVec) →
    Nonempty (ReceiverReady roster next D (y p) (z p) g)

/-- Forget matrix dimensions only after obtaining an actual principal-open
condition in the shared parameter ring. -/
def GeneralReceiverOpen (g : Fin a) : Prop :=
  ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ p : V → ℂ, eval p Q ≠ 0 →
    Nonempty (ReceiverReady roster next D (y p) (z p) g)

theorem receiver_open_of_polynomial_certificate {g : Fin a}
    (C : ReceiverPolynomialCertificate roster next D y z g) :
    GeneralReceiverOpen roster next D y z g := by
  let _ : Fintype C.Rows := C.rowsFinite
  let _ : Fintype C.Cols := C.colsFinite
  obtain ⟨x,hx⟩ := C.local_rank
  obtain ⟨Q,hQ,hR⟩ := receiver_open_witness C.matrix x hx
  have hQ' : Q ≠ 0 := fun hz => hQ (by simp [hz])
  refine ⟨C.chart * Q,mul_ne_zero C.chart_ne hQ',?_⟩
  intro p hp
  rw [map_mul] at hp
  exact C.readback p (left_ne_zero_of_mul hp) (hR p (right_ne_zero_of_mul hp))

/-- A common point works for every receiver in an arbitrary finite subset. -/
theorem common_general_receiver_opens (S : Finset (Fin a))
    (h : ∀ g ∈ S, GeneralReceiverOpen roster next D y z g) :
    ∃ p : V → ℂ, ∀ g ∈ S, Nonempty (ReceiverReady roster next D (y p) (z p) g) := by
  classical
  let Q (g : Fin a) : MvPolynomial V ℂ :=
    if hg : g ∈ S then Classical.choose (h g hg) else 1
  have hq (g : Fin a) (hg : g ∈ S) : Q g ≠ 0 ∧ ∀ p : V → ℂ, eval p (Q g) ≠ 0 →
      Nonempty (ReceiverReady roster next D (y p) (z p) g) := by
    simpa only [Q,dif_pos hg] using Classical.choose_spec (h g hg)
  have hd : (∏ g ∈ S, Q g) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g hg => (hq g hg).1
  have hx : ∃ p : V → ℂ, eval p (∏ g ∈ S, Q g) ≠ 0 := by
    by_contra! hn
    apply hd
    exact MvPolynomial.funext fun p => by rw [hn,map_zero]
  obtain ⟨p,hp⟩ := hx
  rw [map_prod] at hp
  exact ⟨p,fun g hg => (hq g hg).2 p (Finset.prod_ne_zero_iff.mp hp g hg)⟩

theorem grid_of_general_receiver_opens
    (h : ∀ g, GeneralReceiverOpen roster next D y z g) : GridSpan a b c r := by
  obtain ⟨p,hp⟩ := common_general_receiver_opens roster next D y z Finset.univ (fun g _ => h g)
  exact grid_of_ready_receivers roster next D (y p) (z p) (fun g => hp g (Finset.mem_univ g))

/-- Final-facing bridge from independently produced receipt certificates.
All receiver dimensions and the geometry of their readbacks remain
those of the original input format. -/
theorem grid_of_receiver_polynomial_certificates
    (h : ∀ g, Nonempty (ReceiverPolynomialCertificate roster next D y z g)) :
    GridSpan a b c r := by
  apply grid_of_general_receiver_opens roster next D y z
  intro g
  obtain ⟨C⟩ := h g
  exact receiver_open_of_polynomial_certificate roster next D y z C

#print axioms receiver_open_of_polynomial_certificate
#print axioms common_general_receiver_opens
#print axioms grid_of_receiver_polynomial_certificates

end
end RectangularH3.SmallWide.Split186
