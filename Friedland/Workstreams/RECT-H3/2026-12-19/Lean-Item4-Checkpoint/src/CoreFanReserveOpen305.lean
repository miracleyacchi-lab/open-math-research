import CoreFanReserveFrame301

/-! The private-slot construction has one shared open for all auxiliary
rows. The actual core variable list may be appended unchanged. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
open scoped Classical
noncomputable section

variable {p s k B h T : ℕ}
variable (mark : Fin k ↪ Fin p) (cap : T*h≤B) (ht : k≤T)
  (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))

def reserveFramePoly305 (r : Fin s) :
    Matrix (Fin B) (Fin B) (MvPolynomial (Slot301 mark (s:=s) (h:=h) × Fin B) ℂ) :=
  fun a b =>
    if H : ∃ q, reservePrivate192 cap ht extra q = (r,b)
    then X (Classical.choose H,a)
    else C ((Pi.single b 1 : Fin B → ℂ) a)

theorem reserveFrame_eval305 (r : Fin s)
    (v : Slot301 mark (s:=s) (h:=h) × Fin B → ℂ) :
    (reserveFramePoly305 mark cap ht extra r).map (eval v) =
      reserveFrame301 mark cap ht extra (fun q a => v (q,a)) r := by
  ext a b
  simp only [Matrix.map_apply,reserveFramePoly305,reserveFrame301]
  split_ifs <;> simp

theorem fan_reserve_all_open305 :
    Generic (fun v : Slot301 mark (s:=s) (h:=h) × Fin B → ℂ =>
      ∀ r, (reserveFrame301 mark cap ht extra (fun q a => v (q,a)) r).det ≠ 0) := by
  classical
  apply generic_forall
  intro r
  let D := (reserveFramePoly305 mark cap ht extra r).det
  let v₀ : Slot301 mark (s:=s) (h:=h) × Fin B → ℂ :=
    fun qa => (Pi.single (reservePrivate192 cap ht extra qa.1).2 1 : Fin B → ℂ) qa.2
  have hd v :
      eval v D = (reserveFrame301 mark cap ht extra (fun q a => v (q,a)) r).det := by
    rw [show D = _ from rfl, RingHom.map_det, RingHom.mapMatrix_apply, reserveFrame_eval305]
  have hd₀ : eval v₀ D = 1 := by
    rw [hd, show (fun q a => v₀ (q,a)) =
      (fun q => Pi.single (reservePrivate192 cap ht extra q).2 1) from rfl,
      reserveFrame_seed301,Matrix.det_one]
  exact ⟨D, fun h => zero_ne_one (by simpa only [h,map_zero] using hd₀),
    fun v hv => fun he => hv ((hd v).trans he)⟩

#print axioms fan_reserve_all_open305
end
end RectangularH3.FortyEight.SmallWide
