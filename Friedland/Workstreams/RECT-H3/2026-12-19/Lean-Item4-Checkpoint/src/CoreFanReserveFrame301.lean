import CoreFanMultiMarked293
import CoreFanRecordVelocity281
namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped Classical
noncomputable section
variable {p s k B h T : ℕ} {Q : Type*} [Fintype Q]
variable (mark : Fin k ↪ Fin p) (cap : T*h≤B) (ht : k≤T)
 (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
abbrev Slot301 := ReserveNonmark192 mark s × Fin h
variable (v : Slot301 mark (h:=h) → Fin B → ℂ)
def reserveFrame301 (r : Fin s) : Matrix (Fin B) (Fin B) ℂ :=
  fun a b => if H : ∃ q, reservePrivate192 cap ht extra q = (r,b)
    then v (Classical.choose H) a else (Pi.single b 1 : Fin B → ℂ) a
def reserveTarget301 (core : Fin h → Matrix Q (Fin B) ℂ) (l : ℂ) (r : Fin s) :
    Matrix Q (Fin B) ℂ :=
  fun d b => if H : ∃ q, reservePrivate192 cap ht extra q = (r,b)
    then l * (core (Classical.choose H).2).mulVec (v (Classical.choose H)) d else 0
theorem reserveFrame_seed301 (r : Fin s) :
    reserveFrame301 mark cap ht extra
      (fun q => Pi.single (reservePrivate192 cap ht extra q).2 1) r = 1 := by
  classical
  ext a b
  unfold reserveFrame301
  by_cases H : ∃ q, reservePrivate192 cap ht extra q = (r,b)
  · rw [dif_pos H]
    have E := congrArg Prod.snd (Classical.choose_spec H)
    change _ = b at E
    change (Pi.single ((reservePrivate192 cap ht extra (Classical.choose H)).2) 1 : Fin B → ℂ) a = (1 : Matrix (Fin B) (Fin B) ℂ) a b
    rw [E]
    simp [Pi.single_apply,Matrix.one_apply]
  · rw [dif_neg H]
    simp [Pi.single_apply,Matrix.one_apply]
def reserveMatrix301 (core : Fin h → Matrix Q (Fin B) ℂ) (l : ℂ) (r : Fin s) :
    Matrix Q (Fin B) ℂ :=
  let C := reserveFrame301 mark cap ht extra v r
  C.det⁻¹ • (reserveTarget301 mark cap ht extra v core l r * C.adjugate)
omit [Fintype Q] in
theorem reserveMatrix_frame301 (core : Fin h → Matrix Q (Fin B) ℂ) (l : ℂ) (r : Fin s)
    (hr : (reserveFrame301 mark cap ht extra v r).det ≠ 0) :
    reserveMatrix301 mark cap ht extra v core l r * reserveFrame301 mark cap ht extra v r =
      reserveTarget301 mark cap ht extra v core l r := by
  unfold reserveMatrix301
  dsimp only
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one,smul_smul,inv_mul_cancel₀ hr,one_smul]
omit [Fintype Q] in
theorem reserveMatrix_slot301 (core : Fin h → Matrix Q (Fin B) ℂ) (l : ℂ)
    (q : Slot301 mark (h:=h))
    (hr : (reserveFrame301 mark cap ht extra v (reservePrivate192 cap ht extra q).1).det ≠ 0) :
    (reserveMatrix301 mark cap ht extra v core l (reservePrivate192 cap ht extra q).1).mulVec (v q) =
      l • (core q.2).mulVec (v q) := by
  classical
  let r := (reservePrivate192 cap ht extra q).1
  let b := (reservePrivate192 cap ht extra q).2
  have H : ∃ x, reservePrivate192 cap ht extra x = (r,b) := ⟨q,rfl⟩
  have hq : Classical.choose H = q := (reservePrivate192 cap ht extra).injective (Classical.choose_spec H)
  have hv (a : Fin B) : reserveFrame301 mark cap ht extra v r a b = v q a := by
    unfold reserveFrame301
    rw [dif_pos H,hq]
  have hd (d : Q) : reserveTarget301 mark cap ht extra v core l r d b =
      l * (core q.2).mulVec (v q) d := by
    unfold reserveTarget301
    rw [dif_pos H,hq]
  funext d
  have E := congrFun (congrFun (reserveMatrix_frame301 mark cap ht extra v core l r hr) d) b
  simpa only [Matrix.mul_apply,hv,hd,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] using E

#print axioms reserveMatrix_slot301
theorem reserve_scalar_slot_partial301
    (F : Fin h → Matrix Q (Fin B) ℂ)
    (A : ReserveNonmark192 mark s → Matrix Q (Fin B) ℂ) (l : ℂ)
    (v w : ReserveNonmark192 mark s → Fin h × Fin B → ℂ)
    (q : ReserveNonmark192 mark s) (d : Q) :
    HasDerivAt (fun t : ℂ => fanScalarVelocity281 l F A (v + t • w) q d)
      (fanScalarVelocity281 l F A w q d) 0 := by
  have E := ((hasDerivAt_id' (0 : ℂ)).mul_const
    (fanScalarVelocity281 l F A w q d)).const_add (fanScalarVelocity281 l F A v q d)
  simpa only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using E
#print axioms reserve_scalar_slot_partial301
#print axioms reserveFrame_seed301
#print axioms reserveMatrix_frame301
end
end RectangularH3.FortyEight.SmallWide
