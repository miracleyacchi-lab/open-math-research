import PacketQuotient

/-!
# A single receiver: the pure donor alternative and the induction input

A donor with no core combinations has a coefficient list independent
of its full-map matrix. In that situation the successor size may be
arbitrarily small. All dimensions and lists can vary between donors.
-/
namespace RectangularH3.Packet

open Matrix

noncomputable section

variable {b m k s : ℕ} {ι : Type*} [Fintype ι] {p n : ι → ℕ}

theorem free_projection (Q : Matrix (Fin b) (Fin k) ℂ)
    (hq : ∃ L : Matrix (Fin k) (Fin b) ℂ, L * Q = 1)
    {A : Matrix (Fin m) (Fin k) ℂ → Prop}
    (h : Chart (fun y : SlotsVar m k → ℂ => A (middleMatrix y))) :
    Chart (fun y : SlotsVar m b → ℂ => A (middleMatrix y * Q)) := by
  have ha := pull_projected (0 : Matrix (Fin m) (Fin b) ℂ) 1 Q
    (by rwa [Matrix.one_mul]) (A := A) h
  simpa only [atFibre,Matrix.mul_one,zero_add] using ha

theorem free_raw (Q : Matrix (Fin b) (Fin k) ℂ)
    (hq : ∃ L : Matrix (Fin k) (Fin b) ℂ, L * Q = 1)
    (hm : m ≤ b) :
    ∃ Y : Matrix (Fin m) (Fin b) ℂ,
      Function.Surjective Y.mulVec ∧ farRank (Y * Q) := by
  have hp := free_projection Q hq (A := farRank) (far_chart m k)
  obtain ⟨y,hy⟩ := ((raw_rank_chart hm).pair hp).ex
  exact ⟨middleMatrix y,hy⟩

theorem pure_step
    (B : ∀ i, Matrix (Fin (p i)) (Fin k) ℂ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin m) ℂ)
    (hb : ∀ i, Function.Surjective (B i).mulVec)
    (ha : ∀ i, Function.Surjective (A i).mulVec)
    (hw : ∀ i, p i + n i ≤ k) (hm : m ≤ b)
    (U : Matrix (Fin s) (Fin b) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (hu : Function.Surjective U.mulVec)
    (hq : ∃ L : Matrix (Fin k) (Fin b) ℂ, L * Q = 1) :
    ∃ F : Matrix (Fin b) (Fin (b-s)) ℂ, ∃ Y : Matrix (Fin m) (Fin b) ℂ,
       QuotientSplit U F ∧ Spark (Y * F) ∧ Function.Surjective Y.mulVec ∧
       farRank (Y * Q) ∧ ∀ i,
         Function.Surjective (stackRows (B i) (A i * (Y * Q))).mulVec := by
  obtain ⟨F,hf⟩ := quotient_split U hu
  have hp := free_projection F hf.lifted (A := Spark) (spark_chart m (b-s))
  let S := fun Z : Matrix (Fin m) (Fin k) ℂ =>
    ∀ i, Function.Surjective (stackRows (B i) (A i * Z)).mulVec
  have hs : Chart (fun y : SlotsVar m k → ℂ => S (middleMatrix y)) :=
    Chart.all fun i => slot_chart (B i) (A i) (hb i) (ha i) (hw i)
  have hr := free_projection Q hq (A := fun Z => farRank Z ∧ S Z) ((far_chart m k).pair hs)
  obtain ⟨y,hy,hY,hs'⟩ := (hp.pair ((raw_rank_chart hm).pair hr)).ex
  exact ⟨F,middleMatrix y,hf,hy,hY,hs'⟩

/-- The correct local test before receiving projection. The matrix A can
depend on the full-map coefficients themselves, not on independently chosen
kernel data. No independence of its images in the target is requested. -/
structure Donor (b k s : ℕ) (p : ι → ℕ) where
  m : ℕ
  n : ι → ℕ
  A : Matrix (Fin m) (Fin (b-s)) ℂ → ∀ i, Matrix (Fin (n i)) (Fin m) ℂ
  room : ∀ i, p i + n i ≤ k
  size : m ≤ b
  valid : ∀ Z, Spark Z → ∀ i, Function.Surjective (A Z i).mulVec
  mode : k ≤ s ∨ ∀ Z W, A Z = A W

theorem donor_step (d : Donor b k s p)
    (B : ∀ i, Matrix (Fin (p i)) (Fin k) ℂ)
    (hb : ∀ i, Function.Surjective (B i).mulVec)
    (U : Matrix (Fin s) (Fin b) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (hu : Function.Surjective U.mulVec) (hs : farRank (U * Q))
    (hq : ∃ L : Matrix (Fin k) (Fin b) ℂ, L * Q = 1) :
    ∃ F : Matrix (Fin b) (Fin (b-s)) ℂ, ∃ Y : Matrix (Fin d.m) (Fin b) ℂ,
       QuotientSplit U F ∧ Spark (Y * F) ∧ Function.Surjective Y.mulVec ∧
       farRank (Y * Q) ∧ ∀ i,
         Function.Surjective (stackRows (B i) (d.A (Y * F) i * (Y * Q))).mulVec := by
  rcases d.mode with h | h
  · exact active_step B d.A hb d.valid d.room d.size U Q hu hs h
  obtain ⟨z,hz⟩ := (spark_chart d.m (b-s)).ex
  obtain ⟨F,Y,hf,hy,hr,hs',hw⟩ := pure_step B (d.A (middleMatrix z)) hb
    (d.valid _ hz) d.room d.size U Q hu hq
  exact ⟨F,Y,hf,hy,hr,hs',fun i => by rw [h (Y*F) (middleMatrix z)]; exact hw i⟩

end

#print axioms pure_step
#print axioms donor_step

end RectangularH3.Packet
