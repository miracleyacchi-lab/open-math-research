import FAV24SlotRecipes2039
import PacketQuotient

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

/-- A true full-spark owner has the exact left inverse consumed by the
next step whenever its row count can cover the receiver quotient. -/
theorem spark_far2039 {m k : ℕ} (Y : Matrix (Fin m) (Fin k) ℂ)
    (h : Packet.Spark Y) : Packet.farRank Y := by
  classical
  intro hk
  let emb : Fin k ↪ Fin m := Fin.castLEEmb hk
  let A := Y.submatrix emb id
  have hA : IsUnit A := h emb
  obtain ⟨L,hL⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_isUnit.mpr hA)
  let L' : Matrix (Fin k) (Fin m) ℂ := fun i=>Function.extend emb (L i) (fun _=>0)
  refine ⟨L',?_⟩
  ext i j
  change ∑ t,L' i t*Y t j=_
  calc
    _ = ∑t,Y t j*Function.extend emb (L i) (fun _=>0) t := by simp [L',mul_comm]
    _ = ∑u,Y (emb u) j*L i u := FACombo.sumExtendMul2039 emb (fun t=>Y t j) (L i)
    _ = (L*A) i j := by simp [Matrix.mul_apply,A,mul_comm]
    _ = _ := congrFun (congrFun hL i) j

/-- Coordinate row family of the literal required size. -/
def standardRows2039 (m b : ℕ) (h : m≤b) : Matrix (Fin m) (Fin b) ℂ :=
  fun i j=>if j=Fin.castLEEmb h i then 1 else 0

theorem standardRows_surj2039 (m b : ℕ) (h : m≤b) :
    Function.Surjective (standardRows2039 m b h).mulVec := by
  classical
  intro v
  let e : Fin m ↪ Fin b := Fin.castLEEmb h
  refine ⟨Function.extend e v (fun _=>0),?_⟩
  ext i
  have he : Function.extend e v (fun _=>0) (e i)=v i :=
    e.injective.extend_apply _ _ _
  simpa [standardRows2039,Matrix.mulVec,dotProduct,ite_mul,e] using he

/-- The actual first two owner matrices and actual receiver quotient.
The predecessor rows cover the quotient, and the reverse induction's
initial physical row rank is proved rather than assumed. -/
theorem receiver_start2039 {b ng np : ℕ} (hg : ng≤b) (hp : np≤b) :
    ∃ U : Matrix (Fin ng) (Fin b) ℂ,
      ∃ P : Matrix (Fin b) (Fin (b-ng)) ℂ,
      ∃ V : Matrix (Fin np) (Fin b) ℂ,
      Function.Surjective U.mulVec ∧ Packet.QuotientSplit U P ∧
      Function.Surjective V.mulVec ∧ Packet.Spark (V*P) ∧ Packet.farRank (V*P) := by
  let U := standardRows2039 ng b hg
  have hU := standardRows_surj2039 ng b hg
  obtain ⟨P,hP⟩ := Packet.quotient_split U hU
  obtain ⟨V,hV,hS⟩ := Packet.fresh_spark P hp hP.lifted
  exact ⟨U,P,V,hU,hP,hV,hS,spark_far2039 _ hS⟩

/-- The true predecessor rows together with the own rows span B.
This proves the precise D0 baseline needed for the third-axis quotient. -/
theorem adjacent_owner_cover2039 {b ng np : ℕ}
    (U : Matrix (Fin ng) (Fin b) ℂ) (V : Matrix (Fin np) (Fin b) ℂ)
    (P : Matrix (Fin b) (Fin (b-ng)) ℂ) (hP : Packet.QuotientSplit U P)
    (hf : Packet.farRank (V*P)) (hk : b-ng≤np) :
    ∀ v : Fin b→ℂ,∃ u : Fin ng→ℂ,∃ w : Fin np→ℂ,
      v=Matrix.vecMul u U+Matrix.vecMul w V := by
  intro v
  obtain ⟨L,hL⟩ := hf hk
  let w := Matrix.vecMul (Matrix.vecMul v P) L
  have eq : Matrix.vecMul w (V*P)=Matrix.vecMul v P := by
    unfold w
    rw [Matrix.vecMul_vecMul,hL,Matrix.vecMul_one]
  have kill : Matrix.vecMul (v-Matrix.vecMul w V) P=0 := by
    rw [Matrix.sub_vecMul,Matrix.vecMul_vecMul,eq,sub_self]
  obtain ⟨u,hu⟩ := (hP.exact _).mp kill
  exact ⟨u,w,by rw [hu,sub_add_cancel]⟩

#print axioms spark_far2039
#print axioms standardRows_surj2039
#print axioms receiver_start2039
#print axioms adjacent_owner_cover2039
end
end RectangularH3.FA2039S
