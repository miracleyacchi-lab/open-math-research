import FastRows
namespace Friedland.Word.Multiplication.Sparse
open Matrix Direct
variable {K : Type} [Fintype K] {n : ℕ}

def total (A : K → F) (x : K → ℕ) (i : Fin n) (s : Finset K) :=
  bits (fun j => -(1 : M n) i j) + ∑ k ∈ s, (A k).val * clip n (x k)
theorem raw_row (A : K → F) (x : K → ℕ) (hn : Fintype.card K≤2048)
    (i : Fin n) (s : Finset K) (j : Fin n) :
    digit (total A x i s) j.val ≤ 1008+s.card*(1008*1023) ∧
    (digit (total A x i s) j.val : F) =
      -(1 : M n) i j + ∑ k ∈ s, A k*(digit (clip n (x k)) j.val : F) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [total,Finset.sum_empty,add_zero,digits,Finset.card_empty,zero_mul,
      ZMod.natCast_zmod_val]
    exact ⟨bound _,trivial⟩
  | insert k s hk ih =>
    have e : total A x i (insert k s)=total A x i s+(A k).val*clip n (x k) := by
      simp only [total,Finset.sum_insert hk]
      omega
    have h (l : Fin n) : digit (total A x i s) l.val+(A k).val*digit (clip n (x k)) l.val
        ≤ 1008+(insert k s).card*(1008*1023) := by
      rw [Finset.card_insert_of_notMem hk]
      have h' := Nat.add_le_add (ih l).1 (Nat.mul_le_mul (bound (A k)) (clipped (x k) l))
      omega
    have hh : ∀ l,l<n →
        digit (total A x i s) l+(A k).val*digit (clip n (x k)) l < B := by
      intro l hl
      have u : (insert k s).card ≤ Fintype.card K := by simpa using Finset.card_le_univ (insert k s)
      refine lt_of_le_of_lt (h ⟨l,hl⟩) ?_
      unfold B
      omega
    rw [e,digit_ax _ _ _ n hh j.val j.isLt]
    refine ⟨h j,?_⟩
    rw [Nat.cast_add,(ih j).2,Nat.cast_mul,ZMod.natCast_zmod_val,Finset.sum_insert hk]
    ring


theorem right_product (A : Matrix (Fin n) K F) (x : K → ℕ) (hn : Fintype.card K ≤ 2048)
    (h : ∀ i, let z := total (A i) x i Finset.univ
              z=1009*((z/1009) &&& limit n)) :
    A * Matrix.of (fun k (j : Fin n) => (digit (clip n (x k)) j.val : F))=1 := by
  ext i j
  have e := multiple n (total (A i) x i Finset.univ) (h i) j
  rw [(raw_row (A i) x hn i Finset.univ j).2] at e
  rw [Matrix.mul_apply]
  exact neg_add_eq_zero.mp e |>.symm

abbrev PairData := ℕ → ℕ → ℕ
structure Data where
  xr : PairData
  xc : PairData
  y : PairData
  z : PairData
  base : ℕ → ℕ
  left : PairData
  right : PairData

variable {a d g : ℕ}
abbrev Col (a d g : ℕ) := ResearchVerification.Friedland.SquareH2.MiniCell.CellCol (Fin g) (Fin a) (Fin d)
abbrev Row (a d : ℕ) := Fin a × Fin d × Fin d

def answer (D : Data) : Col a d g → ℕ
  | .inl i => D.base i
  | .inr (.inl (t,j)) => D.left t j
  | .inr (.inr (t,k)) => D.right t k

def coeff (o : Fin g) (D : Data) : Matrix (Row a d) (Col a d g) ℕ :=
  ResearchVerification.Friedland.SquareH2.MiniCell.cellMatrix o
    (fun t i => D.xr t i) (fun t i => D.xc t i) (fun t i => D.y t i) (fun t i => D.z t i)

def piece (n u v w : ℕ) :=
  let c := u*v%1009
  if c=0 then 0 else c*(w &&& repeatWord 1023 n)

theorem piece_eq (n u v w : ℕ) :
    piece n u v w = ((↑(u*v) : F).val)*clip n w := by
  unfold piece
  simp only [clip,repeated,ZMod.val_natCast]
  split
  · simp_all
  · rfl

def term (D : Data) (n o g i j k : ℕ) :=
  piece n (D.y o j) (D.z o k) (D.base i) +
  (accumulate (fun t => piece n (D.xc t i) (D.z t k) (D.left t j)) g +
   accumulate (fun t => piece n (D.xr t i) (D.y t j) (D.right t k)) g)

theorem sum_eq (o : Fin g) (D : Data) (n : ℕ) (q : Row a d) :
    (∑ c : Col a d g, (↑(coeff o D q c) : F).val * clip n (answer D c)) =
      term D n o g q.1 q.2.1 q.2.2 := by
  unfold term
  rw [accumulation,accumulation,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [coeff,ResearchVerification.Friedland.SquareH2.MiniCell.cellMatrix,
    answer,apply_ite,ite_mul,piece_eq]

def valid (D : Data) (n o g i j k r : ℕ) : Bool :=
  let z := 1008*B^r + term D n o g i j k
  decide (z=1009*((z/1009) &&& repeatWord (2^29-1) n))

theorem product (o : Fin g) (D : Data) (e : Fin n ≃ Row a d)
    (hn : Fintype.card (Col a d g)≤2048)
    (h : ∀ q : Row a d,valid D n o g q.1 q.2.1 q.2.2 (e.symm q)=true) :
    ((coeff o D).submatrix e id).map (Nat.castRingHom F) *
     Matrix.of (fun (k : Col a d g) (j : Fin n) => (digit (clip n (answer D k)) j.val : F))=1 := by
  apply right_product _ (answer D) hn
  intro i
  have u := h (e i)
  rw [Equiv.symm_apply_apply] at u
  unfold valid at u
  have hcast (m : ℕ) : (Nat.castRingHom F) m = (m : F) := rfl
  simp only [total,Matrix.map_apply,Matrix.submatrix_apply,hcast,id_eq,neg_unit,
    sum_eq,limit]
  simpa only [repeated,decide_eq_true_eq] using u
#print axioms product
end Friedland.Word.Multiplication.Sparse
