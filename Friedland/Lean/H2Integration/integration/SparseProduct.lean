import Product1009

/-! Rectangular sparse verifier. Only the support of an input row is
multiplied. Its full output row is checked by one word identity. The
support, digit bounds and reduction are justified inside Lean. -/
namespace Friedland.Word.Sparse
open Matrix Multiplication
noncomputable section
variable {u v w : ℕ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 6800

def mask (w:ℕ) := pack w (fun _ => 1023)
def row (w:ℕ) (z:ℕ) := z &&& mask w
def decode (w:ℕ) (x:Fin v→ℕ) : Matrix (Fin v) (Fin w) F :=
  fun i j => (digit (row w (x i)) j.val : F)

theorem small (w z:ℕ) (j:Fin w) : digit (row w z) j.val ≤ 1023 := by
  have he:digit (mask w) j.val=1023:=digit_pack w (fun _ => 1023) (fun _ => by decide) j
  rw [row,digit_and,he]
  exact Nat.and_le_right

def mixRow (A:Matrix (Fin u) (Fin v) F) (x:Fin v→ℕ)
    (Y:Matrix (Fin u) (Fin w) F) (i:Fin u) (s:Finset (Fin v)) :=
  bits (fun j => -Y i j) + ∑ k ∈ s,(A i k).val * row w (x k)

theorem lanes (A:Matrix (Fin u) (Fin v) F) (x:Fin v→ℕ)
    (Y:Matrix (Fin u) (Fin w) F) (i:Fin u) (s:Finset (Fin v)) (hs:s.card≤262144)
    (j:Fin w) :
    digit (mixRow A x Y i s) j.val ≤ 1008+s.card*(1008*1023) ∧
    (digit (mixRow A x Y i s) j.val : F) =
      -Y i j + ∑ k ∈ s, A i k * decode w x k j := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [mixRow,Finset.sum_empty,add_zero,digits,Finset.card_empty,zero_mul,
      ZMod.natCast_zmod_val]
    exact ⟨bound _,trivial⟩
  | insert k s hk ih =>
    have hp:s.card≤262144 := by rw [Finset.card_insert_of_notMem hk] at hs;omega
    have e : mixRow A x Y i (insert k s)=mixRow A x Y i s+(A i k).val*row w (x k) := by
      simp only [mixRow,Finset.sum_insert hk]
      omega
    have h (l:Fin w) : digit (mixRow A x Y i s) l.val+(A i k).val*digit (row w (x k)) l.val
        ≤ 1008+(insert k s).card*(1008*1023) := by
      rw [Finset.card_insert_of_notMem hk]
      have := Nat.add_le_add (ih hp l).1 (Nat.mul_le_mul (bound (A i k)) (small w (x k) l))
      omega
    have hh : ∀ l,l<w →
        digit (mixRow A x Y i s) l+(A i k).val*digit (row w (x k)) l < B := by
      intro l hl
      refine lt_of_le_of_lt (h ⟨l,hl⟩) ?_
      unfold B
      omega
    rw [e,digit_ax _ _ _ w hh j.val j.isLt]
    refine ⟨h j,?_⟩
    rw [Nat.cast_add,(ih hp j).2,Nat.cast_mul,ZMod.natCast_zmod_val,Finset.sum_insert hk]
    unfold decode
    ring

def Matches (A:Matrix (Fin u) (Fin v) F) (x:Fin v→ℕ)
    (Y:Matrix (Fin u) (Fin w) F) (s:Fin u→Finset (Fin v)) : Prop :=
  ∀ i, (s i).card ≤ 262144 ∧ (∀ k,k ∉ s i → A i k = 0) ∧
    let z:=mixRow A x Y i (s i)
    z=1009*((z/1009) &&& limit w)

theorem sound_rows (A:Matrix (Fin u) (Fin v) F) (x:Fin v→ℕ)
    (Y:Matrix (Fin u) (Fin w) F) (s:Fin u→Finset (Fin v)) (h:Matches A x Y s) :
    A * decode w x = Y := by
  ext i j
  obtain ⟨hs,hz,hq⟩:=h i
  have e:=multiple w (mixRow A x Y i (s i)) hq j
  rw [(lanes A x Y i (s i) hs j).2] at e
  rw [Matrix.mul_apply,← Finset.sum_subset (Finset.subset_univ (s i))
    (fun k _ hk => by rw [hz k hk,zero_mul])]
  exact (neg_add_eq_zero.mp e).symm
#print axioms sound_rows
end
end Friedland.Word.Sparse
