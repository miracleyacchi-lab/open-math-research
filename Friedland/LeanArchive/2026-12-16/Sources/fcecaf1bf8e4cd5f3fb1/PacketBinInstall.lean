import PacketBinGraphs
import PacketBinResolve

/-!
# Installing a local test in raw labels

The full-target blocks H and the partial-target matrix Y use the same
raw donor labels. This statement does not require a rank hypothesis,
a prescribed pivot relation, or a surjectivity assumption on Y or H.
-/
namespace RectangularH3.Packet.Bin
open Matrix

noncomputable section
variable {m n a b c r k : ℕ} {D J : Type*} [Fintype D]
variable {t : Fin m → ℂ} (L : Layout m n) (M : Markers t)

theorem test_map (P : Coords b →ₗ[ℂ] Coords k) (Y : Fin m → Coords b)
    (j : Fin n) (i : Fin m) :
    P (fun q => test L M j i (fun l => Y l q)) =
      (fun p => test L M j i (fun l => P (Y l) p)) := by
  by_cases hj : j=L.ord
  · simp only [test,if_pos hj]
  let w (l : Fin m) := moments t M.weights (L.A j) l * dd (t l) (t i) L.u
  have he : (fun q => test L M j i (fun l => Y l q)) = ∑ l, w l • Y l := by
    funext p
    simp only [test,if_neg hj,Markers.read,w,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he,map_sum]
  funext p
  simp only [test,if_neg hj,Markers.read,map_smul,w,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem install (E : Fin m ⊕ Fin k ≃ Fin b)
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s : Fin r → ℂ) (V : ListOf r a) (lab : Fin m → Fin r) (g : Coords a)
    (own : D → Fin m → Fin r) (ht : Function.Injective t)
    (hs : ∀ l, s (lab l) = t l) (hv : ∀ l, V (lab l) = t l ^ L.u • g)
    (ho : ∀ l i, x (lab l) = x (lab i))
    (U : Matrix (Fin m) J ℂ) (wu : ∀ j, j ≠ L.ord →
      vecMul (moments t M.weights (L.A j)) U = 0) (v : D → Coords a)
    (H : D → (J → ℂ) →ₗ[ℂ] Coords k)
    (hf : ∀ l, f (lab l) = ∑ d, v d)
    (hx : ∀ d i, x (own d i) = v d)
    (hy : ∀ d i, y (own d i) = graph E (fun l => H d (U l)) i)
    (hd : ∀ i, y (lab i) = donor E i)
    (Y : Fin m → Coords k) (j : Fin n) (i : Fin m) :
    ∃ W : Coords b, box g W (z (lab i)) ∈ transfer x y z f s V ∧
      projection E Y W = (fun p => test L M j i (fun l => Y l p)) := by
  let P (d : D) := projection E (fun l => H d (U l))
  have hk (d : D) : LinearMap.ker (P d) ≤ ownerSpan x y (v d) :=
    graph_owner E _ x y _ (own d) (hx d) (hy d)
  have hu (d : D) (l : Fin m) : P d (y (lab l)) = H d (U l) := by
    rw [hd]
    exact project_donor E _ l
  refine ⟨_,stack_mem L M x y z f s V lab g ht hs hv ho U wu v P H hf hk hu j i,?_⟩
  rw [test_map L M _ (fun l => y (lab l))]
  simp_rw [hd,project_donor]

end
#print axioms install
end RectangularH3.Packet.Bin
