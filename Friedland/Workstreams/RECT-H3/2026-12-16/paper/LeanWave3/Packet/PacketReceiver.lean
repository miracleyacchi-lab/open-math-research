import PacketCharges

/-!
# Lifting real slot tests to the complete ambient tensor space

At each receiver, the middle and third quotient kernels have to be
in the actual available submodule. Entries put in one slot need agree
only AFTER third projection. Row independence is used solely through
the precise spanning test on the projected middle vectors.
-/
namespace RectangularH3.Packet

open Matrix

noncomputable section

variable {a b c k e m : ℕ}

def thirdBox (u : Coords a) (v : Coords b) : Coords c →ₗ[ℂ] Ambient a b c where
  toFun w := box u v w
  map_add' := by
    intro w w'
    funext p
    simp only [box,Pi.add_apply,mul_add]
  map_smul' := by
    intro t w
    funext p
    simp only [box,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem expand_rows (M : Matrix (Fin m) (Fin b) ℂ) (v : Coords m) :
    vecMul v M = ∑ i, v i • M i := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem slot_rows (S : Submodule ℂ (Ambient a b c)) (u : Coords a)
    (P : Matrix (Fin b) (Fin k) ℂ) (Q : Matrix (Fin c) (Fin e) ℂ)
    (hP : ∀ v, vecMul v P = 0 → ∀ w, box u v w ∈ S)
    (hQ : ∀ w, vecMul w Q = 0 → ∀ v, box u v w ∈ S)
    (hs : ∃ L : Matrix (Fin e) (Fin c) ℂ, L * Q = 1)
    {n : Fin e → ℕ} (Y : ∀ i, Matrix (Fin (n i)) (Fin b) ℂ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin c) ℂ)
    (hz : ∀ i j, vecMul (Z i j) Q = (1 : Matrix (Fin e) (Fin e) ℂ) i)
    (hy : ∀ i, Function.Surjective (fun w => vecMul w (Y i * P)))
    (hrow : ∀ i j, box u (Y i j) (Z i j) ∈ S) :
    ∀ v w, box u v w ∈ S := by
  obtain ⟨L,hL⟩ := hs
  have hi (i : Fin e) (j : Fin (n i)) : box u (Y i j) (L i) ∈ S := by
    have he : vecMul (L i) Q = (1 : Matrix (Fin e) (Fin e) ℂ) i :=
      congrArg (fun M : Matrix (Fin e) (Fin e) ℂ => M i) hL
    have hk := hQ (L i - Z i j) (by rw [sub_vecMul,he,hz,sub_self]) (Y i j)
    change thirdBox u (Y i j) (L i - Z i j) ∈ S at hk
    rw [map_sub] at hk
    exact (S.sub_mem_iff_left (hrow i j)).mp hk
  have hv (i : Fin e) (v : Coords b) : box u v (L i) ∈ S := by
    obtain ⟨w,hw⟩ := hy i (vecMul v P)
    change vecMul w (Y i * P) = vecMul v P at hw
    have hk := hP (v - vecMul w (Y i))
      (by rw [sub_vecMul,vecMul_vecMul,hw,sub_self]) (L i)
    change middleBox u (L i) (v - vecMul w (Y i)) ∈ S at hk
    rw [map_sub,expand_rows,map_sum] at hk
    simp_rw [map_smul] at hk
    exact (S.sub_mem_iff_left (S.sum_mem fun j _ => S.smul_mem (w j) (hi i j))).mp hk
  intro v w
  have hk := hQ (w - vecMul (vecMul w Q) L)
    (by rw [sub_vecMul,vecMul_vecMul _ L Q,hL,vecMul_one,sub_self]) v
  change thirdBox u v (w - vecMul (vecMul w Q) L) ∈ S at hk
  rw [map_sub,expand_rows,map_sum] at hk
  simp_rw [map_smul] at hk
  exact (S.sub_mem_iff_left (S.sum_mem fun i _ => S.smul_mem (vecMul w Q i) (hv i v))).mp hk

def axis {a : ℕ} (i : Fin a) : Coords a := fun j => if i = j then 1 else 0

theorem all_boxes (S : Submodule ℂ (Ambient a b c))
    (hS : ∀ (i : Fin a) (v : Coords b) (w : Coords c), box (axis i) v w ∈ S) :
    S = ⊤ := by
  apply top_unique
  intro T _
  have he : T = (∑ i, ∑ j, box (axis i) (axis j) (fun l => T (i,j,l))) := by
    funext p
    simp [Finset.sum_apply,box,axis,ite_mul]
  rw [he]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => hS i _ _

end

#print axioms slot_rows
#print axioms all_boxes

end RectangularH3.Packet
