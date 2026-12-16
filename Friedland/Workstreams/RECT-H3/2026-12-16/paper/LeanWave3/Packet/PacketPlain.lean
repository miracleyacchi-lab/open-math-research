import PacketCore
import PacketQuotient

/-!
# Plain core extraction from actual complementary minors

The only combinatorial selector hypothesis below says that the chosen d
coordinates include the requested index and every earlier relevant index.
No kernel vector, coefficient relation, or projected independence is assumed.
-/
namespace RectangularH3.Packet

open Matrix

noncomputable section

variable {a b c m r s D : ℕ}
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (d : Fin r → ℂ) (h : Fin r → ℕ) (E : ListOf r a)

def labels (j : Fin m → Fin r) : Matrix (Fin m) (Fin b) ℂ := Matrix.of (fun l => y (j l))

theorem rows_sum (j : Fin m → Fin r) (w : Fin m → ℂ) :
    vecMul w (labels y j) = ∑ l, w l • y (j l) := by
  funext u
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem from_kernel (i : Fin r) (j : Fin m → Fin r) (u : Fin s → Fin r)
    (hu : ∀ l, x (u l) = f i)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (hf : QuotientSplit (labels y u) F)
    (w : Fin m → ℂ) (hw : vecMul w (labels y j * F) = 0) :
    (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z := by
  rw [← vecMul_vecMul] at hw
  obtain ⟨v,hv⟩ := (hf.exact _).mp hw
  have hs : vecMul w (labels y j) ∈ ownerSpan x y (f i) := by
    rw [← hv,rows_sum]
    refine (ownerSpan x y (f i)).sum_mem fun l _ =>
      (ownerSpan x y (f i)).smul_mem _ ?_
    exact Submodule.subset_span ⟨u l,hu l,rfl⟩
  have hl := owner_rows x y z (f i) (z i) hs
  rw [Submodule.mem_comap,rows_sum,map_sum] at hl
  simp_rw [map_smul] at hl
  exact hl

theorem plain_core (hh : Function.Injective h) (i : Fin r)
    (j : Fin m → Fin r) (u : Fin s → Fin r)
    (ho : ∀ l, x (j l) = x i) (hf : ∀ l, f (j l) = f i)
    (hu : ∀ l, x (u l) = f i)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (hq : QuotientSplit (labels y u) F)
    (hm : Spark (labels y j * F)) (e : Fin (b-s) ⊕ Fin D ≃ Fin m)
    (t : Fin D) (ht : j (outPart e t) ≠ i)
    (hd : d (j (outPart e t)) = d i)
    (hsel : ∀ l, j l ≠ i → d (j l) = d i → h (j l) ≤ h (j (outPart e t)) →
      ∃ t', outPart e t' = l) :
    output y z h E i (j (outPart e t)) ∈ coreSpace x y z f d h E := by
  obtain ⟨w,⟨hw,he⟩,_⟩ := kernel_assignment _ hm e (fun v => if v = t then 1 else 0)
  have hwt : w (outPart e t) = 1 := (congrFun he t).trans (if_pos rfl)
  refine extract_crossed x y z f d h E hh i j ho hf w
    (from_kernel x y z f i j u hu F hq w hw) _ ht hd hwt ?_
  intro l hlt hli hw' hd'
  by_contra! hle
  obtain ⟨v,rfl⟩ := hsel l hli hd' hle
  exact hw' ((congrFun he v).trans (if_neg (fun h => hlt (congrArg (outPart e) h))))

end

#print axioms from_kernel
#print axioms plain_core

end RectangularH3.Packet
