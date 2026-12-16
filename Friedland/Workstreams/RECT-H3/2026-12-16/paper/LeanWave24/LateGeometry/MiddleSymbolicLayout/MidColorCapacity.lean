import MidColorArithmetic
import MidAllMaskReceiver

namespace RectangularH3.Packet.Color
open AllMask (digit valid)

abbrev Support {a : ℕ} (N : Fin a → ℕ) := Σ i, Fin (N i)

def loc {a e : ℕ} {N U V : Fin a → ℕ}
    (hv : ∀ i, 0<N i → valid (N i) e (U i) (V i) = true) (x : Support N) : Fin e :=
  SplitClip.locAux (hv x.1 (by have := x.2.isLt; omega)) x.2

def credit {a : ℕ} {N : Fin a → ℕ} (W : Fin a → ℕ) (x : Support N) : ℕ :=
  digit (W x.1) x.2.val

theorem loc_sep {a e : ℕ} {N U V : Fin a → ℕ}
    (hv : ∀ i, 0<N i → valid (N i) e (U i) (V i) = true)
    {x y : Support N} (hs : loc hv x=loc hv y) (hi : x.1=y.1) : x=y := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨p,k⟩
  change i=p at hi
  subst p
  have hh : SplitClip.locAux (hv i (by have := j.isLt; omega)) j =
      SplitClip.locAux (hv i (by have := k.isLt; omega)) k := hs
  exact congrArg (Sigma.mk i) ((SplitClip.locAux (hv i (by have := j.isLt; omega))).injective hh)

theorem shown {a e : ℕ} {N U V : Fin a → ℕ}
    (hv : ∀ i, 0<N i → valid (N i) e (U i) (V i) = true)
    (W : Fin a → ℕ) (x : Support N) :
    load (N x.1) (U x.1) (V x.1) (W x.1) (loc hv x).val = credit W x+1 := by
  obtain ⟨i,j⟩ := x
  have hn : 0<N i := by have := j.isLt; omega
  have h := (SplitClip.locData (hv i hn) j).2
  change digit (V i) (digit (U i) j.val) = j.val at h
  change load (N i) (U i) (V i) (W i) (digit (U i) j.val) = digit (W i) j.val+1
  simp only [load,hn.ne',if_false,h,beq_self_eq_true,Bool.and_true]
  rw [if_pos (Nat.blt_eq.mpr j.isLt)]

theorem capacity {a e k : ℕ} {N U V : Fin a → ℕ}
    (hv : ∀ i, 0<N i → valid (N i) e (U i) (V i) = true)
    (W : Fin a → ℕ)
    (hc : ∀ z : Fin e, (∑ i : Fin a, load (N i) (U i) (V i) (W i) z.val) ≤ k) :
    ∀ z : Fin e, Packet.load (loc hv) (credit W) z ≤ k := by
  classical
  intro z
  let I := {x : Support N // loc hv x = z}
  let f : I → Fin a := fun x => x.val.1
  let L (i : Fin a) := load (N i) (U i) (V i) (W i) z.val
  have fi : Function.Injective f := fun _ _ he =>
    Subtype.ext (loc_sep hv (by rename_i x y; exact x.property.trans y.property.symm) he)
  have hw (x : I) : credit W x.val+1 ≤ L (f x) := by
    have hh := shown hv W x.val
    rw [x.property] at hh
    exact hh.symm.le
  calc
    Packet.load (loc hv) (credit W) z ≤ ∑ x : I, L (f x) :=
      Finset.sum_le_sum (fun x _ => hw x)
    _ = ∑ i ∈ Finset.univ.image f, L i := (Finset.sum_image fi.injOn).symm
    _ ≤ ∑ i, L i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by intros; omega)
    _ ≤ k := hc z

end RectangularH3.Packet.Color
#print axioms RectangularH3.Packet.Color.capacity
