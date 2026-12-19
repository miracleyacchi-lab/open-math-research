import PacketCharges
import PacketRecipe

namespace RectangularH3.PaperOuter44.Receiver
open RectangularH3.Packet
noncomputable section

variable {a b c r m n : ℕ}

/-- The literal forward cyclic map used by the four-owner plan. -/
def nearNext (ha : 0<a) (h : Fin a) (step : ℕ) : Fin a :=
  ⟨(h.val+step)%a, Nat.mod_lt _ ha⟩

/-- The actual corrected response of an arbitrary-size source. The
ordinary cancellation coefficients refer to its own genuine full
destination (+1), not the full incoming donor (+2 relative to this source).
The output is entirely on the intended partial destination (+3). -/
theorem near_four_owner_partial_row (ha : 0<a) (h : Fin a)
    (x f : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (s : Fin r → ℂ) (V : ListOf r a) (src : Fin m → Fin r)
    (fullOwner : Fin n → Fin r) (v w : Fin m → ℂ) (u : Fin n → ℂ)
    (hx : ∀ j, x (src j)=axis h)
    (hf : ∀ j, f (src j)=axis (nearNext ha h 1))
    (hfull : ∀ j, x (fullOwner j)=axis (nearNext ha h 1))
    (hs : Function.Injective (s ∘ src))
    (hV : ∀ j, V (src j)=v j • axis (nearNext ha h 3))
    (hcancel : (∑ j, w j • y (src j))+(∑ j, u j • y (fullOwner j))=0)
    (i : Fin m) :
    box (axis (nearNext ha h 3))
      (∑ j, (w j * ((v j-v i)/(s (src j)-s (src i)))) • y (src j))
      (z (src i)) ∈ transfer x y z f s V := by
  let p : Plan (Fin m) x f s := ⟨fun _ => src i,src,
    fun j => (hx j).trans (hx i).symm, fun j => (hf j).trans (hf i).symm,
    fun j => by
      by_cases e : j=i
      · exact .inl (congrArg src e)
      · exact .inr (hs.ne e)⟩
  have hcharge : (∑ j, w j • y (src j)) ∈ ownerSpan x y (f (src i)) := by
    rw [hf i,show (∑ j, w j • y (src j))=-(∑ j, u j • y (fullOwner j))
       from eq_neg_of_add_eq_zero_left hcancel]
    exact (ownerSpan x y (axis (nearNext ha h 1))).neg_mem
      ((ownerSpan x y (axis (nearNext ha h 1))).sum_mem fun j _ =>
        (ownerSpan x y (axis (nearNext ha h 1))).smul_mem _ (Submodule.subset_span
          ⟨fullOwner j,hfull j,rfl⟩))
  have hc : w ∈ charges x y z f s p :=
    kernel_charge x y z f s p (src i) w (fun _ _ => rfl) hcharge
  have hr := overflow x y z f s V p w hc
  change (∑ j, w j • drift y z s V (src i) (src j)) ∈ transfer x y z f s V at hr
  change middleBox (axis (nearNext ha h 3)) (z (src i)) _ ∈ _
  rw [map_sum]
  simp_rw [map_smul]
  convert hr using 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [middleBox,LinearMap.coe_mk,AddHom.coe_mk,drift,hV,←sub_smul,box_smul,
    smul_smul,div_eq_mul_inv]
  congr 1
  ring

/-- Actual full row from an arbitrary-size donor moving towards +1.
Any separate +3 motion already present in V is untouched. -/
theorem near_four_owner_full_row (ha : 0<a) (h : Fin a)
    (x f : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (s : Fin r → ℂ) (V : ListOf r a) (src : Fin m → Fin r)
    (hx : ∀ j, x (src j)=axis h)
    (hf : ∀ j, f (src j)=axis (nearNext ha h 1))
    (hs : Function.Injective (s ∘ src)) (i j : Fin m) :
    box (axis (nearNext ha h 1)) (y (src j)) (z (src i)) ∈ transfer x y z f s V := by
  have ht : src j=src i ∨ s (src j)≠s (src i) := by
    by_cases he : j=i
    · exact .inl (congrArg src he)
    · exact .inr (hs.ne he)
  have hp : pivot y z f (src i) (src j) ∈ transfer x y z f s V :=
    leading_mem (w:=drift y z s V (src i) (src j)) fun θ _ =>
      normalized_radial x y z f s V _ _ ((hx j).trans (hx i).symm)
        ((hf j).trans (hf i).symm) ht θ
  rwa [pivot,hf] at hp

#print axioms near_four_owner_partial_row
#print axioms near_four_owner_full_row
end
end RectangularH3.PaperOuter44.Receiver
