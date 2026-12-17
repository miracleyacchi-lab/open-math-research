import EarlyFixedMiddleGlue98
import PacketStarQuot
import CenteredProjectionMatrix78

namespace RectangularH3.EarlyTransport46

open Matrix Packet Centered.AmbientCharge

noncomputable section

variable {a b c r m t e k : ℕ}

/-- Literal rows for a receiving matrix: own middle arms, own and incoming
third arms, and the selected exterior ordinary / pure product rows. -/
abbrev PureLocalRows98 (m t e k b c : ℕ) :=
  (Fin m × Fin c) ⊕ (Fin t × Fin b) ⊕ (Fin e × Fin k)

def pureReceiverKeys98 (own : Fin m → Fin r) (head : Fin t → Fin r)
    (mid eval : Fin e × Fin k → Fin r) : PureLocalRows98 m t e k b c → RowKey r b c
  | .inl (i,j) => (.inl (own i),.inr j)
  | .inr (.inl (i,j)) => (.inr j,.inl (head i))
  | .inr (.inr q) => (.inl (mid q),.inl (eval q))

def liftReceiverAxis98 (g : Fin a) : (Fin b × Fin c → ℂ) →ₗ[ℂ] Ambient a b c where
  toFun w p := axis g p.1 * w p.2
  map_add' := by intro x y; funext p; exact mul_add _ _ _
  map_smul' := by intro c x; funext p; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ac_rfl

/-- A specialized projected slot witness proves full rank of the original,
unprojected receiver matrix, with the literal head-arm rows retained. The
projected slot identities are *local* to this specialization and are not
imposed by the later common polynomial argument. -/
theorem pure_receiver_ambient_rank98
    (g : Fin a)
    (y : ListOf r b) (z : ListOf r c)
    (own : Fin m → Fin r) (head : Fin t → Fin r)
    (mid eval : Fin (c-t) × Fin (b-m) → Fin r)
    (F : Matrix (Fin b) (Fin (b-m)) ℂ) (G : Matrix (Fin c) (Fin (c-t)) ℂ)
    (hF : QuotientSplit (labelRows y own) F)
    (hG : QuotientSplit (labelRows z head) G)
    (hslot : ∀ h j, vecMul (z (eval (h,j))) G =
      (1 : Matrix (Fin (c-t)) (Fin (c-t)) ℂ) h)
    (hmid : ∀ h, Function.Surjective
      (fun u => vecMul u (labelRows y (fun j => mid (h,j)) * F))) :
    Function.Surjective (block (pureReceiverKeys98 own head mid eval) y z).mulVec := by
  classical
  let K := pureReceiverKeys98 (b:=b) (c:=c) own head mid eval
  let U := liftReceiverAxis98 (b:=b) (c:=c) g
  let A := (block K y z).toLin'
  let S := LinearMap.range (U.comp A)
  have hm (j : PureLocalRows98 m t (c-t) (b-m) b c) :
      box (axis g) (valAt y (K j).1) (valAt z (K j).2) ∈ S := by
    let u : PureLocalRows98 m t (c-t) (b-m) b c → ℂ := Pi.single j 1
    refine ⟨u,?_⟩
    funext p
    change axis g p.1 * (block K y z).mulVec u p.2 = _
    rw [Matrix.mulVec_apply_eq_sum,Finset.sum_eq_single j]
    · simp only [u,Pi.single_eq_same,mul_one,block,Matrix.of_apply,box]
    · intro q _ hq
      simp only [u,Pi.single_eq_of_ne hq,mul_zero]
    · simp
  have hl (i : Fin m) (w : Coords c) : box (axis g) (y (own i)) w ∈ S := by
    have eq : (∑ j : Fin c, w j • box (axis g) (y (own i)) (axis j)) = box (axis g) (y (own i)) w := by
      calc
        _ = thirdBox (axis g) (y (own i)) (∑ j, w j • axis j) := by simp only [map_sum,map_smul]; rfl
        _ = _ := by rw [Star.sum_axis]; rfl
    rw [← eq]
    exact S.sum_mem fun j _ => S.smul_mem _ (hm (.inl (i,j)))
  have hh (i : Fin t) (v : Coords b) : box (axis g) v (z (head i)) ∈ S := by
    have eq : (∑ j : Fin b, v j • box (axis g) (axis j) (z (head i))) = box (axis g) v (z (head i)) := by
      calc
        _ = middleBox (axis g) (z (head i)) (∑ j, v j • axis j) := by simp only [map_sum,map_smul]; rfl
        _ = _ := by rw [Star.sum_axis]; rfl
    rw [← eq]
    exact S.sum_mem fun j _ => S.smul_mem _ (hm (.inr (.inl (i,j))))
  have hFK (v : Coords b) (hv : vecMul v F = 0) (w : Coords c) : box (axis g) v w ∈ S := by
    obtain ⟨u,hu⟩ := (hF.exact v).mp hv
    rw [vecMul_labelRows] at hu
    rw [← hu]
    change middleBox (axis g) w (∑ j, u j • y (own j)) ∈ S
    simp only [map_sum,map_smul]
    exact S.sum_mem fun j _ => S.smul_mem _ (hl j w)
  have hGK (w : Coords c) (hw : vecMul w G = 0) (v : Coords b) : box (axis g) v w ∈ S := by
    obtain ⟨u,hu⟩ := (hG.exact w).mp hw
    rw [vecMul_labelRows] at hu
    rw [← hu]
    change thirdBox (axis g) v (∑ j, u j • z (head j)) ∈ S
    simp only [map_sum,map_smul]
    exact S.sum_mem fun j _ => S.smul_mem _ (hh j v)
  have full := slot_rows S (axis g) F G hFK hGK hG.lifted
    (fun h => labelRows y (fun j => mid (h,j))) (fun h => labelRows z (fun j => eval (h,j)))
    hslot hmid (fun h j => hm (.inr (.inr (h,j))))
  intro x
  have h : U x ∈ S := by
    have hx : (∑ j : Fin b, box (axis g) (axis j) (fun k => x (j,k))) = U x := by
      funext p
      simp [box,axis,U,liftReceiverAxis98,Finset.sum_apply,mul_ite]
    rw [←hx]
    exact S.sum_mem fun j _ => full _ _
  obtain ⟨u,hu⟩ := h
  refine ⟨u,?_⟩
  funext p
  have he := congrFun hu (g,p.1,p.2)
  change axis g g * (block K y z).mulVec u p = axis g g * x p at he
  simpa [axis,K] using he

#print axioms pure_receiver_ambient_rank98
end
end RectangularH3.EarlyTransport46
