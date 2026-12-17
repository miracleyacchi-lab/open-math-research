import NearJointDonors133
import NearCommonMotion132
import NearPureGrid132

/-! Two recipient copies are views of a single family of physical
marked packets. In particular there are no independently chosen
velocities or orders for the two colors of any donor label. -/
namespace RectangularH3.SmallWide.Near134
open RectangularH3.SmallWide.Near131 RectangularH3.SmallWide.Near132
open RectangularH3.SmallWide.Near133 RectangularH3.EarlyTransport46 RectangularH3.Packet
open scoped BigOperators
noncomputable section

variable {a b c r : ℕ} {M d w y : Fin a → ℕ}
variable (D : ∀ i, DonorPacketPlan (d i) (w i) (M i) (y i))

abbrev AllPackets := Σ i, PacketIndex (D i).n

abbrev allLength (p : AllPackets D) := (D p.1).lengthPred p.2+1

def raw (roster : (Σ i, Fin (M i)) ≃ Fin r) :
    (Σ p : AllPackets D, Fin (allLength D p)) ≃ Fin r :=
  (Equiv.sigmaAssoc (fun i p => Fin ((D i).lengthPred p+1))).trans
    ((Equiv.sigmaCongrRight (fun i => (D i).label)).trans roster)

@[simp] theorem raw_apply (roster : (Σ i, Fin (M i)) ≃ Fin r) (p : AllPackets D)
    (v : Fin (allLength D p)) :
    raw D roster ⟨p,v⟩ = cyclicPivotLabel97 roster p.1 ((D p.1).label ⟨p.2,v⟩) := rfl

variable (next dest : Equiv.Perm (Fin a))

abbrev firstSource (g : Fin a) := dest.symm g

abbrev secondSource (g : Fin a) := next.symm (firstSource dest g)

abbrev Receiving (g : Fin a) :=
  PacketIndex (D (firstSource dest g)).n ⊕ PacketIndex (D (secondSource next dest g)).n

abbrev view {g : Fin a} : Receiving D next dest g → AllPackets D
  | .inl p => ⟨firstSource dest g,p⟩
  | .inr p => ⟨secondSource next dest g,p⟩

def isSecondary {g : Fin a} : Receiving D next dest g → Bool
  | .inl _ => false
  | .inr _ => true

theorem view_injective (noFix : ∀ i, next i ≠ i) (g : Fin a) :
    Function.Injective (view D next dest (g:=g)) := by
  intro p q he
  have hn : secondSource next dest g ≠ firstSource dest g :=
    fun he => noFix _ ((congrArg next he).symm.trans (next.apply_symm_apply _))
  cases p <;> cases q
  · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  · exact False.elim (hn ((congrArg Sigma.fst he).symm))
  · exact False.elim (hn (congrArg Sigma.fst he))
  · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

abbrev rPred (g : Fin a) (p : Receiving D next dest g) :=
  let q := view D next dest p
  (D q.1).lengthPred q.2

def mask {g : Fin a} (p : Receiving D next dest g) :
    Finset (Fin (d (view D next dest p).1)) :=
  let q := view D next dest p
  if isSecondary D next dest p then (D q.1).secondary q.2 else ((D q.1).secondary q.2)ᶜ

def paint (u : Σ p : AllPackets D, Fin (allLength D p)) : Fin a → ℂ :=
  let i := u.1.1
  if h : u.2.val < d i then
    if (⟨u.2.val,h⟩ : Fin (d i)) ∈ (D i).secondary u.1.2 then axis (dest (next i))
    else axis (dest i)
  else axis (dest i)

private theorem paint_exact (p : AllPackets D) (t : Fin (d p.1)) :
    paint D next dest ⟨p,Fin.castLE (((D _).depth_le _).trans (Nat.le_succ _)) t⟩ =
      if t ∈ (D p.1).secondary p.2 then axis (dest (next p.1)) else axis (dest p.1) := by
  unfold paint
  exact dif_pos t.isLt

theorem paint_of_mask {g : Fin a} (p : Receiving D next dest g)
    (t : Fin (d (view D next dest p).1)) (ht : t ∈ mask D next dest p) :
    paint D next dest ⟨view D next dest p,
      Fin.castLE (((D _).depth_le _).trans (Nat.le_succ _)) t⟩ = axis g := by
  rw [paint_exact]
  cases p with
  | inl p =>
    change t ∈ ((D (firstSource dest g)).secondary p)ᶜ at ht
    have ht' := Finset.mem_compl.mp ht
    change (if t ∈ (D (firstSource dest g)).secondary p
      then axis (dest (next (firstSource dest g))) else axis (dest (firstSource dest g))) = axis g
    rw [if_neg ht',dest.apply_symm_apply]
  | inr p =>
    change t ∈ (D (secondSource next dest g)).secondary p at ht
    change (if t ∈ (D (secondSource next dest g)).secondary p
      then axis (dest (next (secondSource next dest g))) else axis (dest (secondSource next dest g))) = axis g
    rw [if_pos ht,next.apply_symm_apply,dest.apply_symm_apply]

def labels (roster : (Σ i, Fin (M i)) ≃ Fin r)
    (noFix : ∀ i, next i ≠ i) (g : Fin a) :
    (Σ p : Receiving D next dest g, Fin (rPred D next dest g p+1)) ↪ Fin r :=
  (Function.Embedding.sigmaMap ⟨view D next dest,view_injective D next dest noFix g⟩
    (fun _ => Function.Embedding.refl _)).trans (raw D roster).toEmbedding

theorem labels_apply (roster : (Σ i, Fin (M i)) ≃ Fin r)
    (noFix : ∀ i, next i ≠ i) {g : Fin a} (p : Receiving D next dest g)
    (v : Fin (rPred D next dest g p+1)) :
    labels D next dest roster noFix g ⟨p,v⟩ =
      raw D roster ⟨view D next dest p,v⟩ := rfl

abbrev degrees {g : Fin a} (p : Receiving D next dest g) (v : Fin (rPred D next dest g p+1)) :=
  (selected ((D _).depth_le (view D next dest p).2) (mask D next dest p) v).card

abbrev middle {g : Fin a} (p : Receiving D next dest g) (v : Fin (rPred D next dest g p+1)) :=
  physicalMiddle ((D _).depth_le (view D next dest p).2) (mask D next dest p) v

theorem derivative_sum (g : Fin a) :
    (∑ p : Receiving D next dest g, ∑ v, degrees D next dest p v) =
    M (firstSource dest g)*d (firstSource dest g)-y (firstSource dest g) +
      y (secondSource next dest g) := by
  rw [Fintype.sum_sum_type]
  have h₁ := (D (firstSource dest g)).primaryExact
  have h₂ := (D (secondSource next dest g)).secondaryExact
  change (∑ p, ∑ v, (selected ((D (firstSource dest g)).depth_le p)
    ((D (firstSource dest g)).secondary p)ᶜ v).card) +
      (∑ p, ∑ v, (selected ((D (secondSource next dest g)).depth_le p)
        ((D (secondSource next dest g)).secondary p) v).card) = _
  rw [h₁,h₂]

theorem ordinary_sum (g : Fin a) :
    (∑ p : Receiving D next dest g, (rPred D next dest g p+1)) =
    M (firstSource dest g) + M (secondSource next dest g) := by
  have hl (i : Fin a) : (∑ p, ((D i).lengthPred p+1)) = M i := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr (D i).label
  rw [Fintype.sum_sum_type]
  exact congrArg₂ Nat.add (hl _) (hl _)

theorem middle_sum (g : Fin a) :
    (∑ p : Receiving D next dest g, ∑ v, (middle D next dest p v).card) =
    M (firstSource dest g) + M (secondSource next dest g) +
      (M (firstSource dest g)*d (firstSource dest g)-y (firstSource dest g) +
        y (secondSource next dest g)) := by
  have hh (p : Receiving D next dest g) :
      (∑ v, (middle D next dest p v).card) =
      (rPred D next dest g p+1) + ∑ v, degrees D next dest p v := by
    simp only [middle,physical_middle_count,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_one]
  simp_rw [hh]
  rw [Finset.sum_add_distrib,ordinary_sum,derivative_sum]

#print axioms paint_of_mask
#print axioms derivative_sum
#print axioms middle_sum
end
end RectangularH3.SmallWide.Near134
