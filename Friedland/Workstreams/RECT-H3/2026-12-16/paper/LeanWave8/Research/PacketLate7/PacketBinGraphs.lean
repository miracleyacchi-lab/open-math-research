import PacketCharges

/-!
# Raw quotient maps with independent donor labels

Use a single coordinate subspace for the donor. For *every* projected
matrix Y, the map (x,z) ↦ z + xY is surjective and has the m explicitly
independent graph labels (e_i,−Y_i) as kernel basis. This removes the
need to perturb a degenerate projected matrix to a surjection.
-/
namespace RectangularH3.Packet.Bin
open Matrix

noncomputable section
variable {m k b a r : ℕ} (E : Fin m ⊕ Fin k ≃ Fin b)
    (Y : Fin m → Coords k)

def donor (i : Fin m) : Coords b := fun p => if E (.inl i)=p then 1 else 0

def tailLabel (z : Coords k) : Coords b := fun p => Sum.elim (fun _ => 0) z (E.symm p)

def projection : Coords b →ₗ[ℂ] Coords k where
  toFun x j := x (E (.inr j)) + ∑ i, x (E (.inl i)) * Y i j
  map_add' x y := by
    funext j
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,Finset.mul_sum,mul_assoc]

def graph (i : Fin m) : Coords b := donor E i - tailLabel E (Y i)

theorem project_donor (i : Fin m) : projection E Y (donor E i) = Y i := by
  funext j
  simp [projection,donor,E.injective.eq_iff]

theorem project_tail (z : Coords k) : projection E Y (tailLabel E z) = z := by
  funext j
  simp [projection,tailLabel]

theorem project_onto : Function.Surjective (projection E Y) :=
  fun z => ⟨tailLabel E z,project_tail E Y z⟩

theorem project_graph (i : Fin m) : projection E Y (graph E Y i) = 0 := by
  rw [graph,map_sub,project_donor,project_tail,sub_self]

theorem graph_coord (i l : Fin m) :
    graph E Y i (E (.inl l)) = if i=l then 1 else 0 := by
  simp [graph,donor,tailLabel,E.injective.eq_iff]

theorem graph_independent : LinearIndependent ℂ (graph E Y) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f h l
  have he := congrFun h (E (.inl l))
  simpa [Finset.sum_apply,Pi.smul_apply,graph_coord] using he

theorem donor_independent : LinearIndependent ℂ (donor E) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f h l
  have he := congrFun h (E (.inl l))
  simpa [Finset.sum_apply,Pi.smul_apply,donor,E.injective.eq_iff] using he

theorem graph_recover (v : Coords b) (h : projection E Y v = 0) :
    ∑ i, v (E (.inl i)) • graph E Y i = v := by
  funext p
  obtain ⟨i,rfl⟩ := E.surjective p
  cases i with
  | inl l => simp [Finset.sum_apply,Pi.smul_apply,graph_coord]
  | inr j =>
    have hx := congrFun h j
    change v (E (.inr j)) + ∑ i, v (E (.inl i)) * Y i j = 0 at hx
    simp [Finset.sum_apply,Pi.smul_apply,graph,donor,tailLabel,E.injective.eq_iff,
      Finset.sum_neg_distrib]
    exact (eq_neg_of_add_eq_zero_left hx).symm

theorem graph_owner (x : ListOf r a) (y : ListOf r b) (v : Coords a)
    (lab : Fin m → Fin r) (hx : ∀ i, x (lab i) = v)
    (hy : ∀ i, y (lab i) = graph E Y i) :
    LinearMap.ker (projection E Y) ≤ ownerSpan x y v := by
  intro u hu
  rw [← graph_recover E Y u hu]
  refine (ownerSpan x y v).sum_mem fun i _ => (ownerSpan x y v).smul_mem _ ?_
  exact Submodule.subset_span ⟨lab i,hx i,(hy i).symm⟩

end
#print axioms project_onto
#print axioms graph_independent
#print axioms donor_independent
#print axioms graph_owner
end RectangularH3.Packet.Bin
