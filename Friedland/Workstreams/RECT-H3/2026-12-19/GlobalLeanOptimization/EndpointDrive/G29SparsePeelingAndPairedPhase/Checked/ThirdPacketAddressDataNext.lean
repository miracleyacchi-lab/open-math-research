import ThirdPacketContiguousNext

namespace RectangularH3.EarlyTransport46

/-- One class's original-label packing. All original receiver positions
are represented exactly once by packet-offset pairs and use a single actual
route. Zero-sized paid edges have no offsets. -/
structure ThirdPacketAddressDataNext {I G : Type} (S : I → ℕ) (Q : G → ℕ)
    (P : ℕ) (ok : I → G → Prop) where
  Packet : Type
  sz : Packet → ℕ
  dst : Packet → G
  src : Packet → I
  start : Packet → ℕ
  addr : (Σ t, Fin (sz t)) ≃ (Σ g, Fin (Q g))
  route : (Σ g, Fin (Q g)) ≃ (Σ i, Fin (S i))
  sizes : ∀ t, sz t = 0 ∨ P ≤ sz t ∧ sz t ≤ 2*P-1
  address : ∀ t i, (addr ⟨t,i⟩).1 = dst t ∧
    (addr ⟨t,i⟩).2.val = start t + i.val
  origin : ∀ t i, (route (addr ⟨t,i⟩)).1 = src t
  legal : ∀ x, ok (route x).1 x.1


open scoped BigOperators
noncomputable section

def thirdPacketAddressData_of_allocations_next {n : ℕ} {G : Type} [Fintype G]
    (P : ℕ) (hP : 0<P) (A : Fin n → G → ℕ) (M : Fin n → ℕ) (Q : G → ℕ)
    (ok : Fin n → G → Prop)
    (row : ∀ i, (∑ g, A i g)=M i) (col : ∀ g, (∑ i, A i g)=Q g)
    (hsizes : ∀ i g, A i g=0 ∨ P≤A i g)
    (hlegal : ∀ i g, 0<A i g → ok i g) : ThirdPacketAddressDataNext M Q P ok := by
  classical
  let S (g : G) (i : Fin n) := Fin (splitThirdPacketNext P (A i g)).length
  let T := Σ g : G, Σ i : Fin n, S g i
  let sz (u : T) := thirdPacketSizeNext P (A u.2.1 u.1) u.2.2
  let intr (g : G) :
      (Σ u : Σ i : Fin n, S g i, Fin (sz ⟨g,u⟩)) ≃ (Σ i : Fin n, Fin (A i g)) :=
    (Equiv.sigmaAssoc (fun (i : Fin n) (j : S g i) => Fin (sz ⟨g,i,j⟩))).trans
      (Equiv.sigmaCongrRight (fun i => thirdPacketInnerNext P (A i g) hP (hsizes i g)))
  let mid : (Σ u : T, Fin (sz u)) ≃ (Σ g, Σ i, Fin (A i g)) :=
    (Equiv.sigmaAssoc (fun (g : G) (u : Σ i : Fin n, S g i) => Fin (sz ⟨g,u⟩))).trans
      (Equiv.sigmaCongrRight intr)
  let pack : (Σ g, Σ i, Fin (A i g)) ≃ (Σ g, Fin (Q g)) :=
    Equiv.sigmaCongrRight (fun g => thirdPacketOuterNext (fun i => A i g) (Q g) (col g))
  let route := pack.symm.trans (groupedPacketRoute A M row)
  let start (u : T) :=
    (∑ z : Fin u.2.1, A (Fin.castLE u.2.1.isLt.le z) u.1) +
    ∑ z : Fin u.2.2, thirdPacketSizeNext P (A u.2.1 u.1) (Fin.castLE u.2.2.isLt.le z)
  refine ⟨T,sz,Sigma.fst,fun t => t.2.1,start,mid.trans pack,route,?_,?_,?_,?_⟩
  · intro u
    apply Or.inr
    exact splitThirdPacketNext_mem P (A u.2.1 u.1) (sz u) hP (List.getElem_mem _)
  · rintro ⟨g,i,j⟩ t
    refine ⟨rfl,?_⟩
    change (thirdPacketOuterNext (fun i => A i g) (Q g) (col g)
      ⟨i,thirdPacketInnerNext P (A i g) hP (hsizes i g) ⟨j,t⟩⟩).val = _
    rw [thirdPacketOuterNext_value,thirdPacketInnerNext_value]
    exact (Nat.add_assoc _ _ _).symm
  · rintro ⟨g,i,j⟩ t
    change ((groupedPacketRoute A M row) (pack.symm (pack (mid ⟨⟨g,i,j⟩,t⟩)))).1 = i
    rw [Equiv.symm_apply_apply]
    rfl
  · intro x
    generalize hback : pack.symm x = u
    rcases u with ⟨g,i,t⟩
    have hx : x = pack ⟨g,i,t⟩ := (pack.apply_symm_apply x).symm.trans (congrArg pack hback)
    rw [hx]
    change ok ((groupedPacketRoute A M row) (pack.symm (pack ⟨g,i,t⟩))).1 g
    rw [Equiv.symm_apply_apply]
    exact hlegal i g (Nat.zero_lt_of_lt t.isLt)

#print axioms thirdPacketAddressData_of_allocations_next
end
end RectangularH3.EarlyTransport46
