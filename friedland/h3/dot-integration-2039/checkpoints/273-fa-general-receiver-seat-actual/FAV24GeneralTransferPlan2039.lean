import FAV24GeneralPhysicalChart2039

namespace RectangularH3.FA2039S
open RectangularH3 Matrix

/-- One actual packet transfer recipe on its source and successor owner
labels. The indexed local dimensions belong to the same receiver row.
Only label incidence, coordinate equivalence and actual scalar leading
values are supplied; not a geometric rank or arbitrary projected arm. -/
structure TransferRecipePlan2039 {a b c r : ℕ} {Q P H : Type*}
    [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq H]
    (C : PhysicalChart2039 a b c r Q P H) (g : Fin a) (eval : Fin r)
    {n s d : ℕ} (mark : Fin n → Fin r) (markNext : Fin s → Fin r)
    (R : SlotRecipe2039 n (b-s) d) where
  p : P
  destEq : C.dest p=g
  evalEq : C.evalMark p=eval
  localQ : Fin n↪Q
  localPhysical : ∀i,C.l (localQ i)=mark i
  e : Fin (b-s)⊕Fin d≃Fin n
  sel : Fin d
  kind : Bool
  mask : Fin n → Bool
  sign : ℂ
  nz : sign≠0
  recipeEq : R=transferRecipe2039 e sel kind mask
  selectEq : localQ (e (.inr sel))=C.q0 p
  supportEq : ∀q,cofactorIndexSupport2039 C.src C.q0 C.qs q p → q∈Set.range localQ
  disj : ∀i,C.src p i=true→∀j,localQ (e (.inr j))≠C.qs p i
  basisIndex : Fin b≃Fin (b-s)⊕Fin s
  basisEq : ∀i,C.basis p i=
    Sum.elim (fun j=>mark (e (.inl j))) markNext (basisIndex i)
  nextComplement : ∀i,C.src p i=false→∃j,C.basis p i=markNext j
  leadEq : ∀i q,cofactorIndexSupport2039 C.src C.q0 C.qs q p→
    C.lead i q p=if i=g then physicalLeadSelect2039 localQ e sel kind mask sign q else 0

namespace TransferRecipePlan2039
noncomputable section
variable {a b c r : ℕ} {Q P H : Type*} [Fintype Q] [Fintype P]
  [DecidableEq Q] [DecidableEq H]
variable {C : PhysicalChart2039 a b c r Q P H} {g : Fin a} {eval : Fin r}
  {n s d : ℕ} {mark : Fin n → Fin r} {markNext : Fin s → Fin r}
  {R : SlotRecipe2039 n (b-s) d}

/-- The actual transfer follows for every Y,Z on which the *real*
receiver construction supplies the standard quotient and Spark.
These rank conditions are consumed internally by the next bridge,
not required by an input combinatorial packet plan. -/
theorem physical_box (D : TransferRecipePlan2039 C g eval mark markNext R)
    (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ)
    (quot : Packet.QuotientSplit (Matrix.of (fun i j=>Y (markNext i) j)) F)
    (Ur : Function.Surjective (Matrix.of (fun i j=>Y (markNext i) j)).mulVec)
    (spark : Packet.Spark (Matrix.of (fun i j=>Y (mark i) j)*F)) :
    Packet.box (Packet.axis g)
      (Matrix.vecMul (R.row (Matrix.of (fun i j=>Y (mark i) j)*F))
        (Matrix.of (fun i j=>Y (mark i) j))) (Z eval)∈(C.mat Y Z).mulVecLin.range := by
  classical
  have kills (i : Fin b) (hi : C.src D.p i=false) : Matrix.vecMul (Y (C.basis D.p i)) F=0 := by
    obtain ⟨j,eq⟩ := D.nextComplement i hi
    rw [eq]
    exact congrFun quot.killed j
  have Munit : IsUnit (packetBasis2039 Y (C.basis D.p)) := by
    have hu := packetComplementUnit2039 (Matrix.of (fun i j=>Y (mark i) j))
      (Matrix.of (fun i j=>Y (markNext i) j)) F quot Ur spark D.e D.basisIndex
    have eq : packetBasis2039 Y (C.basis D.p)=Matrix.of (fun i j=>Sum.elim
        (fun t=>Y (mark (D.e (.inl t))) j)
        (fun t=>Y (markNext t) j) (D.basisIndex i)) := by
      ext i j
      change Y (C.basis D.p i) j=_
      rw [D.basisEq i]
      have read (z:Fin (b-s)⊕Fin s) :
          Y (Sum.elim (fun t=>mark (D.e (.inl t))) markNext z) j =
            Sum.elim (fun t=>Y (mark (D.e (.inl t))) j)
              (fun t=>Y (markNext t) j) z := by
        cases z <;> rfl
      exact read (D.basisIndex i)
    rw [eq]
    exact hu
  have actualEval (q : Q) (h : cofactorIndexSupport2039 C.src C.q0 C.qs q D.p) : C.u q=eval := by
    rcases h with h|⟨i,hi,h⟩
    · rw [h,C.hu0,D.evalEq]
    · rw [h,C.hus D.p i hi,D.evalEq]
  rw [D.recipeEq]
  exact physical_transfer_recipe2039 C.owner C.next C.l C.u Y Z C.lead
    C.source C.basis C.src C.q0 C.qs C.hl0 C.hls D.p g eval
    D.localQ mark D.localPhysical F kills spark D.e D.sel D.selectEq D.supportEq
    D.disj Munit D.kind D.mask D.sign D.nz actualEval D.leadEq

end
end TransferRecipePlan2039
#print axioms TransferRecipePlan2039.physical_box
end RectangularH3.FA2039S
