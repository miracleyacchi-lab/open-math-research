import G29FullPair1011Local
import G29LiteralRoleTransport

namespace RectangularH3.External.G29.FullPair1011
open RectangularH3.Packet Matrix
noncomputable section
set_option maxRecDepth 16000

def group (b : Fin 32) : Fin 38 := ⟨5+b.val,by have := b.isLt; omega⟩
def slab (b : Fin 32) (s : Fin 2) : Fin 75 :=
  ⟨10+2*b.val+s.val,by have := b.isLt; have := s.isLt; omega⟩

theorem slab_group (b : Fin 32) (s : Fin 2) : classify (slab b s)=group b := by
  apply Fin.ext
  change (10+2*b.val+s.val)/2 = 5+b.val
  have := s.isLt
  omega

def slabEquiv (b : Fin 32) : Fin 2 ≃ {k : Fin 75 // classify k=group b} where
  toFun s := ⟨slab b s,slab_group b s⟩
  invFun k := ⟨k.val.val%2,Nat.mod_lt _ (by decide)⟩
  left_inv s := by
    apply Fin.ext
    change (10+2*b.val+s.val)%2=s.val
    have := s.isLt
    omega
  right_inv k := by
    apply Subtype.ext
    apply Fin.ext
    have h := congrArg Fin.val k.property
    change k.val.val/2=5+b.val at h
    change 10+2*b.val+k.val.val%2=k.val.val
    omega

def slabBack (b : Fin 32) : {k : Fin 75 // classify k=group b} ≃
    {k : Fin 75 // classify k=(5 : Fin 38)} :=
  (slabEquiv b).symm.trans (slabEquiv 0)

def permKey {n : ℕ} (e : Fin 608 ≃ Fin 608) (u : Fin 608 ⊕ Fin n) : Fin 608 ⊕ Fin n :=
  Sum.map e id u

theorem permKey_read {n : ℕ} (e : Fin 608 ≃ Fin 608) (x : ListOf 608 n) (u : Fin 608 ⊕ Fin n) :
    valAt (x ∘ e.symm) (permKey e u) = valAt x u := by
  cases u <;> simp [valAt,permKey]

def transportZ (b : Fin 32) (w : Coords 75) (k : Fin 75) : ℂ :=
  if h : classify k=group b then w (slabBack b ⟨k,h⟩).val else 0

def movedRows (b : Fin 32) (e : Fin 608 ≃ Fin 608) (j : Column) : WideRow 608 25 47 75 :=
  ((permKey e (actualRows j).1.1,permKey e (actualRows j).1.2),transportZ b (actualRows j).2)

theorem movedRows_support (b : Fin 32) (e : Fin 608 ≃ Fin 608) (j : Column) (k : Fin 75)
    (h : classify k ≠ group b) : (movedRows b e j).2 k=0 := by
  exact dif_neg h

theorem movedRows_surjective (b : Fin 32) (e : Fin 608 ≃ Fin 608) :
    Function.Surjective (wideBlock classify (group b) (movedRows b e)
      (witnessX ∘ e.symm) (witnessY ∘ e.symm)).mulVec := by
  let er : WideBlockIndex classify (group b) 25 47 ≃ Phys :=
    Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (slabBack b))
  apply wideBlock_surj_by_role classify classify 5 (group b) actualRows (movedRows b e)
    witnessX witnessY (witnessX ∘ e.symm) (witnessY ∘ e.symm) er (.refl _)
  · intro p j
    exact congrFun (permKey_read e witnessX (actualRows j).1.1) p.1
  · intro p j
    exact congrFun (permKey_read e witnessY (actualRows j).1.2) p.2.1
  · intro p j
    change transportZ b (actualRows j).2 p.2.2.val = _
    unfold transportZ
    rw [dif_pos p.2.2.property]
    rfl
  · exact block1011_surjective

#print axioms movedRows_surjective
#print axioms movedRows_support
end
end RectangularH3.External.G29.FullPair1011
