import X2PaperOriginalLabels2159
import X2FreshReceiverOut2113

namespace RectangularH3.X2
open Module Submodule RectangularH3.EarlyTransport46

variable {K : Type*} [Field K]

/-- Keep the same physical Ug and g.Next already chosen by i.
The original floor roster now supplies the entire capacity for the
fresh g.Out, including the literal owner size and both dimensions.
The only remaining allocation issue is that g.Out must be a fresh
owner label, which is separate from this rank calculation. -/
theorem x2_paper_same_receiver_banks2159 {a b R : ℕ} (ha : 0<a)
    (G : Equiv.Perm (Fin a)) (g : Fin a) (Ug GN : Submodule K (Fin b→K))
    (hN : GN⊔Ug=⊤) :
    let M := balancedOwner100 a R
    let d := fun u=> M u+M (finRotate a u)-b
    let out := G.trans (finRotate a)
    (∀u,2≤d u) → (∀u,d u<b-M (out u)) →
    finrank K Ug=M g → finrank K GN=M (finRotate a g) →
    ∃ GO : Submodule K (Fin b→K),
      GO⊔Ug=⊤ ∧ finrank K GO=M (out g) ∧
      finrank K (Ug⊓GN : Submodule K (Fin b→K))=d g ∧
      finrank K (Ug⊓GO : Submodule K (Fin b→K))=M g+M (out g)-b ∧
      Disjoint (Ug⊓GN) (Ug⊓GO) := by
  intro M d out hD hOut hUg hGN
  obtain ⟨hM,hPair,hTriple⟩ := x2_paper_floor_cotype2159 ha G hD hOut
  have hDim : finrank K (Ug⊓GN : Submodule K (Fin b→K))=d g := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq GN Ug
    rw [hN,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
      inf_comm GN Ug,hGN,hUg] at h
    change _=M g+M (finRotate a g)-b
    omega
  let o := M g+M (out g)-b
  have hCap : finrank K (Ug⊓GN : Submodule K (Fin b→K))+o≤finrank K Ug := by
    rw [hDim,hUg]
    have h₁ := hPair g (finRotate a g)
    have h₂ := hPair g (out g)
    change b≤M g+M (finRotate a g) at h₁
    change b≤M g+M (out g) at h₂
    have h₃ := hTriple g
    change M g+M (finRotate a g)+M (out g)≤2*b at h₃
    change M g+M (finRotate a g)-b+(M g+M (out g)-b)≤M g
    omega
  obtain ⟨GO,hGO,hDGO,hInt,hDis⟩ := x2_fresh_receiver_out2113 Ug GN o hCap
  refine ⟨GO,hGO,?_,hDim,hInt,hDis⟩
  rw [hDGO,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hUg]
  change M g+M (out g)-b+(b-M g)=M (out g)
  have h₀ := hM g
  have h₁ := hPair g (out g)
  change M g≤b at h₀
  change b≤M g+M (out g) at h₁
  omega

#print axioms x2_paper_same_receiver_banks2159
end RectangularH3.X2
