import FAV24SymbolicPacketPartition2039

namespace RectangularH3.FA2039S
open RectangularH3

namespace OwnerPacketPartition2039
variable {m d : ℕ} {G : Type*} (D : OwnerPacketPartition2039 m d G)

/-- One literal original owner row code. The evaluation position and
all active-arm coordinates live in the same original physical packet. -/
abbrev LocalCode := Σg:G,Σ_u:Fin (D.k g+D.q g),Unit⊕Fin d

def rowEval (x : D.LocalCode) : Fin m := D.mark x.1 x.2.1

def ordinaryCode (x : D.LocalCode) : Prop := ∃v:Unit,x.2.2=.inl v

noncomputable section
def codeRecipe {k : ℕ} (h : k+d=m) (x : D.LocalCode) : SlotRecipe2039 m k d :=
  evalRecipe2039 (D.rowEval x) (D.selectedEquiv h x.1 x.2.1)
    (D.kind x.1 x.2.1) (D.mask x.1 x.2.1) x.2.2

theorem codeRecipeWithin {k : ℕ} (h : k+d=m) (x : D.LocalCode) :
    RecipeWithin2039 (D.packetSet x.1) (D.codeRecipe h x) :=
  D.evalRecipeWithin h x.1 x.2.1 x.2.2

/-- If two rows of one original group occur together in a seat, then
they have the same evaluation mark or both are ordinary filler rows.
The equal-evaluation case is the genuine common complement recipe;
distinct ordinary marks do not use the kernel mask. -/
theorem codePairInj {k : ℕ} (h : k+d=m) (x y : D.LocalCode)
    (hg : x.1=y.1) (he : D.rowEval x=D.rowEval y ∨
      D.ordinaryCode x ∧ D.ordinaryCode y)
    (hp : (D.codeRecipe h x).pivot=(D.codeRecipe h y).pivot) : x=y := by
  rcases x with ⟨g,⟨u,v⟩⟩
  rcases y with ⟨g',⟨u',v'⟩⟩
  change g=g' at hg
  subst g'
  rcases he with he|⟨⟨z,hz⟩,⟨z',hz'⟩⟩
  · have hu : u=u' := D.mark_inj g he
    subst u'
    have hv : v=v' := D.evalRecipePrivatePivots h g u hp
    subst v'
    rfl
  · change v=.inl z at hz
    change v'=.inl z' at hz'
    subst v v'
    cases z
    cases z'
    have hu : u=u' := D.mark_inj g hp
    subst u'
    rfl

theorem codePairCompatible {k : ℕ} (h : k+d=m) (x y : D.LocalCode)
    (hg : x.1=y.1) (he : D.rowEval x=D.rowEval y ∨
      D.ordinaryCode x ∧ D.ordinaryCode y) :
    (D.codeRecipe h x).compatible (D.codeRecipe h y).pivot := by
  rcases x with ⟨g,⟨u,v⟩⟩
  rcases y with ⟨g',⟨u',v'⟩⟩
  change g=g' at hg
  subst g'
  rcases he with he|⟨⟨z,hz⟩,_⟩
  · have hu : u=u' := D.mark_inj g he
    subst u'
    exact D.evalRecipeTrueCompatibility h g u v v'
  · change v=.inl z at hz
    subst v
    trivial

/-- This is the uniform per-owner/per-seat private pivot theorem. Every
hypothesis is finite original-coordinate incidence; no rank test or
arity-specific matrix assumption is supplied. -/
theorem codesPrivateCompatible {k n : ℕ} (h : k+d=m)
    (code : Fin n↪D.LocalCode)
    (oneEval : ∀i j,(code i).1=(code j).1 →
      D.rowEval (code i)=D.rowEval (code j) ∨
        D.ordinaryCode (code i) ∧ D.ordinaryCode (code j)) :
    Function.Injective (fun i=>(D.codeRecipe h (code i)).pivot) ∧
      ∀i j,(D.codeRecipe h (code i)).compatible (D.codeRecipe h (code j)).pivot := by
  apply cross_packet_seat2039 (fun i=>D.codeRecipe h (code i))
    (fun i=>(code i).1) D.packetSet
  · exact fun i=>D.codeRecipeWithin h (code i)
  · exact D.packetDisjoint
  · intro i j hg hp
    exact code.injective (D.codePairInj h (code i) (code j) hg (oneEval i j hg) hp)
  · intro i j hg
    exact D.codePairCompatible h (code i) (code j) hg (oneEval i j hg)

end
end OwnerPacketPartition2039
#print axioms OwnerPacketPartition2039.codesPrivateCompatible
end RectangularH3.FA2039S
