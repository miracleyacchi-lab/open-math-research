import SteinerProduct23
import SteinerCyclic23
import PencilSteinerThirteen

namespace RectangularH3.ShortPencil.Steiner

open Finset
noncomputable section
variable {t m : ℕ} (D : Design t m)

abbrev Incidence := Σ l : Fin m, ↑((D.line l).offDiag)
abbrev AllPairs (t : ℕ) := ↑((univ : Finset (Fin t)).offDiag)

def forgetLine (p : Incidence D) : AllPairs t :=
  ⟨p.2.val, mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp p.2.property).2.2⟩⟩

theorem forget_surjective : Function.Surjective (forgetLine D) := by
  rintro ⟨⟨i,j⟩,hp⟩
  have hij := (mem_offDiag.mp hp).2.2
  obtain ⟨l,k,hl,_,_⟩ := D.cover i j hij
  refine ⟨⟨l,⟨(i,j),?_⟩⟩,rfl⟩
  rw [hl,mem_offDiag]
  exact ⟨by simp,by simp,hij⟩

theorem cards_incidence (h₃ : ∀ l, (D.line l).card=3) :
    Fintype.card (Incidence D) = Fintype.card (AllPairs t) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe,offDiag_card,h₃,card_univ,Fintype.card_fin,
    Finset.sum_const,nsmul_eq_mul]
  have He := D.budget
  rw [Nat.mul_sub_left_distrib,Nat.mul_one] at He
  change m*6=t*t-t
  simpa [Nat.mul_assoc,Nat.mul_comm] using He

theorem forget_injective (h₃ : ∀ l, (D.line l).card=3) :
    Function.Injective (forgetLine D) :=
  (Fintype.bijective_iff_surjective_and_card _).2
    ⟨forget_surjective D,cards_incidence D h₃⟩ |>.1

theorem unique_line (h₃ : ∀ l, (D.line l).card=3) {i j : Fin t} (hij : i≠j)
    {l k : Fin m} (hiL : i∈D.line l) (hjL : j∈D.line l)
    (hiK : i∈D.line k) (hjK : j∈D.line k) : l=k := by
  have e : (⟨l,⟨(i,j),mem_offDiag.mpr ⟨hiL,hjL,hij⟩⟩⟩ : Incidence D) =
      ⟨k,⟨(i,j),mem_offDiag.mpr ⟨hiK,hjK,hij⟩⟩⟩ :=
    forget_injective D h₃ rfl
  exact congrArg Sigma.fst e

def pickLine {i j : Fin t} (h : i≠j) : Fin m :=
  Classical.choose (D.cover i j h)

def pickThird {i j : Fin t} (h : i≠j) : Fin t :=
  Classical.choose (Classical.choose_spec (D.cover i j h))

theorem pickSpec {i j : Fin t} (h : i≠j) :
    D.line (pickLine D h)={i,j,pickThird D h} ∧ i≠pickThird D h ∧ j≠pickThird D h :=
  Classical.choose_spec (Classical.choose_spec (D.cover i j h))

def designOp (i j : Fin t) : Fin t :=
  if h : i=j then i else pickThird D h

theorem designOp_of_line (h₃ : ∀ l, (D.line l).card=3) {i j k : Fin t}
    (hij : i≠j) {l : Fin m} (E : D.line l={i,j,k}) :
    designOp D i j=k := by
  have spec := pickSpec D hij
  have hl : pickLine D hij=l := unique_line D h₃ hij
    (by rw [spec.1]; simp) (by rw [spec.1]; simp) (by rw [E]; simp) (by rw [E]; simp)
  have hh : pickThird D hij∈D.line l := by rw [←hl,spec.1]; simp
  rw [E,mem_insert,mem_insert,mem_singleton] at hh
  rw [designOp,dif_neg hij]
  exact (hh.resolve_left spec.2.1.symm).resolve_left spec.2.2.symm

/-- Cardinal equality makes the occurrence-to-edge map injective.
Thus a real triple design gives a canonical Steiner law, without an
assumption that its supplied choices of covering lines are coherent. -/
def lawOfDesign (h₃ : ∀ l, (D.line l).card=3) : SteinerLaw (Fin t) where
  op := designOp D
  idem x := by simp [designOp]
  comm i j := by
    by_cases h : i=j
    · subst j; rfl
    obtain ⟨sp,hi,hj⟩ := pickSpec D h
    have E : D.line (pickLine D h)={j,i,pickThird D h} := by
      rw [sp]
      ext u
      simp only [mem_insert,mem_singleton]
      tauto
    rw [designOp_of_line D h₃ (Ne.symm h) E,designOp,dif_neg h]
  inv i j := by
    by_cases h : i=j
    · subst j; simp [designOp]
    obtain ⟨sp,hi,hj⟩ := pickSpec D h
    have E : D.line (pickLine D h)={i,pickThird D h,j} := by
      rw [sp]
      ext u
      simp only [mem_insert,mem_singleton]
      tauto
    have hh : designOp D i j=pickThird D h := by rw [designOp,dif_neg h]
    rw [hh,designOp_of_line D h₃ hi E]

theorem thirteen_triangles : ∀ l : Fin 26, (thirteen.line l).card=3 := by
  decide +kernel

def thirteenLaw : SteinerLaw (Fin 13) := lawOfDesign thirteen thirteen_triangles

#print axioms lawOfDesign
#print axioms thirteenLaw
end
end RectangularH3.ShortPencil.Steiner
