import U2Vand79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3100000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly

variable {d p h:ℕ} {s:C m} {x y:ℂ}

def odds (p:ℕ) (s:C m) (y:ℂ) (d:ℕ) : Submodule ℂ (C m) :=
  span ℂ (Set.range fun j:Fin d=>powRow p s y (2*j.val+1))

def evens (p:ℕ) (s:C m) (y:ℂ) (d:ℕ) : Submodule ℂ (C m) :=
  span ℂ (Set.range fun j:Fin d=>powRow p s y (2*j.val))

def oddIdx (d:ℕ) (j:Fin d) : Fin (2*d) := ⟨2*j.val+1,by omega⟩
def evenIdx (d:ℕ) (j:Fin d) : Fin (2*d) := ⟨2*j.val,by omega⟩

theorem odds_dim (hp:p≤m) (bd:2*d≤p) (hs:Function.Injective s) (y:ℂ) :
    finrank ℂ ↥(odds p s y d)=d := by
  have li:=(off_axes hp hs ∅ (n:=2*d) (by simpa using bd) y).1
  have inj:Function.Injective (oddIdx d):=by
    intro i j he
    have a:2*i.val+1=2*j.val+1:=congrArg Fin.val he
    exact Fin.ext (by omega)
  exact (finrank_span_eq_card (li.comp _ inj)).trans (Fintype.card_fin _)

theorem odd_mono (le:h≤d) : odds p s y h ≤ odds p s y d := by
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨Fin.castLE le j,rfl⟩

theorem shift_down (ny:∀i,s i≠y) :
    (odds p s y d).map (diagonal (weight s y))=evens p s y d := by
  have eq:(diagonal (weight s y)) ∘ (fun j:Fin d=>powRow p s y (2*j.val+1)) =
      fun j:Fin d=>powRow p s y (2*j.val) := by
    funext j i
    change (s i-y)⁻¹ * powRow p s y _ i=_
    simp only [powRow]
    split
    · rw [pow_succ',inv_mul_cancel_left₀ (sub_ne_zero.mpr (ny i))]
    exact mul_zero _
  rw [odds,Submodule.map_span,←Set.range_comp,eq,evens]

theorem alternating (hp:p≤m) (bd:2*d≤p) (hs:Function.Injective s) (y:ℂ) :
    Disjoint (odds p s y d) (evens p s y d) := by
  have li:=(off_axes hp hs ∅ (n:=2*d) (by simpa using bd) y).1
  have dj:Disjoint (Set.range (oddIdx d)) (Set.range (evenIdx d)):=by
    apply Set.disjoint_left.mpr
    rintro _ ⟨j,rfl⟩ ⟨k,e⟩
    have g:2*k.val=2*j.val+1:=congrArg Fin.val e
    omega
  have q:=li.disjoint_span_image dj
  rw [←Set.range_comp,←Set.range_comp] at q
  exact q

theorem clear (hp:p≤m) (hs:Function.Injective s) (y:ℂ) (I:Finset (Fin m)) (room:2*d+I.card≤p) :
    Disjoint (baseCols I) (odds p s y d ⊔ evens p s y d) := by
  apply (off_axes hp hs I room y).2.mono_right
  apply sup_le
  · apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨oddIdx d j,rfl⟩
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨evenIdx d j,rfl⟩

#print axioms odds_dim
#print axioms shift_down
#print axioms alternating
#print axioms clear
end Receiver79
end
end RectangularH3.U2Jan.High77
