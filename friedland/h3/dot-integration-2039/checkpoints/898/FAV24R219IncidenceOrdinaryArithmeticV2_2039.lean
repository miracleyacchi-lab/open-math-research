import FAV24R219IncidenceReceiverArithmeticV3_2039
import FAV24IncidenceOrdinarySeats2039
open scoped BigOperators
namespace RectangularH3.FA2039S.R219Incidence2039

theorem full_le_four : ∀i:Fin 13,(full i).card≤4 := by decide +kernel
theorem free_at_least_four : ∀g:Fin 13,4≤ell g-specialM g := by decide +kernel
theorem positiveK : ∀g:Fin 13,0<K g := by decide +kernel
theorem smallK_all : ∀g h:Fin 13,K g≤m h := by decide +kernel

abbrev OrdI (g:Fin 13):= {i:Fin 13//i∈ordinary g}
abbrev PinnedI (g i:Fin 13):= {h:OrdI g//h.val∈full i}

theorem pinned_card (g i:Fin 13):Fintype.card (PinnedI g i)≤ell g-specialM g := by
 classical
 let emb:PinnedI g i↪{h:Fin 13//h∈full i}:=
    ⟨fun h=>⟨h.val.val,h.property⟩,by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z:{h:Fin 13//h∈full i}=>z.val) h⟩
 have h:=Fintype.card_le_of_injective emb emb.injective
 -- Fintype.card_coe is the standard Finset-subtype cardinal lemma.
 have h' : Fintype.card (PinnedI g i)≤(full i).card:=by
   simpa using h
 exact le_trans h' (le_trans (full_le_four i) (free_at_least_four g))

theorem avail_card (g:Fin 13) :
 Fintype.card (Σi:OrdI g,Fin (m i.val))=avail g := by
 classical
 rw [Fintype.card_sigma]
 simp only [Fintype.card_fin]
 exact Finset.sum_coe_sort (ordinary g) m

#print axioms full_le_four
#print axioms free_at_least_four
#print axioms positiveK
#print axioms smallK_all
#print axioms pinned_card
#print axioms avail_card
end RectangularH3.FA2039S.R219Incidence2039
