import NearGenuineToken131
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-! Count literal occurrences of a token in the checked earliest-pivot
family, not a surrogate token menu or a count taken from the paper. -/
namespace RectangularH3.SmallWide.Near133
open RectangularH3.Packet RectangularH3.SmallWide.Near131
open Finset
noncomputable section

abbrev Occ (p d : ℕ) := Fin (p+1) × Fin d

def token {p d : ℕ} (hp : d ≤ p) (w : Occ p d) : Fin d :=
  chosenToken131 hp w.1 w.2

def occurrencePair {p d : ℕ} (hp : d ≤ p) : Occ p d ↪ ℕ × ℕ :=
  ⟨fun w => (w.1.val,(packetPick97 hp w.1 w.2).val), by
    rintro ⟨v,i⟩ ⟨w,j⟩ h
    have hv : v = w := Fin.ext (congrArg Prod.fst h)
    subst w
    have hi : i=j := (packetPick97 hp v).injective (Fin.ext (congrArg Prod.snd h))
    rw [hi]⟩

def tokFiber {p d : ℕ} (hp : d ≤ p) (i : Fin d) : Finset (Occ p d) :=
  Finset.univ.filter (fun w => token hp w=i)

theorem mem_occurrence_fiber_image {p d : ℕ} (hp : d ≤ p) (i : Fin d) (v j : ℕ) :
    (v,j) ∈ (tokFiber hp i).map (occurrencePair hp) ↔
      v < p+1 ∧ j < p+1 ∧ chooses d v j ∧ min v j = i.val := by
  classical
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨V,t⟩,ht,he⟩
    have hv : V.val = v := congrArg Prod.fst he
    have hj : (packetPick97 hp V t).val = j := congrArg Prod.snd he
    rw [← hv,← hj]
    have hc : token hp (V,t)=i := (Finset.mem_filter.mp ht).2
    refine ⟨V.isLt,(packetPick97 hp V t).isLt,
      (earliest_iff_chooses131 hp V _).mp ⟨t,rfl⟩,?_⟩
    exact congrArg Fin.val hc
  · rintro ⟨hv,hj,hc,hm⟩
    let V : Fin (p+1) := ⟨v,hv⟩
    let J : Fin (p+1) := ⟨j,hj⟩
    obtain ⟨t,ht⟩ := (earliest_iff_chooses131 hp V J).mpr hc
    refine ⟨(V,t), Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · apply Fin.ext
      change min v (packetPick97 hp V t).val = i.val
      rw [ht]
      exact hm
    · exact Prod.ext rfl (congrArg Fin.val ht)

def fixedFirst (i : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩

def fixedSecond (i : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨fun v => (v,i),fun _ _ h => congrArg Prod.fst h⟩

theorem token_fibre_exact {p d : ℕ} (hp : d ≤ p) (i : Fin d) :
    (tokFiber hp i).card = tokenWeight d (p+1) i.val := by
  classical
  let A := (Finset.Icc (i.val+1) d).map (fixedFirst i.val)
  let B := (Finset.Ico (i.val+1) (p+1)).map (fixedSecond i.val)
  have hA (v j : ℕ) : (v,j) ∈ A ↔ v=i.val ∧ j∈Finset.Icc (i.val+1) d := by
    change (v,j) ∈ (Finset.Icc (i.val+1) d).map (fixedFirst i.val) ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨u,hu,he⟩
      have hq : u=j := congrArg Prod.snd he
      exact ⟨(congrArg Prod.fst he).symm,hq ▸ hu⟩
    · rintro ⟨rfl,hj⟩
      exact ⟨j,hj,rfl⟩
  have hB (v j : ℕ) : (v,j) ∈ B ↔ j=i.val ∧ v∈Finset.Ico (i.val+1) (p+1) := by
    change (v,j) ∈ (Finset.Ico (i.val+1) (p+1)).map (fixedSecond i.val) ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨u,hu,he⟩
      have hq : u=v := congrArg Prod.fst he
      exact ⟨(congrArg Prod.snd he).symm,hq ▸ hu⟩
    · rintro ⟨rfl,hv⟩
      exact ⟨v,hv,rfl⟩
  have him : (tokFiber hp i).map (occurrencePair hp) = A ∪ B := by
    ext ⟨v,j⟩
    rw [mem_occurrence_fiber_image,Finset.mem_union,hA,hB]
    constructor
    · rintro ⟨hv,_,hc,hm⟩
      exact (chooses_token_iff i.isLt hv).mp ⟨hc,hm⟩
    · intro h
      have hi := i.isLt
      have hv : v < p+1 := by
        rcases h with ⟨rfl,_⟩ | ⟨_,hv⟩
        · omega
        · exact (Finset.mem_Ico.mp hv).2
      have hj : j < p+1 := by
        rcases h with ⟨_,hj⟩ | ⟨rfl,_⟩
        · have hj := (Finset.mem_Icc.mp hj).2
          omega
        · omega
      exact ⟨hv,hj,(chooses_token_iff i.isLt hv).mpr h⟩
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨v,j⟩ ha hb
    have hv := ((hA v j).mp ha).1
    have hh := (Finset.mem_Ico.mp ((hB v j).mp hb).2).1
    omega
  rw [← Finset.card_map (f := occurrencePair hp), him, Finset.card_union_of_disjoint hd]
  simp only [A,B,Finset.card_map,tokenWeight]

#print axioms mem_occurrence_fiber_image
#print axioms token_fibre_exact
end
end RectangularH3.SmallWide.Near133
