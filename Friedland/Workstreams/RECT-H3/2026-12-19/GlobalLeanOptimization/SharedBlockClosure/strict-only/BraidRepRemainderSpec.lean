import BraidRep25
import BraidCoordinateQuotient

open BraidRep25Audit
namespace BraidRepRemainderSpec
open scoped BigOperators

/-- The still-unrealized six shared satellite slots, with zero-based
group member indices and one-based receiving lanes. -/
def primaryGroup (v : Fin 6) : Fin 60 := ⟨46+v.val,by have h := v.isLt; omega⟩
def secondaryGroup (v : Fin 6) : Fin 60 := ⟨50+v.val,by have h := v.isLt; omega⟩
def groupLane (v : Fin 6) : Fin 64 := ⟨1+v.val,by have h := v.isLt; omega⟩

def primarySelected (v : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter (fun s => colored (chosen 23) s.val v.val=true)
def secondarySelected (v : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter (fun s => s≠v ∧ colored (chosen 22) s.val v.val=false)

def primaryLoad (v : Fin 6) : ℕ := 1+(primarySelected v).card
def secondaryLoad (v : Fin 6) : ℕ := 16+(secondarySelected v).card
def groupLoad (v : Fin 6) : ℕ := primaryLoad v+secondaryLoad v

/-- First batch lane 12: 40 small secondary core labels; second batch
lane 13: remaining 8 and the 9 non-group primary satellites. -/
def batch12 (i : Fin 40) : Fin 60 := Fin.castLE (by decide) i
def batch13Secondary (i : Fin 8) : Fin 60 := ⟨40+i.val,by have h := i.isLt; omega⟩
def batch13Primary (i : Fin 9) : Fin 60 :=
  ⟨if i.val=0 then 45 else 51+i.val,by have h := i.isLt; split_ifs <;> omega⟩

abbrev FreeOwner := {g : Owners // g≠0 ∧ g≠22 ∧ g≠23 ∧ g≠24}
abbrev FreeTag := Σ g : FreeOwner, Fin (M g.val)

theorem masks : chosen 23=11 ∧ chosen 22=8 := by decide
theorem owner_dimensions : M 0=60 ∧ M 22=60 ∧ M 23=60 ∧ M 24=61 ∧
    d 22=20 ∧ d 23=21 ∧ q 22=10 ∧ q 23=14 ∧
    p 22=48 ∧ p 23=44 ∧ parity 22=1 ∧ parity 23=1 := by decide

theorem group_load_eq : ∀ v : Fin 6,
    groupLoad v=satelliteLoad 0 (groupLane v).val := by decide
theorem group_load_bound : ∀ v : Fin 6, groupLoad v≤K 0 := by decide
theorem group_load_total : (∑ v : Fin 6, groupLoad v)=150 := by decide
theorem group_load_table : (List.ofFn groupLoad)=[27,27,24,24,24,24] := by decide

def primaryList (v : Fin 6) : List (Fin 6) :=
  (List.finRange 6).filter (fun s => colored (chosen 23) s.val v.val)
def secondaryList (v : Fin 6) : List (Fin 6) :=
  (List.finRange 6).filter (fun s => s != v && !(colored (chosen 22) s.val v.val))

theorem primary_list_exact (s v : Fin 6) : s∈primaryList v ↔ s∈primarySelected v := by
  simp [primaryList,primarySelected]
theorem secondary_list_exact (s v : Fin 6) : s∈secondaryList v ↔ s∈secondarySelected v := by
  simp [secondaryList,secondarySelected]

theorem primary_groups_exact : (List.ofFn primaryList) =
    [[1,2,3,4,5],[0,2,3,4,5],[0,1],[0,1,4,5],[0,1,3],[0,1,3]] := by decide
theorem secondary_groups_exact : (List.ofFn secondaryList) =
    [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2],[0,1,2,5],[0,1,2,4]] := by decide

theorem all_receiver_budget : K 0=40 ∧ ell 0=64 ∧ occupiedLoad 0=1303 ∧
    foreignLabels 0=1261 ∧ K 0*ell 0-occupiedLoad 0=1257 ∧
    batchSize 0=57 ∧ coreStart 0=14 ∧ corner 0=50 := by decide

theorem foreign_card : Fintype.card FreeTag=1261 := by
  simp only [Fintype.card_sigma,Fintype.card_fin]
  decide

theorem final_ordinary_budget :
    44*22+105+23=1096 ∧ 1096+150+57=1303 ∧
    40*64=2560 ∧ 1303+1257=2560 ∧ 1257+4=1261 := by decide

#print axioms group_load_total
#print axioms primary_groups_exact
#print axioms secondary_groups_exact
#print axioms foreign_card
#print axioms all_receiver_budget
end BraidRepRemainderSpec

open Matrix RectangularH3.Packet BraidCoordinateQuotientAudit
namespace BraidRepRemainderSpec
noncomputable section

def freeIso : Fin 1261 ≃ FreeTag :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,foreign_card])

def freeTagEmbed : FreeTag ↪ Fin R := ⟨fun t => roster ⟨t.1.val,t.2⟩,by
  rintro ⟨⟨g,hg⟩,u⟩ ⟨⟨h,hh⟩,v⟩ he
  have hs := roster.injective he
  have hgh : g=h := congrArg Sigma.fst hs
  subst h
  have huv : u=v := Fin.ext (congrArg (fun x : Σ g : Owners, Fin (M g) => x.2.val) hs)
  subst v
  rfl⟩

def freeLabel : Fin 1261 ↪ Fin R := freeIso.toEmbedding.trans freeTagEmbed

def foregroundLabel (l : Fin R) : Prop :=
  let g := (roster.symm l).1
  g=0 ∨ g=22 ∨ g=23 ∨ g=24

theorem free_not_foreground (i : Fin 1261) : ¬foregroundLabel (freeLabel i) := by
  let t := freeIso i
  have h (l : Σ g : Owners, Fin (M g)) : foregroundLabel (roster l) ↔
      l.1=0 ∨ l.1=22 ∨ l.1=23 ∨ l.1=24 := by
    unfold foregroundLabel
    rw [roster.symm_apply_apply]
  change ¬foregroundLabel (roster ⟨t.1.val,t.2⟩)
  rw [h]
  rintro (h | h | h | h)
  · exact t.1.property.1 h
  · exact t.1.property.2.1 h
  · exact t.1.property.2.2.1 h
  · exact t.1.property.2.2.2 h

/-- Every projected factor can be prescribed at a genuinely free raw
label, keeping all four foreground owner blocks, hence all receiver
head and active donor inputs, pointwise fixed. -/
theorem realize_free_marks (y₀ : ListOf R 100) (z₀ : ListOf R 185)
    (middle : Fin 1261 → Coords 40) (third : Fin 1261 → Coords 64) :
    ∃ (y : ListOf R 100) (z : ListOf R 185),
      (∀ l, foregroundLabel l → y l=y₀ l ∧ z l=z₀ l) ∧
      (∀ i, vecMul (y (freeLabel i)) (coordProj 60 40)=middle i ∧
        vecMul (z (freeLabel i)) (coordProj 121 64)=third i) := by
  classical
  let ya := fun i => vecMul (middle i) (takeBy (tailIdx 60 40))
  let za := fun i => vecMul (third i) (takeBy (tailIdx 121 64))
  let y := Function.extend freeLabel ya y₀
  let z := Function.extend freeLabel za z₀
  refine ⟨y,z,?_,?_⟩
  · intro l hl
    have h : ¬∃ i, freeLabel i=l := by
      rintro ⟨i,rfl⟩
      exact free_not_foreground i hl
    exact ⟨Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h⟩
  · intro i
    have hy : y (freeLabel i)=ya i := freeLabel.injective.extend_apply _ _ _
    have hz : z (freeLabel i)=za i := freeLabel.injective.extend_apply _ _ _
    constructor
    · rw [hy,show ya i=vecMul (middle i) (takeBy (tailIdx 60 40)) from rfl,
        vecMul_vecMul,coordProj_lift,vecMul_one]
    · rw [hz,show za i=vecMul (third i) (takeBy (tailIdx 121 64)) from rfl,
        vecMul_vecMul,coordProj_lift,vecMul_one]

#print axioms realize_free_marks
end
end BraidRepRemainderSpec
