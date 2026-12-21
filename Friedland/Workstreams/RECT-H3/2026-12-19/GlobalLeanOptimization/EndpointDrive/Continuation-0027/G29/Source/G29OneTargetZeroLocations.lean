import G29OneTargetLiteralFill0
import G29OneTargetNativeLabels
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort

namespace RectangularH3.G29OneTarget

def zeroNativeLocations2342 : List (Nat × Nat) :=
  (reserved 0).map (fun z => (offset z.donor+z.localLabel,z.coordinate)) ++
  fillerLiteral0.map (fun (v,i,j) => (offset i+j,v))

private theorem literal_fill_code_disjoint (g : Nat) (f : List (Nat × Nat × Nat))
    (h : literalFillOK g f = true) :
    List.Disjoint (nativeCodes (excluded g)) (nativeCodes (f.map Prod.snd)) := by
  have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  intro p hpR hpL
  unfold nativeCodes at hpL
  obtain ⟨⟨i,j⟩,hp,hp'⟩ := List.mem_map.mp hpL
  obtain ⟨⟨v,k,l⟩,hv,hh'⟩ := List.mem_map.mp hp
  cases hh'
  have hz := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh _ hv)).2
  have hm : offset i+j ∉ nativeCodes (excluded g) := by simpa using hz
  change offset i+j = p at hp'
  exact hm (hp'.symm ▸ hpR)

theorem zeroNativeLocations_nodup2342 : (zeroNativeLocations2342.map Prod.fst).Nodup := by
  let R := nativeCodes (excluded 0)
  let L := nativeCodes (fillerLiteral0.map Prod.snd)
  have hR : R.Nodup := by
    have h : increasing (nativeCodes (excluded 0)) = true := by decide +kernel
    exact (increasing_pairwise _ h).imp Nat.ne_of_lt
  have hL : L.Nodup := (literal_fill_checked 0 fillerLiteral0 filler_literal_ok_0).2.1
  have hD := literal_fill_code_disjoint 0 fillerLiteral0 filler_literal_ok_0
  have he : zeroNativeLocations2342.map Prod.fst = R ++ L := by
    simp only [zeroNativeLocations2342,R,L,nativeCodes,excluded,List.map_append,List.map_map]
    rfl
  rw [he,List.nodup_append]
  exact ⟨hR,hL,fun a ha b hb e => hD ha (e.symm ▸ hb)⟩

noncomputable def zeroNativeLocation2342 (p : Fin 608) : Option (Fin (ell 0)) := by
  classical
  exact if h : ∃ v : Fin (ell 0), (p.val,v.val) ∈ zeroNativeLocations2342 then some (Classical.choose h)
    else none

theorem zeroNativeLocation_read2342 (p : Fin 608) (v : Fin (ell 0))
    (hp : (p.val,v.val) ∈ zeroNativeLocations2342) :
    zeroNativeLocation2342 p = some v := by
  classical
  have h : ∃ w : Fin (ell 0), (p.val,w.val) ∈ zeroNativeLocations2342 := ⟨v,hp⟩
  have hu := List.inj_on_of_nodup_map zeroNativeLocations_nodup2342
     (Classical.choose_spec h) hp rfl
  have hh : Classical.choose h = v := Fin.ext (congrArg Prod.snd hu)
  simp [zeroNativeLocation2342,h,hh]

theorem zeroReserveLocation_read2342 (a : Reserved) (ha : a ∈ reserved 0)
    (i : Fin 25) (hi : i.val=a.donor)
    (j : Fin (M i.val)) (hj : j.val=a.localLabel)
    (v : Fin (ell 0)) (hv : v.val=a.coordinate) :
    zeroNativeLocation2342 (nativeLabel i j) = some v := by
  apply zeroNativeLocation_read2342
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨a,ha,by simp [nativeLabel,hi,hj,hv]⟩

theorem zeroFillerLocation_read2342 (i : Fin 25) (j : Fin (M i.val))
    (v : Fin (ell 0)) (hv : (v.val,i.val,j.val) ∈ fillerLiteral0) :
    zeroNativeLocation2342 (nativeLabel i j) = some v := by
  apply zeroNativeLocation_read2342
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(v.val,i.val,j.val),hv,rfl⟩

#print axioms zeroNativeLocation_read2342
#print axioms zeroReserveLocation_read2342
#print axioms zeroFillerLocation_read2342
end RectangularH3.G29OneTarget
