import SquareNew
import BothReductions

section
namespace ResearchVerification.Friedland.SquareH2
namespace SourceAxes
open CompleteCoverage
def item (i : Fin 107) := literal[i.val]?.getD (0,0)
end SourceAxes

namespace Smaller
def pending : Array (Fin 107) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,51,52,53,57,60,61,62,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,85,86,87,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106]
open SourceAxes
def atPending (j : Fin 94) : ℕ × ℕ := item (pending[j.val]?.getD 0)
end Smaller

namespace Further
def idxs : Array (Fin 94) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93]
def shape (j : Fin 93) := Smaller.atPending (idxs[j.val]?.getD 0)
end Further

namespace Trim
def indices : Array (Fin 93) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,83,84,85,86,87,88,89,90,91,92]
def pair (j : Fin 90) := Further.shape (indices[j.val]?.getD 0)
end Trim

namespace Fixed89
def pick (j : Fin 89) : Fin 90 := ⟨if j.val<39 then j.val else j.val+1, by split <;> omega⟩
def pair (j : Fin 89) := Trim.pair (pick j)
end Fixed89

namespace Fixed88
def pick (j : Fin 88) : Fin 89 := ⟨if j.val<38 then j.val else j.val+1, by split <;> omega⟩
def pair (j : Fin 88) := Fixed89.pair (pick j)
end Fixed88

namespace Fixed87
def pick (j : Fin 87) : Fin 88 := ⟨if j.val<71 then j.val else j.val+1, by split <;> omega⟩
def pair (j : Fin 87) := Fixed88.pair (pick j)
end Fixed87

namespace Fixed74
def mapData : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,44,45,46,48,50,51,53,54,55,56,60,61,62,63,64,65,66,67,69,70,71,72,73,74,75,76,78,79,80,81,82,83,84,85,86]
def pick (j : Fin 74) : Fin 87 := ⟨(mapData[j.val]?.getD 0)%87,Nat.mod_lt _ (by decide)⟩
def pair (j : Fin 74) := Fixed87.pair (pick j)
end Fixed74

namespace Additional
open Fixed74
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def remaining : Array (Fin 74) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,21,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,40,41,42,43,44,45,46,47,48,50,51,52,53,54,55,56,57,58,60,61,62,63,64,66,67,68,69,70,71,72,73]
def refIndex (i : Fin 66) := remaining[i.val]?.getD 0
def nextPair (i : Fin 66) := Fixed74.pair (refIndex i)

theorem locate : ∀ i : Fin 74, i=18 ∨ i=20 ∨ i=22 ∨ i=23 ∨ i=38 ∨ i=49 ∨ i=59 ∨ i=65 ∨ ∃ j, refIndex j=i := by decide +kernel
theorem injective : ∀ i j, refIndex i=refIndex j → i=j := by decide +kernel
theorem eq5508 : Fixed74.pair 18=(17,18) := by decide +kernel
theorem eq4335 : Fixed74.pair 20=(15,17) := by decide +kernel
theorem eq4536 : Fixed74.pair 22=(14,18) := by decide +kernel
theorem eq5600 : Fixed74.pair 23=(14,20) := by decide +kernel
theorem eq5290 : Fixed74.pair 38=(10,23) := by decide +kernel
theorem eq5200 : Fixed74.pair 49=(13,20) := by decide +kernel
theorem eq4400 : Fixed74.pair 59=(11,20) := by decide +kernel
theorem eq4693 : Fixed74.pair 65=(13,19) := by decide +kernel
theorem drop (P : ℕ → ℕ → Prop)
    (h5508 : P 17 18)
    (h4335 : P 15 17)
    (h4536 : P 14 18)
    (h5600 : P 14 20)
    (h5290 : P 10 23)
    (h5200 : P 13 20)
    (h4400 : P 11 20)
    (h4693 : P 13 19)
    : (∀ i, P (Fixed74.pair i).1 (Fixed74.pair i).2) ↔
      ∀ j, P (nextPair j).1 (nextPair j).2 := by
  refine ⟨fun h j => h (refIndex j),?_⟩
  intro h i
  rcases locate i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨j,rfl⟩
  · rw [eq5508];exact h5508
  · rw [eq4335];exact h4335
  · rw [eq4536];exact h4536
  · rw [eq5600];exact h5600
  · rw [eq5290];exact h5290
  · rw [eq5200];exact h5200
  · rw [eq4400];exact h4400
  · rw [eq4693];exact h4693
  · exact h j
#print axioms drop
end Additional
end ResearchVerification.Friedland.SquareH2

end

section
namespace ResearchVerification.Friedland.SquareH2.Additional

def startWidth : ℕ → ℕ
  | 8 => 33
  | 9 => 28
  | 10 => 24
  | 11 => 23
  | 12 => 25
  | 13 => 23
  | 14 => 21
  | 15 => 26
  | 16 => 20
  | 17 => 35
  | 18 => 21
  | 19 => 23
  | 20 => 20
  | 21 => 23
  | 22 => 25
  | 23 => 23
  | a => a

theorem bounds : ∀ j, startWidth (nextPair j).1 ≤ (nextPair j).2 := by decide +kernel

theorem least_dimension : ∀ j, 5760 ≤ (nextPair j).1*((nextPair j).2*(nextPair j).2) := by
  decide +kernel

theorem initial_of_width (P : ℕ → ℕ → Prop)
    (width : ∀ a m, 8 ≤ a → a ≤ m →
      (∀ i, (Fixed74.pair i).1 = a → (Fixed74.pair i).2 ≤ m → P a (Fixed74.pair i).2) → P a m)
    (h5508 : P 17 18) (h4335 : P 15 17) (h4536 : P 14 18) (h5600 : P 14 20)
    (h5290 : P 10 23) (h5200 : P 13 20) (h4400 : P 11 20) (h4693 : P 13 19)
    (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m) (hs : m < startWidth a) : P a m := by
  apply width a m ha hm
  let R := fun b n => b=a → n≤ m → P a n
  have hR (b n) (h : P b n) : R b n := fun he _ => he ▸ h
  apply (drop R (hR _ _ h5508) (hR _ _ h4335) (hR _ _ h4536) (hR _ _ h5600)
    (hR _ _ h5290) (hR _ _ h5200) (hR _ _ h4400) (hR _ _ h4693)).mpr
  intro j he hl
  have hb := bounds j
  rw [he] at hb
  omega
#print axioms initial_of_width
end ResearchVerification.Friedland.SquareH2.Additional

end

section

section
namespace ResearchVerification.Friedland.SquareH2.Additional
open scoped Nat

def critical (a s : ℕ) := a*s*s ⌈/⌉ (a+s+s-2)
def slope (a s : ℕ) := 4*(critical a s-1)+a*(a-2)-2*a*s
def room (a s : ℕ) := a*s*s-(a+s+s-2)*(critical a s-1)

theorem along (a s t : ℕ) (ha : 2≤ a) (hs : 1≤ s) :
    critical a (s+2*t)=critical a s+a*t ↔ slope a s*t < room a s := by
  let d := a+s+s-2
  let r := critical a s
  have hd : 0< d := by omega
  have hr : a*s*s≤ d*r := (ceilDiv_le_iff_le_mul hd).mp (le_refl r)
  have hpos : 1≤ r := by
    by_contra! h
    have : r=0 := by omega
    rw [this,mul_zero] at hr
    have : 0< a*s*s := Nat.mul_pos (Nat.mul_pos (by omega) hs) hs
    omega
  have hl : d*(r-1)< a*s*s := by
    by_contra! H
    have : r≤ r-1 := (ceilDiv_le_iff_le_mul hd).mpr H
    omega
  have he : a+(s+2*t)+(s+2*t)-2=d+4*t := by omega
  have hd' : d=a-2+2*s := by omega
  have hbound : 2*a*s≤4*r+a*(a-2) := by
    by_contra! H
    have h1 := Nat.mul_le_mul_right 4 hr
    rw [hd'] at h1
    have h2 := Nat.mul_lt_mul_of_pos_right H (by omega : 0< a-2+2*s)
    nlinarith only [h1,h2, Nat.zero_le (a*((a-2)*(a-2)))]
  have ht : critical a (s+2*t) ≤ r+a*t := by
    unfold critical
    rw [he,ceilDiv_le_iff_le_mul (by omega : 0< d+4*t)]
    rw [hd'] at hr ⊢
    nlinarith only [hr,Nat.mul_le_mul_right t hbound]
  have heq : critical a (s+2*t)=r+a*t ↔ ¬ critical a (s+2*t)≤ r-1+a*t := by omega
  change critical a (s+2*t)=r+a*t ↔ _
  rw [heq]
  unfold critical slope room
  rw [he,ceilDiv_le_iff_le_mul (by omega : 0< d+4*t),not_le]
  change _ ↔ (4*(r-1)+a*(a-2)-2*a*s)*t< a*s*s-d*(r-1)
  rw [Nat.sub_mul]
  have hx : (d+4*t)*(r-1+a*t) + 2*a*s*t =
      d*(r-1)+(4*(r-1)+a*(a-2))*t+4*a*s*t+4*a*t*t := by rw [hd'];ring
  have hy : a*(s+2*t)*(s+2*t)=a*s*s+4*a*s*t+4*a*t*t := by ring
  omega
#print axioms along
end ResearchVerification.Friedland.SquareH2.Additional
end

section
namespace ResearchVerification.Friedland.SquareH2.Additional
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def needs (a m : ℕ) (i : Fin 66) : Prop :=
  let s := (nextPair i).2
  (nextPair i).1=a ∧ s≤ m ∧ s%2=m%2 ∧ critical a m=critical a s+a*((m-s)/2)

def window (a m : ℕ) (i : Fin 66) : Prop :=
  let s := (nextPair i).2
  (nextPair i).1=a ∧ s≤ m ∧ s%2=m%2 ∧ slope a s*((m-s)/2)< room a s

theorem valid_axes : ∀ i : Fin 66, 8≤(nextPair i).1 ∧ (nextPair i).1≤(nextPair i).2 :=
  by decide +kernel

theorem window_iff (a m : ℕ) (i : Fin 66) : needs a m i ↔ window a m i := by
  unfold needs window
  dsimp only
  refine and_congr_right fun he => and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
  obtain ⟨ha,hs⟩ := valid_axes i
  rw [← along a _ _ (by omega) (by omega),show (nextPair i).2+2*((m-(nextPair i).2)/2)=m by omega]

theorem disjoint_test : ∀ i j : Fin 66, (nextPair i).1=(nextPair j).1 →
    (nextPair i).2%2=(nextPair j).2%2 → (nextPair i).2≤(nextPair j).2 →
    i=j ∨ room (nextPair i).1 (nextPair i).2 ≤
      slope (nextPair i).1 (nextPair i).2 * (((nextPair j).2-(nextPair i).2)/2) := by
  decide +kernel

theorem first_overlap (a m : ℕ) (i j : Fin 66) (hi : window a m i) (hj : window a m j)
    (hle : (nextPair i).2≤(nextPair j).2) : i=j := by
  obtain ⟨hai,_,hpi,hi'⟩ := hi
  obtain ⟨haj,hm,hpj,_⟩ := hj
  rcases disjoint_test i j (hai.trans haj.symm) (hpi.trans hpj.symm) hle with h|h
  · exact h
  rw [hai] at h
  exact False.elim (not_le_of_gt hi' (h.trans (Nat.mul_le_mul_left _ (by omega))))

theorem at_most_one (a m : ℕ) (i j : Fin 66) (hi : needs a m i) (hj : needs a m j) : i=j := by
  rw [window_iff] at hi hj
  rcases le_total (nextPair i).2 (nextPair j).2 with h|h
  · exact first_overlap a m i j hi hj h
  exact (first_overlap a m j i hj hi h).symm

#print axioms window_iff
#print axioms at_most_one
end ResearchVerification.Friedland.SquareH2.Additional
end

section
namespace ResearchVerification.Friedland.SquareH2.Additional
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
def table : Array (ℕ × ℕ × Fin 66) := #[(14,21,20),(14,22,16),(14,23,21),(14,24,16),(14,25,21),(14,26,23),(14,28,23),(15,26,7),(15,28,7),(16,20,28),(17,35,11),(17,37,11),(17,39,11),(18,21,9),(18,26,5),(18,28,10),(18,30,10),(19,23,12),(20,20,14),(20,21,8),(20,34,15),(21,23,1),(21,26,3),(22,25,4),(22,26,13),(23,23,6),(23,24,2),(23,26,0)]
def entry (q : Fin 28) := table[q.val]?.getD (0,0,0)
def large (q : Fin 28) := ((entry q).1,(entry q).2.1)
instance (a m : ℕ) (i : Fin 66) : Decidable (window a m i) := by
  unfold window
  dsimp only
  infer_instance

theorem short_life : ∀ i : Fin 66, 14≤(nextPair i).1 →
    room (nextPair i).1 (nextPair i).2≤ slope (nextPair i).1 (nextPair i).2*3 := by
  decide +kernel
theorem small_list : ∀ i : Fin 66, ∀ t : Fin 3, 14≤(nextPair i).1 →
    slope (nextPair i).1 (nextPair i).2*t.val < room (nextPair i).1 (nextPair i).2 →
    ∃ q, large q=((nextPair i).1,(nextPair i).2+2*t.val) := by decide +kernel
theorem table_hit : ∀ q, window (large q).1 (large q).2 (entry q).2.2 := by decide +kernel
theorem unique_entries : ∀ i j,large i=large j → i=j := by decide +kernel

/-- Exact list of the widths left by the v4 width rule with the eight
extra rank checks. No assumption about how any remaining seed is proved. -/
theorem large_iff (a m : ℕ) (ha : 14≤ a) :
    (∃ i, needs a m i) ↔ ∃ q, large q=(a,m) := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨he,hl,hp,hr⟩ := (window_iff _ _ _).mp hi
    subst a
    have ht : (m-(nextPair i).2)/2<3 := by
      by_contra! h
      exact (not_le_of_gt hr) ((short_life i ha).trans (Nat.mul_le_mul_left _ h))
    obtain ⟨q,hq⟩ := small_list i ⟨_,ht⟩ ha hr
    exact ⟨q,hq.trans (by simp only [Prod.mk.injEq,true_and]; omega)⟩
  · rintro ⟨q,hq⟩
    refine ⟨(entry q).2.2,(window_iff _ _ _).mpr ?_⟩
    have hh := table_hit q
    rw [hq] at hh
    exact hh

theorem max_width : ∀ q, (large q).1≤23 ∧ (large q).2≤39 := by decide +kernel
theorem no_seed (a m : ℕ) (ha : 14≤ a) (h : 24≤ a ∨ 40≤ m) :
    ¬∃ i,needs a m i := by
  rw [large_iff a m ha]
  rintro ⟨q,hq⟩
  have ht := max_width q
  rw [hq] at ht
  simp only at ht
  omega

#print axioms large_iff
#print axioms unique_entries
#print axioms no_seed
end ResearchVerification.Friedland.SquareH2.Additional
end

section
namespace ResearchVerification.Friedland.SquareH2.Additional
set_option maxHeartbeats 3000000

def ends : Array (Fin 66) := #[36,37,52,39,25,30,43,57,32,35,65,50]
def finalIndex (j : Fin 12) := ends[j.val]?.getD 0

theorem final_unique : ∀ i j,finalIndex i=finalIndex j → i=j := by decide +kernel

theorem zero_iff : ∀ i, slope (nextPair i).1 (nextPair i).2 = 0 ↔
    ∃ j, finalIndex j=i := by decide +kernel

theorem positive_room : ∀ i, 0 < room (nextPair i).1 (nextPair i).2 := by decide +kernel

/-- Exactly twelve seed bands are unbounded. The others terminate
after at most room many increments of two. -/
theorem unbounded_iff (i : Fin 66) :
    (∀ t, needs (nextPair i).1 ((nextPair i).2+2*t) i) ↔ ∃ j,finalIndex j=i := by
  rw [← zero_iff]
  let a := (nextPair i).1
  let s := (nextPair i).2
  constructor
  · intro h
    have hr := ((window_iff _ _ _).mp (h (room a s))).2.2.2
    change slope a s*((s+2*room a s-s)/2) < room a s at hr
    rw [show (s+2*room a s-s)/2 = room a s by omega] at hr
    by_contra hn
    exact not_le_of_gt hr (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn))
  · intro h t
    apply (window_iff _ _ _).mpr
    refine ⟨rfl,by omega,by omega,?_⟩
    rw [h,zero_mul]
    exact positive_room i

#print axioms final_unique
#print axioms unbounded_iff
end ResearchVerification.Friedland.SquareH2.Additional
end


end
