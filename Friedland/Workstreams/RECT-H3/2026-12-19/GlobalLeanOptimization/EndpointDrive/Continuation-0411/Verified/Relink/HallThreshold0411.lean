import HallBool0411

namespace RectangularH3.Backwards107
open scoped BigOperators Nat

/-- The sum-13 width ledger gives a cheap exact owner formula. -/
def cheapOwner0411 (d : Fin 7→ℕ) (i : Fin 7) : ℕ :=
  34-(d (i+1)+d (i+3)+d (i+5))

def cheapDemand0411 (d : Fin 7→ℕ) (g : Fin 7) : ℕ :=
  let e := d ((finRotate 7).symm g)
  (55-cheapOwner0411 d g)*(9-e)-(144-e)

def cheapWeight0411 (d : Fin 7→ℕ) (i : Fin 7) : ℕ :=
  d i*cheapOwner0411 d i

/-- Adjacent-owner equality and the fast formula are exact for every
width vector in the original sum and bound, not just the certificate list. -/
theorem cheap_owner_exact0411 {d : Fin 7→ℕ} (hD : ∀ i,d i≤4) (hs : (∑ i,d i)=13) :
    (∀ i,widthOwner0411 d i=cheapOwner0411 d i) ∧
    (∀ g,cheapOwner0411 d g+cheapOwner0411 d ((finRotate 7).symm g)=55+d ((finRotate 7).symm g)) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at hs
  change d 0+(d 1+(d 2+(d 3+(d 4+(d 5+d 6)))))=13 at hs
  have hd0:=hD 0
  have hd1:=hD 1
  have hd2:=hD 2
  have hd3:=hD 3
  have hd4:=hD 4
  have hd5:=hD 5
  have hd6:=hD 6
  have he0 : widthOwner0411 d 0=cheapOwner0411 d 0 := by
    change (55+d 0+d 2+d 4+d 6-(d 1+d 3+d 5))/2=34-(d 1+d 3+d 5)
    omega
  have he1 : widthOwner0411 d 1=cheapOwner0411 d 1 := by
    change (55+d 1+d 3+d 5+d 0-(d 2+d 4+d 6))/2=34-(d 2+d 4+d 6)
    omega
  have he2 : widthOwner0411 d 2=cheapOwner0411 d 2 := by
    change (55+d 2+d 4+d 6+d 1-(d 3+d 5+d 0))/2=34-(d 3+d 5+d 0)
    omega
  have he3 : widthOwner0411 d 3=cheapOwner0411 d 3 := by
    change (55+d 3+d 5+d 0+d 2-(d 4+d 6+d 1))/2=34-(d 4+d 6+d 1)
    omega
  have he4 : widthOwner0411 d 4=cheapOwner0411 d 4 := by
    change (55+d 4+d 6+d 1+d 3-(d 5+d 0+d 2))/2=34-(d 5+d 0+d 2)
    omega
  have he5 : widthOwner0411 d 5=cheapOwner0411 d 5 := by
    change (55+d 5+d 0+d 2+d 4-(d 6+d 1+d 3))/2=34-(d 6+d 1+d 3)
    omega
  have he6 : widthOwner0411 d 6=cheapOwner0411 d 6 := by
    change (55+d 6+d 1+d 3+d 5-(d 0+d 2+d 4))/2=34-(d 0+d 2+d 4)
    omega
  have hp0 : cheapOwner0411 d 0+cheapOwner0411 d ((finRotate 7).symm 0)=55+d ((finRotate 7).symm 0) := by
    change 34-(d 1+d 3+d 5)+(34-(d 0+d 2+d 4))=55+d 6
    omega
  have hp1 : cheapOwner0411 d 1+cheapOwner0411 d ((finRotate 7).symm 1)=55+d ((finRotate 7).symm 1) := by
    change 34-(d 2+d 4+d 6)+(34-(d 1+d 3+d 5))=55+d 0
    omega
  have hp2 : cheapOwner0411 d 2+cheapOwner0411 d ((finRotate 7).symm 2)=55+d ((finRotate 7).symm 2) := by
    change 34-(d 3+d 5+d 0)+(34-(d 2+d 4+d 6))=55+d 1
    omega
  have hp3 : cheapOwner0411 d 3+cheapOwner0411 d ((finRotate 7).symm 3)=55+d ((finRotate 7).symm 3) := by
    change 34-(d 4+d 6+d 1)+(34-(d 3+d 5+d 0))=55+d 2
    omega
  have hp4 : cheapOwner0411 d 4+cheapOwner0411 d ((finRotate 7).symm 4)=55+d ((finRotate 7).symm 4) := by
    change 34-(d 5+d 0+d 2)+(34-(d 4+d 6+d 1))=55+d 3
    omega
  have hp5 : cheapOwner0411 d 5+cheapOwner0411 d ((finRotate 7).symm 5)=55+d ((finRotate 7).symm 5) := by
    change 34-(d 6+d 1+d 3)+(34-(d 5+d 0+d 2))=55+d 4
    omega
  have hp6 : cheapOwner0411 d 6+cheapOwner0411 d ((finRotate 7).symm 6)=55+d ((finRotate 7).symm 6) := by
    change 34-(d 0+d 2+d 4)+(34-(d 6+d 1+d 3))=55+d 5
    omega
  constructor <;> intro i <;> fin_cases i <;> assumption

theorem cheap_edge_need0411 {d : Fin 7→ℕ} (hD : ∀ i,d i≤4) (hs : (∑ i,d i)=13)
    {i g : Fin 7} (he : widthEdge0411 d i g=true) :
    cheapDemand0411 d g≤cheapWeight0411 d i := by
  obtain ⟨hm,hp⟩ := cheap_owner_exact0411 hD hs
  unfold widthEdge0411 at he
  have hd := (of_decide_eq_true he).2.2.2
  simp only [hm,hp] at hd
  have hb : 64-(55+d ((finRotate 7).symm g))=9-d ((finRotate 7).symm g) := by omega
  have hr : 199-cheapOwner0411 d g-cheapOwner0411 d ((finRotate 7).symm g)=
      144-d ((finRotate 7).symm g) := by have:=hp g;omega
  rw [hb,hr] at hd
  change (55-cheapOwner0411 d g)*(9-d ((finRotate 7).symm g))-(144-d ((finRotate 7).symm g))≤d i*cheapOwner0411 d i
  omega

def thresholdDemandSet0411 (d : Fin 7→ℕ) (t : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter (fun g => t≤cheapDemand0411 d g)
def thresholdWeightSet0411 (d : Fin 7→ℕ) (t : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter (fun i => t≤cheapWeight0411 d i)

def thresholdCount70411 (f : Fin 7→ℕ) (t : ℕ) : ℕ :=
  (if t≤f 0 then 1 else 0)+(if t≤f 1 then 1 else 0)+
  (if t≤f 2 then 1 else 0)+(if t≤f 3 then 1 else 0)+
  (if t≤f 4 then 1 else 0)+(if t≤f 5 then 1 else 0)+(if t≤f 6 then 1 else 0)

theorem threshold_count_exact0411 (f : Fin 7→ℕ) (t : ℕ) :
    (Finset.univ.filter (fun i => t≤f i)).card=thresholdCount70411 f t := by
  rw [Finset.card_filter,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  simp only [thresholdCount70411,
    add_assoc,
    show (0:Fin 6).succ=(1:Fin 7) by decide,
    show (0:Fin 5).succ.succ=(2:Fin 7) by decide,
    show (0:Fin 4).succ.succ.succ=(3:Fin 7) by decide,
    show (0:Fin 3).succ.succ.succ.succ=(4:Fin 7) by decide,
    show (0:Fin 2).succ.succ.succ.succ.succ=(5:Fin 7) by decide,
    show (0:Fin 1).succ.succ.succ.succ.succ.succ=(6:Fin 7) by decide]

def thresholdCheck0411 (d : Fin 7→ℕ) (t : ℕ) : Bool :=
  decide (thresholdCount70411 (cheapWeight0411 d) t<thresholdCount70411 (cheapDemand0411 d) t)

theorem threshold_no_match0411 {d : Fin 7→ℕ} (hD : ∀ i,d i≤4) (hs : (∑ i,d i)=13)
    {t : ℕ} (hc : thresholdCheck0411 d t=true)
    (ρ : Fin 7≃Fin 7) (hρ : ∀ g,widthEdge0411 d (ρ.symm g) g=true) : False := by
  classical
  have hsub : (thresholdDemandSet0411 d t).image ρ.symm⊆thresholdWeightSet0411 d t := by
    intro i hi
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hi
    have ht : t≤cheapDemand0411 d g := (Finset.mem_filter.mp hg).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.trans (cheap_edge_need0411 hD hs (hρ g))⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ ρ.symm.injective] at hle
  have hlt : (thresholdWeightSet0411 d t).card<(thresholdDemandSet0411 d t).card := by
    unfold thresholdWeightSet0411 thresholdDemandSet0411
    rw [threshold_count_exact0411,threshold_count_exact0411]
    exact of_decide_eq_true hc
  exact (not_lt_of_ge hle) hlt

-- Scores ≤255 encode a threshold. Larger scores encode a full Hall
-- certificate for the few exceptional shape vectors.
def combinedCheck0411 (d : Fin 7→ℕ) (code : ℕ) : Bool :=
  if code<256 then thresholdCheck0411 d code else hallCheck0411 d (code-256)

theorem combined_no_match0411 {d : Fin 7→ℕ} (hD : ∀ i,d i≤4) (hs : (∑ i,d i)=13)
    {code : ℕ} (hc : combinedCheck0411 d code=true)
    (ρ : Fin 7≃Fin 7) (hρ : ∀ g,widthEdge0411 d (ρ.symm g) g=true) : False := by
  by_cases hn : code<256
  · exact threshold_no_match0411 hD hs (by simpa only [combinedCheck0411,if_pos hn] using hc) ρ hρ
  · exact hall_certificate_no_match0411
      (hall_check_sound0411 (by simpa only [combinedCheck0411,if_neg hn] using hc)) ρ hρ

def combinedPrefixCheck0411 (d0 d1 d2 d3 d4 d5 : Fin 5) (code : ℕ) : Bool :=
  if 9≤widthPrefixSum0411 d0 d1 d2 d3 d4 d5 ∧
      widthPrefixSum0411 d0 d1 d2 d3 d4 d5≤13
  then combinedCheck0411 (widthVector0411 d0 d1 d2 d3 d4 d5) code
  else true

theorem combined_prefix_check_sound0411 {d0 d1 d2 d3 d4 d5 : Fin 5} {code : ℕ}
    (h : combinedPrefixCheck0411 d0 d1 d2 d3 d4 d5 code=true)
    (hl : 9≤widthPrefixSum0411 d0 d1 d2 d3 d4 d5)
    (hu : widthPrefixSum0411 d0 d1 d2 d3 d4 d5≤13) :
    combinedCheck0411 (widthVector0411 d0 d1 d2 d3 d4 d5) code=true := by
  simpa only [combinedPrefixCheck0411,if_pos (And.intro hl hu)] using h

#print axioms combined_no_match0411
#print axioms combined_prefix_check_sound0411
end RectangularH3.Backwards107
