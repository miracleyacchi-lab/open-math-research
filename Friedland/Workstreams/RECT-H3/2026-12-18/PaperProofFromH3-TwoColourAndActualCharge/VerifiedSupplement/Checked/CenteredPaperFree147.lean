import CenteredOddWeights147
import CenteredPaperChoice
import CenteredMaskSelector

namespace RectangularH3.Centered.MaskChoice

theorem weightLists147 (m d q : ℕ) :
    (paperTokens m d q).map Prod.fst =
      desc147 (m-q+d-1) d ++ desc147 (d+q-1) q := by
  simp [paperTokens,List.map_map,desc147,Function.comp_def]

theorem paperFree_perm147 (m d q ka kb : ℕ) (hg : d<ka ∧ d<kb) :
    ((paperFree m d q ka kb).map Prod.fst).Perm ((paperTokens m d q).map Prod.fst) := by
  unfold paperFree
  have he : ¬ min ka kb ≤ d := by omega
  simp only [if_neg he]
  exact ((List.reverse_perm _).trans (List.mergeSort_perm _ _)).map _

theorem paperFree_of_allTokens147 (m d ka kb y : ℕ) (hg : d<ka ∧ d<kb)
    (h : Has147 ((paperTokens m d (paperTail m d y)).map Prod.fst) y) :
    Has147 ((paperFree m d (paperTail m d y) ka kb).map Prod.fst)
      (y-paperDebit m d (paperTail m d y) ka kb) := by
  have hk : ¬ ka ≤ d := by omega
  simp only [paperDebit,if_neg hk,Nat.sub_zero]
  exact (has147_perm (paperFree_perm147 _ _ _ _ _ hg) y).mpr h

theorem paperTokens_dminusTwo147 (d : ℕ) (hd : 4≤d) :
    ((paperTokens (2*d) d (d-2)).map Prod.fst) = pairOdds147 d := by
  rw [weightLists147,pairOdds147]
  have h1 : 2*d-(d-2)+d-1=2*d+1 := by omega
  have h2 : d+(d-2)-1=2*d-3 := by omega
  rw [h1,h2]

theorem paperFree_oddBalance147 (d ka kb y : ℕ) (hd : 4≤d)
    (hg : d<ka ∧ d<kb) (hodd : y%2=1)
    (hy : y=3 ∨ y=2*d*d-3 ∨ (5≤y ∧ y≤2*d*d-5)) :
    Has147 ((paperFree (2*d) d (paperTail (2*d) d y) ka kb).map Prod.fst)
      (y-paperDebit (2*d) d (paperTail (2*d) d y) ka kb) := by
  apply paperFree_of_allTokens147 _ _ _ _ _ hg
  have hq : paperTail (2*d) d y=d-2 := by
    unfold paperTail
    have he : min d (2*d-d-1)=d-1 := by omega
    rw [he]
    simp [hodd,Nat.sub_sub]
  rw [hq,paperTokens_dminusTwo147 d hd]
  exact pairOdds147_cover d y hd (Or.inr (Or.inr hy))

theorem oneLineSum147 (len center : ℕ) (hc : len≤center+1) :
    (desc147 (center+len-1) len).sum = len*center := by
  induction len generalizing center with
  | zero => simp [desc147]
  | succ n ih =>
    cases n with
    | zero => simp [desc147]
    | succ n =>
      have hp : 0<center := by omega
      have htop : center+(n+1+1)-1 = ((center-1)+(n+1)-1)+2 := by omega
      rw [htop,desc147_step,List.sum_cons,ih (center-1) (by omega)]
      have hc' : center-1+1=center := by omega
      calc
        _ = ((n+1)+1)*(center-1+1) := by
          have hs : (center-1)+(n+1)-1+2=(center-1)+n+2 := by omega
          rw [hs]
          ring
        _ = _ := by rw [hc']

theorem paperTokens_fullTail147 (m d y : ℕ) (hm : 2*d+1≤m) (hd : 4≤d)
    (hmax : m-1≤d*d-5) (hl : 3≤y) (hu : y≤m*d-3) :
    Has147 ((paperTokens m d d).map Prod.fst) y := by
  rw [weightLists147,show m-d+d-1=m-1 by omega,
    show d+d-1=2*d-1 by omega,←show odds147 d = desc147 (2*d-1) d from rfl]
  apply has147_append_interval (l := 3) (u := d*d-3) (odds147_interval d hd)
  · intro x hx
    unfold desc147 at hx
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hx
    have hxle : x≤m-1 := he ▸ Nat.sub_le _ _
    omega
  · exact hl
  · have hsum := oneLineSum147 d (m-d) (by omega)
    rw [show m-d+d-1=m-1 by omega] at hsum
    rw [hsum]
    have he : d*d+d*(m-d)=m*d := by
      have h := Nat.sub_add_cancel (show d≤m by omega)
      calc
        _ = d*(m-d+d) := by ring
        _ = _ := by rw [h,Nat.mul_comm]
    omega

theorem paperFree_fullTail147 (m d ka kb y : ℕ) (hm : 2*d+1≤m) (hd : 4≤d)
    (hg : d<ka ∧ d<kb) (hmax : m-1≤d*d-5)
    (hl : 3≤y) (hu : y≤m*d-3) :
    Has147 ((paperFree m d (paperTail m d y) ka kb).map Prod.fst)
      (y-paperDebit m d (paperTail m d y) ka kb) := by
  apply paperFree_of_allTokens147 _ _ _ _ _ hg
  have hq : paperTail m d y=d := by
    unfold paperTail
    have hmin : min d (m-d-1)=d := by omega
    rw [hmin]
    have hne : d ≠ d-1 := by omega
    simp [hne]
  rw [hq]
  exact paperTokens_fullTail147 m d y hm hd hmax hl hu

#print axioms paperFree_oddBalance147
#print axioms paperTokens_fullTail147
end RectangularH3.Centered.MaskChoice
