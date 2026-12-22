import OddShortTailData2159
namespace RectangularH3.EarlyTransport46.OddShortTail2159
open scoped BigOperators

def main {h e : ℕ} (m : ℕ) (i : Ix h e) : ℕ := if Active h i.val then m+1-h else M m i
def spill {h e : ℕ} (i : Ix h e) : ℕ := if Active h i.val then h else 0
def alloc {h e : ℕ} (hh : 2≤h) (he : 1≤e) (m : ℕ) (i g : Ix h e) : ℕ :=
  (if g=primary h e hh he i then main m i else 0)+(if g=secondary h e i then spill i else 0)
def quota {h e : ℕ} (hh : 2≤h) (he : 1≤e) (m : ℕ) (j : Fin 2) (g : Ix h e) : ℕ :=
  (if D ((primary h e hh he).symm g)=j then main m ((primary h e hh he).symm g) else 0)+
  (if D ((secondary h e).symm g)=j then spill ((secondary h e).symm g) else 0)

private theorem perm_column {h e : ℕ} (p : Ix h e ≃ Ix h e) (f : Ix h e→ℕ) (j : Fin 2) (g : Ix h e) :
    (∑ i : {i : Ix h e // D i=j}, if g=p i.val then f i.val else 0)=
      if D (p.symm g)=j then f (p.symm g) else 0 := by
  classical
  let T := {i : Ix h e // D i=j}
  let u := p.symm g
  have hp (i : T) (hE : g=p i.val) : i.val=u := by
    change i.val=p.symm g
    rw [hE,Equiv.symm_apply_apply]
  by_cases hu : D u=j
  · change (∑ i : T, if g=p i.val then f i.val else 0)=if D u=j then f u else 0
    rw [if_pos hu,Finset.sum_eq_single (⟨u,hu⟩ : T)]
    · change (if g=p u then f u else 0)=f u
      rw [show p u=g from Equiv.apply_symm_apply _ _,if_pos rfl]
    · intro i _ hi
      exact if_neg (fun hE=>hi (Subtype.ext (hp i hE)))
    · intro hx
      exact False.elim (hx (Finset.mem_univ _))
  · change (∑ i : T, if g=p i.val then f i.val else 0)=if D u=j then f u else 0
    rw [if_neg hu]
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro hE
    have hpr := i.property
    rw [hp i hE] at hpr
    exact hu hpr

theorem alloc_row {h e m : ℕ} (hh : 2≤h) (he : 1≤e) (hm : h+1≤m) (i : Ix h e) :
    (∑ g, alloc hh he m i g)=M m i := by
  unfold alloc
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases hi : Active h i.val
  · simp only [main,spill,hi,if_true,M,U_active hi]
    omega
  · simp [main,spill,hi]

theorem alloc_col {h e m : ℕ} (hh : 2≤h) (he : 1≤e) (j : Fin 2) (g : Ix h e) :
    (∑ i : {i : Ix h e // D i=j},alloc hh he m i.val g)=quota hh he m j g := by
  unfold alloc quota
  rw [Finset.sum_add_distrib,perm_column,perm_column]

theorem alloc_chunks {h e m : ℕ} (hh : 2≤h) (he : 1≤e) (hm : h+1≤m) (i g : Ix h e) :
    alloc hh he m i g=0 ∨ (D i).val+1≤alloc hh he m i g := by
  have hd := (D i).isLt
  have hMain : (D i).val+1≤main m i := by
    unfold main
    split_ifs
    · omega
    · unfold M
      omega
  have hSpill : spill i=0 ∨ (D i).val+1≤spill i := by
    unfold spill
    split_ifs <;> omega
  unfold alloc
  rcases hSpill with hs|hs <;> split_ifs <;> omega

theorem alloc_legal {h e m : ℕ} (hh : 2≤h) (he : 1≤e) (i g : Ix h e) (hp : 0<alloc hh he m i g) :
    i≠g ∧ finRotate (h*4+e) i≠g := by
  by_cases hP : g=primary h e hh he i
  · rw [hP]
    exact primary_legal hh he i
  have hS : g=secondary h e i := by
    by_contra hn
    simp [alloc,hP,hn] at hp
  have hA : Active h i.val := by
    by_contra hn
    have hS' : secondary h e i≠primary h e hh he i := by rw [←hS]; exact hP
    simp [alloc,hS,spill,hn,hS'] at hp
  rw [hS]
  exact secondary_legal hh he hA
#print axioms alloc_row
#print axioms alloc_col
#print axioms alloc_chunks
#print axioms alloc_legal

theorem primary_head {h e : ℕ} (hh : 2≤h) (he : 1≤e) (g : Ix h e)
    (hg : Z h g.val ∨ One h g.val) :
    let i := (primary h e hh he).symm g
    U i=1 ∧ D i=1 ∧ (Active h i.val ↔ One h g.val) := by
  let i := (primary h e hh he).symm g
  have hi : i.val=g.val+1 := by
    change src h e g.val=g.val+1
    unfold src
    rcases hg with hz|ho
    · unfold Z at hz
      split_ifs <;> omega
    · unfold One at ho
      split_ifs <;> omega
  have hx : g.val+2<h*4+e := by
    rcases hg with hz|ho
    · unfold Z at hz; omega
    · unfold One at ho; omega
  have hNext : (finRotate (h*4+e) i).val=g.val+2 := by rw [nextval hh he,hi,show g.val+1+1=g.val+2 by omega,if_pos hx]
  have hU : U i=1 := by
    apply if_neg
    rw [hi]
    unfold Z
    rcases hg with hz|ho
    · unfold Z at hz; omega
    · unfold One at ho; omega
  have hV : U (finRotate (h*4+e) i)=1 := by
    apply if_neg
    rw [hNext]
    unfold Z
    rcases hg with hz|ho
    · unfold Z at hz; omega
    · unfold One at ho; omega
  have hD : D i=1 := by
    apply Fin.ext
    change U i+U (finRotate (h*4+e) i)-1=1
    rw [hU,hV]
  refine ⟨hU,hD,?_⟩
  unfold Active One
  rw [hi]
  omega

theorem quota_zero {h e m : ℕ} (hh : 2≤h) (he : 1≤e) (g : Ix h e) (hz : Z h g.val) :
    ∀ j : Fin 2, quota hh he m j g=if j=1 then m+1+h else 0 := by
  obtain ⟨hu,hd,ha⟩ := primary_head hh he g (Or.inl hz)
  have hno : ¬Active h ((primary h e hh he).symm g).val := by
    intro ht
    have ho := ha.mp ht
    unfold One at ho
    unfold Z at hz
    omega
  have hs := (secondary_active g).2 hz
  have hsD := D_active hh he hs
  intro j
  unfold quota main spill M
  simp only [hd,hsD,hs,hno,if_true,if_false,hu]
  by_cases hj : j=1
  · subst j; simp
  · have hj' : (1:Fin 2)≠j := Ne.symm hj
    simp [hj,hj']

theorem quota_one {h e m : ℕ} (hh : 2≤h) (he : 1≤e) (g : Ix h e) (ho : One h g.val) :
    quota hh he m 1 g=m+1-h := by
  obtain ⟨_,hd,ha⟩ := primary_head hh he g (Or.inr ho)
  have hp := ha.mpr ho
  have hz : ¬Z h g.val := by intro hz'; unfold Z at hz'; unfold One at ho; omega
  have hs : ¬Active h ((secondary h e).symm g).val := fun H=>(hz ((secondary_active g).1 H))
  simp [quota,main,spill,hd,hp,hs]

theorem quota_single {h e m : ℕ} (hh : 2≤h) (he : 1≤e) (hm : h+1≤m) (g : Ix h e) :
    ∃ j₀ : Fin 2, ∃ q : ℕ, q≤2*m ∧ ∀ j : Fin 2,quota hh he m j g=if j=j₀ then q else 0 := by
  by_cases hz : Z h g.val
  · exact ⟨1,m+1+h,by omega,quota_zero hh he g hz⟩
  · let i := (primary h e hh he).symm g
    have hs : ¬Active h ((secondary h e).symm g).val := fun H=>hz ((secondary_active g).1 H)
    refine ⟨D i,main m i,?_,?_⟩
    · have hu := U_le i
      unfold main M
      split_ifs <;> omega
    · intro j
      simp only [quota,spill,hs,if_false,ite_self,add_zero]
      change (if D i=j then main m i else 0) = if j=D i then main m i else 0
      by_cases H:j=D i
      · simp [H]
      · simp [H,Ne.symm H]
#print axioms quota_zero
#print axioms quota_one
#print axioms quota_single
end RectangularH3.EarlyTransport46.OddShortTail2159
