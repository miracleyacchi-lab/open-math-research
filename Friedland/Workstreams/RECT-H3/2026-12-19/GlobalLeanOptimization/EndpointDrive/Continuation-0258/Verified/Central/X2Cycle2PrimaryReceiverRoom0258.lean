import X2PaperOriginalLabels2159
namespace RectangularH3.X2
open RectangularH3.EarlyTransport46

theorem x2_cycle2_primary_receiver_room0258 {a b R : ℕ} (ha : 0<a)
    (G : Equiv.Perm (Fin a)) (j i p g o z : Fin a)
    (hj : finRotate a j=i) (hi : finRotate a i=p) (hp : finRotate a p=g)
    (_hg : finRotate a g=o) (ho : finRotate a o=z)
    (hjO : (G.trans (finRotate a)) j=g) (hiO : (G.trans (finRotate a)) i=o)
    (hpO : (G.trans (finRotate a)) p=z) :
    let M := balancedOwner100 a R
    let d := fun u=>M u+M (finRotate a u)-b
    (∀u,2≤d u) → (∀u,d u<b-M ((G.trans (finRotate a)) u)) → d i+1≤b-M g := by
  intro M d hD hOut
  have dJ : d j=M j+M i-b := by change M j+M (finRotate a j)-b=_; rw [hj]
  have dI : d i=M i+M p-b := by change M i+M (finRotate a i)-b=_; rw [hi]
  have dP : d p=M p+M g-b := by change M p+M (finRotate a p)-b=_; rw [hp]
  have qJ := hOut j
  have qI := hOut i
  have qP := hOut p
  change d j < b-M ((G.trans (finRotate a)) j) at qJ
  change d i < b-M ((G.trans (finRotate a)) i) at qI
  change d p < b-M ((G.trans (finRotate a)) p) at qP
  rw [hjO] at qJ
  rw [hiO] at qI
  rw [hpO] at qP
  have lowJ := hD j
  have lowI := hD i
  have lowP := hD p
  have B (u : Fin a) : R/a≤M u ∧ M u≤R/a+1 := balanced_owner_bounds100 ha (R:=R) u
  have Adj (u : Fin a) : (2*R)/a≤M u+M (finRotate a u) ∧ M u+M (finRotate a u)≤(2*R)/a+1 := balanced_owner_pair_bounds100 ha (R:=R) u
  obtain ⟨bj,bj'⟩ := B j
  obtain ⟨bi,bi'⟩ := B i
  obtain ⟨bp,bp'⟩ := B p
  obtain ⟨bg,bg'⟩ := B g
  obtain ⟨bo,bo'⟩ := B o
  obtain ⟨bz,bz'⟩ := B z
  have AP := (Adj p).2
  have AJ := (Adj j).1
  have AO := (Adj o).1
  rw [hp] at AP
  rw [hj] at AJ
  rw [ho] at AO
  omega
#print axioms x2_cycle2_primary_receiver_room0258
end RectangularH3.X2
