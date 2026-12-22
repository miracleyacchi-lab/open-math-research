import X2ShortNativeSlots0258
namespace RectangularH3.X2
open RectangularH3.EarlyTransport46

/-- The original all-owner §8.37 remainder (including zero-send owners)
supplies the expanded native chart sizes. The two slot inequalities
r≤d and d−r≤out-dimension are not new hypotheses: the latter follows
from the true balanced plane sizes and the literal positive remainder. -/
theorem x2_original_remainder_slots0338 {a b R : ℕ} (ha : 0<a)
    (G : Equiv.Perm (Fin a)) (y : Fin a→ℕ) :
    let M := balancedOwner100 a R
    let d := fun u=>M u+M (finRotate a u)-b
    let out := G.trans (finRotate a)
    let o := fun u=>M u+M (out u)-b
    let q := fun u=>y u/d u
    let rem := fun u=>y u%d u
    let eps := fun u=>if rem u=0 then 0 else 1
    let r := fun u=>if rem u=0 then d u else rem u
    let p := fun u=>M u-q u-eps u
    (∀u,2≤d u) → (∀u,d u<b-M (out u)) → (∀u,0<p u) →
    let F := fun u=>Fin (p u)⊕(Fin (q u)⊕Fin (eps u))
    let W := fun u=>Fin (d u-r u)⊕Fin (r u)
    let WP := fun u=>Fin (d u-r u)
    let OC := fun u=>Fin (o u-(d u-r u))
    let EC := fun u=>Fin (M u-(d u+o u))
    (∀u,0<r u ∧ r u≤d u ∧ d u-r u≤o u) ∧
    (∀u,Fintype.card (F u)=M u) ∧
    (∀u,y u=0 → q u=0 ∧ eps u=0 ∧ r u=d u) ∧
    ∃ _e : ∀u,F u ≃ W u ⊕ (WP u⊕OC u)⊕EC u,
      (∀u,Fintype.card (W u)=d u) ∧
      (∀u,Fintype.card (WP u)+Fintype.card (OC u)=o u) ∧
      (∀u,r u=d u → Fintype.card (OC u)+(b-M (out u))=Fintype.card (F u)) := by
  intro M d out o q rem eps r p hD hOut hp F W WP OC EC
  have hR (u : Fin a) : 0<r u ∧ r u≤d u ∧ d u-r u≤o u := by
    have hd := hD u
    have hrem : rem u<d u := Nat.mod_lt _ (by omega)
    have hN := balanced_owner_bounds100 ha (R:=R) (finRotate a u)
    have hO := balanced_owner_bounds100 ha (R:=R) (out u)
    change R/a≤M (finRotate a u) ∧ M (finRotate a u)≤R/a+1 at hN
    change R/a≤M (out u) ∧ M (out u)≤R/a+1 at hO
    have hdo : d u≤o u+1 := by
      change M u+M (finRotate a u)-b≤M u+M (out u)-b+1
      omega
    by_cases h : rem u=0
    · change (0<if rem u=0 then d u else rem u) ∧ _ ∧ _
      simp only [r,if_pos h,Nat.sub_self,zero_le,le_rfl,and_true]
      omega
    · have hr : r u=rem u := by simp [r,h]
      omega
  have hF (u : Fin a) : Fintype.card (F u)=M u := by
    have h := x2_paper_original_labels2159 (M u) (d u) (y u) (by have := hD u; omega)
      (hp u)
    exact h.1
  refine ⟨hR,hF,?_,?_⟩
  · intro u h
    have hq : q u=0 := by dsimp [q]; rw [h,Nat.zero_div]
    have hs : rem u=0 := by dsimp [rem]; rw [h,Nat.zero_mod]
    exact ⟨hq,by simp [eps,hs],by simp [r,hs]⟩
  · exact x2_short_native_slots0258 ha G hF r hD hOut
      (fun u=>(hR u).2.1) (fun u=>(hR u).2.2)

#print axioms x2_original_remainder_slots0338
end RectangularH3.X2
