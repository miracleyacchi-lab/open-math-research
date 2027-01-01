import U2Sound121
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
namespace Num120
variable {P h Q e x W n:ℕ} {u:Plan}

theorem subset122 (U V:ℕ→ℕ) (ok:test P h Q e l U V a K 0=true):
    Inequality113 P h Q e K l (fun i:Fin a=>U i.val) (fun i:Fin a=>V i.val):=by
  intro T
  let keep:ℕ→Bool:=fun i=>if h:i<a then decide ((⟨i,h⟩:Fin a)∈T) else false
  have hv:=test121 U V keep ok
  rw [sum121,sum121,Nat.zero_add] at hv
  have ff:(∑i:Fin a,if keep i.val then V i.val else 0)=∑i∈T,V i.val:=by
    rw [←show Finset.univ.filter (fun i=>i∈T)=T by ext;simp,Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _=>by simp [keep]
  have mm:(∑i:Fin a,if keep i.val then 0 else U i.val)+(∑i∈T,U i.val)=∑i:Fin a,U i.val:=by
    rw [←show Finset.univ.filter (fun i=>i∈T)=T by ext;simp,Finset.sum_filter,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _=>by by_cases hi:i∈T <;>simp [keep,hi]
  rw [ff] at hv
  exact hv.trans (Nat.le_sub_of_add_le mm.le)

def valid122 (a b c r:ℕ) (u:Plan) (g:ℕ) :Prop:=
  let i:=u.i g
  let j:=u.j g
  let p:=u.P g
  let q:=u.Q g
  let d:=shared a b r i
  let e:=shared a b r j
  i<a ∧ j<a ∧ i≠g ∧ j≠g ∧ i≠j ∧ next a i≠g ∧ next a j≠g ∧
    p≤count a r i ∧ q≤count a r j ∧
    p-d≤spare a b r i ∧ q-e≤spare a b r j ∧ d+1≤p ∧ e+1≤q ∧ 2≤ell a c r g

theorem unpack122 {g:ℕ} (ok:valid a b c r u g=true):
    valid122 a b c r u g ∧
    test (u.P g) (shared a b r (u.i g)) (u.Q g) (shared a b r (u.j g)) (ell a c r g)
      (M a r u g) (F a b r u g) a (Num120.K a b r g) 0=true:=by
  simp only [valid,valid122,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  exact ok

/-- The two indices in a plan are genuine elements of Fin a. -/
def left122 (g:Fin a) (ok:valid a b c r u g.val=true):Fin a:=⟨u.i g.val,(unpack122 ok).1.1⟩
def right122 (g:Fin a) (ok:valid a b c r u g.val=true):Fin a:=⟨u.j g.val,(unpack122 ok).1.2.1⟩

theorem capacity122 (a r g p t:ℕ) (u:Plan) (eq:active u g t=p) (hp:p≤count a r t):
    p+M a r u g t≤count a r t:=by
  unfold M
  rw [eq]
  split <;>omega
theorem capacityF122 (a b r g p t:ℕ) (u:Plan) (eq:active u g t=p)
    (hp:p-shared a b r t≤spare a b r t):
    F a b r u g t+(p-shared a b r t)≤spare a b r t:=by
  unfold F
  rw [eq]
  split <;>omega

#print axioms subset122
#print axioms unpack122
end Num120
end
end RectangularH3.U2Jan
