import Mixed913
import Grid274
namespace RectangularH3.Join914
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 MvPolynomial
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 110000
variable {a b c r:ℕ} {P:Type} (G:Chart r c P)
variable (src:Fin r→Fin c→MvPolynomial Unit ℂ) (lead:P→Fin c→MvPolynomial Unit ℂ)

def layer (q:Fin c) : Matrix (Cells a b) (J a b c r P) (MvPolynomial (xyLabel a b r) ℂ) :=
  fun (i,j) col => match col with
  | .inl (s,.inl v) => if v=i then X (s,.inr j)*C (constantCoeff (src s q)) else 0
  | .inl (s,.inr (.inl v)) => if v=j then X (s,.inl i)*C (constantCoeff (src s q)) else 0
  | .inl (s,.inr (.inr v)) => if v=q then X (s,.inl i)*X (s,.inr j) else 0
  | .inr p => X (G.m p,.inl i)*X (G.l p,.inr j)*C (constantCoeff (lead p q))
def atLayer (z:xyLabel a b r→ℂ) (q:Fin c) : Matrix (Cells a b) (J a b c r P) ℂ :=
  (layer G src lead q).map (eval z)
variable [Fintype P]
theorem grouped {H:Type} [Fintype H] (group:Fin c→H) (ch:P→H)
    (own:∀ t q,group (G.o t)≠group q → constantCoeff (src t q)=0)
    (bound:∀p q,ch p≠group q → constantCoeff (lead p q)=0)
    (move:∀ t:ℂ,t≠0 → ∀ p, ∃ w:ℂ,∀q,eval (fun _=>t) (lead p q)=
      w*(eval (fun _=>t) (src (G.l p) q)-eval (fun _=>t) (src (G.m p) q)))
    (perBlock:∀h:H,∃z:xyLabel a b r→ℂ,∀T:Fin c→Cells a b→ℂ,
      ∃w:J a b c r P→ℂ,∀q,group q=h→(atLayer G src lead z q).mulVec w=T q):
    GridSpan a b c r:=by
  let I (h:H):= {q:Fin c // group q=h} × Cells a b
  let M (h:H):Matrix (I h) (J a b c r P) (MvPolynomial (xyLabel a b r) ℂ):=
    fun (q,i) j=>layer G src lead q.val i j
  have per (h:H):∃z:xyLabel a b r→ℂ,Function.Surjective ((M h).map (eval z)).mulVec:=by
    obtain ⟨z,f⟩:=perBlock h
    refine ⟨z,?_⟩
    intro T
    obtain ⟨w,u⟩:=f (fun q i=>if t:group q=h then T (⟨q,t⟩,i) else 0)
    refine ⟨w,?_⟩
    funext ⟨q,i⟩
    have z0:=congrFun (u q.val q.property) i
    rw [dif_pos q.property] at z0
    exact z0
  obtain ⟨z,hz⟩:=joint_different_row_sizes M per
  let x (s:Fin r) (i:Fin a):ℂ:=z (s,.inl i)
  let y (s:Fin r) (j:Fin b):ℂ:=z (s,.inr j)
  let owner:=labelOwner (allMarkLay r)
  let tag:J a b c r P→H
    | .inl (s,.inl _) =>group (G.o s)
    | .inl (s,.inr (.inl _))=>group (G.o s)
    | .inl (_,.inr (.inr q))=>group q
    | .inr p=>ch p
  have ok (s:Fin r):owner s=some 0:=rfl
  have supp (q:Fin c) (i:Cells a b) (v:J a b c r P)
      (ne:tag v≠group q):atLayer G src lead z q i v=0:=by
    rcases i with ⟨i,j⟩
    rcases v with ⟨s,k|k|k⟩|p
    · simp [atLayer,layer,own s q ne]
    · simp [atLayer,layer,own s q ne]
    · have d:k≠q:=fun h=>ne (congrArg group h)
      simp [atLayer,layer,d]
    simp [atLayer,layer,bound p q ne]
  apply one_prototype_native_grid (allWidthBlock c) (allMarkLay r) 0
  apply actual_local_witness_from_filtered_jacobian owner 0 G.l G.m
    (fun _=>⟨rfl,rfl⟩) x y src lead move
  intro T
  choose Q hQ using fun h=>hz h (fun (q,i)=>T (i.1,i.2,q.val))
  refine ⟨fun v=>Q (tag v) v,?_⟩
  funext ⟨i,j,q⟩
  have h:=(congrFun (hQ (group q)) (⟨q,rfl⟩,(i,j)))
  refine Eq.trans ?_ h
  change (∑v,eval (fun _=>0) (filteredJac owner 0 x y G.l G.m src lead (i,j,q) v)*Q (tag v) v)=
    ∑v,atLayer G src lead z q (i,j) v*Q (group q) v
  apply Finset.sum_congr rfl
  intro v _
  have e:eval (fun _=>0) (filteredJac owner 0 x y G.l G.m src lead (i,j,q) v)=
      atLayer G src lead z q (i,j) v:=by
    rcases v with ⟨s,k|k|k⟩|p <;> simp [filteredJac,atLayer,layer,ok,x,y]
    all_goals split <;> simp
  rw [e]
  by_cases t:tag v=group q
  · rw [t]
  rw [supp q (i,j) v t,zero_mul,zero_mul]
#print axioms grouped
end
end RectangularH3.Join914
