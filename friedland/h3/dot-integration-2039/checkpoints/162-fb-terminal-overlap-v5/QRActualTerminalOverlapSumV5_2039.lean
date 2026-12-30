import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/- SOURCE ONLY. Exact weaker terminal-overlap cap without any equal
   pair-rank or uniform intersection hypothesis. At every true terminal
   physical label point, each mark has g-dimensional C_i and every
   t distinct marks have zero intersection. Sum actual pair overlap
   dimensions, using cyclic peer windows, rather than arbitrary
   independent pair maxima. No numerical rank search. -/
namespace FAHall2039
open Module Submodule
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Relative codimension subadditivity inside one fixed W for a finite
    intersection of actual submodules. Proof uses dimension of the
    genuine sup and inf, as in old Drop713, with variable individual loss. -/
theorem qrFiniteOwnerCodimSum2039 {V J:Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Fintype J]
    (W:Submodule ℂ V) (D:J→Submodule ℂ V)
    (dead:(W ⊓ ⨅ j,D j)=⊥) :
    finrank ℂ ↥W≤∑ j:J, (finrank ℂ ↥W-finrank ℂ ↥(W⊓D j)) := by
  classical
  let S(s:Finset J):Submodule ℂ V:=W⊓⨅ j∈s,D j
  have step (s:Finset J):
      finrank ℂ ↥W≤finrank ℂ ↥(S s)+
        ∑ j∈s,(finrank ℂ ↥W-finrank ℂ ↥(W⊓D j)) := by
    induction s using Finset.induction_on with
    | empty =>
      have e:S ∅=W:=by ext x;simp [S]
      rw [e]
      simp
    | @insert i s h ih =>
      have low:=Submodule.finrank_mono
        (sup_le_sup_right (show S s≤W from inf_le_left) (D i))
      have t:=Submodule.finrank_sup_add_finrank_inf_eq (S s) (D i)
      have tw:=Submodule.finrank_sup_add_finrank_inf_eq W (D i)
      have cap:=Submodule.finrank_mono (show W⊓D i≤W from inf_le_left)
      have val:S (insert i s)=S s⊓D i:=by
        ext x
        simp only [S,Submodule.mem_inf,Submodule.mem_iInf,Finset.mem_insert]
        constructor
        · rintro ⟨h0,h1⟩
          exact ⟨⟨h0,fun j hj=>h1 j (.inr hj)⟩,h1 i (.inl rfl)⟩
        rintro ⟨⟨h0,h1⟩,h2⟩
        refine ⟨h0,?_⟩
        rintro j (rfl|hj)
        · exact h2
        · exact h1 j hj
      rw [val,Finset.sum_insert h]
      omega
  have e:S Finset.univ=(W⊓⨅j,D j):=by ext x;simp [S]
  have last:=step Finset.univ
  rw [e,dead,finrank_bot,zero_add] at last
  exact last

/-- Every cyclic length-d window is a literal injection into the m
    peer labels. Summing yields d occurrences of every real peer.
    No division/rounding and no binomial-count identity needed. -/
theorem qrCyclicWindowAverage2039 {m d g:ℕ}
    (hd:0<d) (dm:d≤m) (v:Fin m→ℕ)
    (bounds:∀e:Fin d↪Fin m, (∑ j:Fin d,v (e j))≤(d-1)*g) :
    d*(∑ i:Fin m,v i)≤m*((d-1)*g) := by
  classical
  have : NeZero m:=⟨by omega⟩
  let base:Fin d↪Fin m:=Fin.castLEEmb dm
  let e(i:Fin m):Fin d↪Fin m:=base.trans (Equiv.addRight i).toEmbedding
  have perm (j:Fin d):(∑ i:Fin m,v (e i j))=∑ i:Fin m,v i:=by
    change (∑ i:Fin m,v (base j+i))=_
    simp_rw [add_comm (base j)]
    exact Equiv.sum_comp (Equiv.addRight (base j)) v
  calc
    d*(∑ i:Fin m,v i)=(∑ _j:Fin d,∑ i:Fin m,v i):=by simp
    _=(∑ j:Fin d,∑ i:Fin m,v (e i j)):=by
      apply Finset.sum_congr rfl
      intro j _
      exact (perm j).symm
    _=(∑ i:Fin m,∑ j:Fin d,v (e i j)):=Finset.sum_comm
    _≤(∑ i:Fin m,(d-1)*g):=Finset.sum_le_sum (fun i _=>bounds (e i))
    _=m*((d-1)*g):=by simp

/-- For one real owner i and any injective d-peer sublist, the true
    terminal intersection of owner + these d peers is zero. Thus
    that owner's summed d actual pair overlaps are at most (d−1)g. -/
theorem qrOneOwnerTerminalWindow2039 {V:Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {m d g:ℕ}
    (hd:0<d) (C:Fin (m+1)→Submodule ℂ V)
    (dim:∀i,finrank ℂ ↥(C i)=g)
    (terminal:∀s:Fin (d+1)↪Fin (m+1),(⊤ ⊓ ⨅ j,C (s j))=⊥)
    (i:Fin (m+1)) (e:Fin d↪Fin m) :
    (∑ j:Fin d,finrank ℂ ↥(C i⊓C (i.succAbove (e j))))≤(d-1)*g := by
  classical
  let peer:Fin m↪Fin (m+1):=i.succAboveEmb
  let s:Fin (d+1)↪Fin (m+1):=
    ⟨Fin.cases i (fun j=>peer (e j)),by
      intro x
      refine Fin.cases ?_ (fun a=>?_) x
      · intro y
        refine Fin.cases ?_ (fun b=>?_) y
        · intro _;rfl
        · intro eq
          change i=peer (e b) at eq
          exact (Fin.succAbove_ne i (e b) eq.symm).elim
      · intro y
        refine Fin.cases ?_ (fun b=>?_) y
        · intro eq
          change peer (e a)=i at eq
          exact (Fin.succAbove_ne i (e a) eq).elim
        · intro eq
          change peer (e a)=peer (e b) at eq
          exact congrArg Fin.succ (e.injective (peer.injective eq))⟩
  have dead:(C i⊓⨅ j:Fin d,C (peer (e j)))=⊥:=by
    apply eq_bot_iff.mpr
    intro x hx
    have full:x∈(⊤ ⊓ ⨅ j:Fin (d+1),C (s j)):=by
      refine ⟨by simp,?_⟩
      apply (Submodule.mem_iInf _).mpr
      intro j
      refine Fin.cases ?_ (fun a=>?_) j
      · exact hx.1
      · exact (Submodule.mem_iInf _).mp hx.2 a
    rwa [terminal s] at full
  have loss:=qrFiniteOwnerCodimSum2039 (C i) (fun j:Fin d=>C (peer (e j))) dead
  rw [dim i] at loss
  let v(j:Fin d):ℕ:=finrank ℂ ↥(C i⊓C (peer (e j)))
  have leG (j:Fin d):v j≤g:=by
    rw [←dim i]
    exact Submodule.finrank_mono (show C i⊓C (peer (e j))≤C i from inf_le_left)
  have eqsum:(∑j:Fin d,v j)+(∑j:Fin d,(g-v j))=d*g:=by
    calc
      _=(∑j:Fin d,(v j+(g-v j))):=(Finset.sum_add_distrib).symm
      _=(∑_j:Fin d,g):=by
        apply Finset.sum_congr rfl
        intro j _
        exact Nat.add_sub_of_le (leG j)
      _=d*g:=by simp
  have split:d*g=(d-1)*g+g:=by
    calc
      _=(d-1+1)*g:=by rw [Nat.sub_add_cancel (by omega:1≤d)]
      _=_:=by rw [Nat.add_mul,one_mul]
  change g≤(∑j:Fin d,(g-v j)) at loss
  change (∑j:Fin d,v j)≤(d-1)*g
  omega

/-- Exact UNROUNDED ordered pair cap. Put k=m+1, t=d+1. This is
    (t−1) times the *actual* ordered pair overlap sum bounded by
    k(k−1)g(t−2), enough for the literal remaining QR arithmetic.
    No equal pairwise overlap dimensions or all-subset mx required. -/
theorem qrOrderedTerminalOverlap2039 {V:Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {m d g:ℕ}
    (hd:0<d) (dm:d≤m) (C:Fin (m+1)→Submodule ℂ V)
    (dim:∀i,finrank ℂ ↥(C i)=g)
    (terminal:∀s:Fin (d+1)↪Fin (m+1),(⊤ ⊓ ⨅ j,C (s j))=⊥) :
    d*(∑ i:Fin (m+1),∑ j:Fin m,finrank ℂ ↥(C i⊓C (i.succAbove j)))≤
      (m+1)*m*g*(d-1) := by
  classical
  have own (i:Fin (m+1)):
      d*(∑ j:Fin m,finrank ℂ ↥(C i⊓C (i.succAbove j)))≤m*((d-1)*g):=
    qrCyclicWindowAverage2039 hd dm (fun j=>finrank ℂ ↥(C i⊓C (i.succAbove j)))
      (fun e=>qrOneOwnerTerminalWindow2039 hd C dim terminal i e)
  calc
    _=(∑ i:Fin (m+1),d*(∑ j:Fin m,finrank ℂ ↥(C i⊓C (i.succAbove j)))):=
      Finset.mul_sum Finset.univ (fun i:Fin (m+1)=>∑ j:Fin m,finrank ℂ ↥(C i⊓C (i.succAbove j))) d
    _≤(∑ _i:Fin (m+1),m*((d-1)*g)):=Finset.sum_le_sum (fun i _=>own i)
    _=(m+1)*(m*((d-1)*g)):=by simp
    _=(m+1)*m*g*(d-1):=by ring

/-- The literal rounded-down cap from the exact unrounded inequality. -/
theorem qrOrderedTerminalOverlapFloor2039 {V:Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {m d g:ℕ}
    (hd:0<d) (dm:d≤m) (C:Fin (m+1)→Submodule ℂ V)
    (dim:∀i,finrank ℂ ↥(C i)=g)
    (terminal:∀s:Fin (d+1)↪Fin (m+1),(⊤ ⊓ ⨅ j,C (s j))=⊥) :
    (∑ i:Fin (m+1),∑ j:Fin m,finrank ℂ ↥(C i⊓C (i.succAbove j)))≤
      ((m+1)*m*g*(d-1))/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [mul_comm _ d]
  exact qrOrderedTerminalOverlap2039 hd dm C dim terminal

#print axioms qrFiniteOwnerCodimSum2039
#print axioms qrCyclicWindowAverage2039
#print axioms qrOneOwnerTerminalWindow2039
#print axioms qrOrderedTerminalOverlap2039
#print axioms qrOrderedTerminalOverlapFloor2039
end
end FAHall2039

