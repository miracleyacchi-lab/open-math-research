import RectScope
import TwinScale
namespace ResearchVerification.Friedland.RectH2.PoleCompression.Twin
open Matrix Module WeightedMoments AlignedSingleProduct ActualSupportRank
  ActualGenericCompletion PolynomialRightChart
noncomputable section
set_option maxHeartbeats 2800000
variable {a g u d k x : ℕ}

def L (a g x : ℕ) (i : Fin 3) : Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ :=
  fun r l =>
  let m := Sum.elim Fin.val (fun _ => a) l.1
  if i=0 then if r.val=m then 1 else 0
  else if r.val<a then 0 else if m=r.val-a+(if i=1 then 0 else x) then 1 else 0

theorem rank_bound (hg : a+x≤g) (hx : 2*x≤a) (hu : 2*k≤u) (hd : u+k≤d)
    (lam : Fin 3 → ℂ) (hi : Function.Injective lam) (hn : ∀ i,lam i≠0) :
    ∃ z : Param (paths (Fin u) (Fin d)) → ℂ,
      MvPolynomial.eval z (jointRegular (paths (Fin u) (Fin d)) lam)≠0 ∧
      a*u+2*(x*k)≤(actualMatrix (L a g x) lam z).rank := by
  let p : Fin x → Fin a := fun i => ⟨i.val,by omega⟩
  let q : Fin x → Fin a := fun i => ⟨i.val+x,by omega⟩
  let c : Fin u → Fin d := fun i => ⟨i.val,by omega⟩
  let f : Fin k → Fin u := fun i => ⟨i.val,by omega⟩
  let h : Fin k → Fin u := fun i => ⟨i.val+k,by omega⟩
  let t : Fin k → Fin d := fun i => ⟨i.val+u,by omega⟩
  obtain ⟨z,hz,hc,h₀,h₁,h₂⟩ := weights lam hi hn c
    (by intro i j e;simpa [c,Fin.ext_iff] using e) f h
    (by intro i j e;simpa [f,Fin.ext_iff] using e)
    (by intro i j e;simpa [h,Fin.ext_iff] using e)
    (by intro i j;simp [f,h,Fin.ext_iff];omega) t
    (by intro i j e;simpa [t,Fin.ext_iff] using e)
    (by intro i j;simp [t,c,Fin.ext_iff];omega)
  let R : Rows a u x k → Fin g × Fin u :=
    Sum.elim (fun y => (⟨y.1.val,by omega⟩,y.2))
      (Sum.elim (fun y => (⟨y.1.val+a,by omega⟩,f y.2))
        (fun y => (⟨y.1.val+a,by omega⟩,h y.2)))
  let S := actualMatrix (L a g x) lam z
  let T := S.submatrix R id
  let N := fun i => across (actualPoleMoment (paths (Fin u) (Fin d)) z (lam i))
  have main (i : Fin a) (b : Fin u) (v : Fin a) (l : Fin d) :
      T (.inl (i,b)) (v,l) = if i=v then N 0 l b else 0 := by
    simp [T,S,R,N,actualMatrix,rectMatrix,Fin.sum_univ_three,blocks,L,-Fin.val_eq_zero_iff,
      Fin.ext_iff,i.isLt,ite_mul]
    change (if i.val=v.val then (1:ℂ) else 0)*N 0 l b = if i.val=v.val then N 0 l b else 0
    rw [ite_mul,one_mul,zero_mul]
  have aux (i : Fin x) (b : Fin u) (v : Fin a) (l : Fin d) :
      S (⟨i.val+a,by omega⟩,b) (v,l) =
      (if p i=v then N 1 l b else 0)+(if q i=v then N 2 l b else 0) := by
    have h₁ : i.val+a≠v.val := by omega
    have h₂ : ¬ i.val+a<a := by omega
    simp [S,N,actualMatrix,rectMatrix,Fin.sum_univ_three,blocks,L,-Fin.val_eq_zero_iff,
      Fin.ext_iff,h₁,h₂,p,q,ite_mul,eq_comm]
  have hdif (i : Fin x) (b : Fin u) (v : Fin a) (j : Fin k) :
      diff c f h t (fun l => S (⟨i.val+a,by omega⟩,b) (v,l)) j =
      (if p i=v then diff c f h t (fun l => N 1 l b) j else 0) +
      (if q i=v then diff c f h t (fun l => N 2 l b) j else 0) := by
    simp only [diff,aux]
    split_ifs <;> ring
  have hli : LinearIndependent ℂ T.row := by
    apply independence c f h t p q
      (by intro i j e;simpa [p,Fin.ext_iff] using e)
      (by intro i j e;simpa [q,Fin.ext_iff] using e)
      (by intro i j;simp [p,q,Fin.ext_iff];omega)
    · intro i b j v
      rw [main]
      simp [N,hc,ite_and]
    · intro i b v j
      by_cases e : i=v
      · simpa only [diff,main,e,if_true,N] using h₀ b j
      · simp [diff,main,e]
    · intro i b v j
      change diff c f h t (fun l => S (⟨i.val+a,by omega⟩,f b) (v,l)) j=_
      rw [hdif]
      simp only [N,h₁ 1 (by decide),h₁ 2 (by decide)]
      split_ifs <;> simp_all only [zero_add,add_zero]
    · intro i b v j
      change diff c f h t (fun l => S (⟨i.val+a,by omega⟩,h b) (v,l)) j=_
      rw [hdif]
      simp only [N,h₂ 1 (by decide),h₂ 2 (by decide),show (2 : Fin 3) ≠ 1 by decide,if_false,if_true]
      split_ifs <;> simp_all only [zero_add,add_zero]
  have hs : T.rank ≤ S.rank := Matrix.rank_submatrix_le S R id
  rw [hli.rank_matrix] at hs
  refine ⟨z,hz,?_⟩
  simpa only [Rows,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,two_mul] using hs
end
end ResearchVerification.Friedland.RectH2.PoleCompression.Twin

namespace ResearchVerification.Friedland.RectH2.TwinWidth
open PoleCompression OrderedPathWitness

theorem slots {a g u d x k : ℕ} (ha : 0<a) (hg : a+x≤g) (hx : 2*x≤a)
    (hu : 2*k≤u) (hd : u+k≤d) (hr : a*d≤a*u+2*(x*k)+(4*u+d)) :
    JointWitness.SlotData a g u d := by
  let lam : Fin 3 → ℂ := fun i => (i.val : ℂ)+1
  have hi : Function.Injective lam := by
    intro i j e
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val:ℂ)+1=(j.val:ℂ)+1 from e)
  have hn (i) : lam i≠0 := by
    unfold lam
    exact_mod_cast Nat.succ_ne_zero i.val
  obtain ⟨p,hp,hm⟩ := Twin.rank_bound hg hx hu hd lam hi hn
  refine ⟨3,lam,hi,hn,Twin.L a g x,by decide,by omega,by omega,p,hp,?_⟩
  have he := projected_dimension (Twin.L a g x) lam p
  simp only [Fintype.card_fin] at he
  rw [← nullity,nodes]
  omega

def Test (b c : ℕ) : Prop :=
  let r := expected b c
  let a := 2*b-r
  let g := 3*r-5*b
  let u := r-c
  let d := 4*c-3*r
  let x := min (a/2) (g-a)
  let k := min (u/2) (d-u)
  r=5*a+2*g ∧ b=3*a+g ∧ r=4*u+d ∧ c=3*u+d ∧
    0<a ∧ a+x≤g ∧ 2*x≤a ∧ 2*k≤u ∧ u+k≤d ∧ a*d≤a*u+2*(x*k)+(4*u+d)
instance (b c : ℕ) : Decidable (Test b c) := by unfold Test; dsimp only; infer_instance

theorem by_test (b c : ℕ) (h : Test b c) : BoundedWitness b c (expected b c) := by
  let r := expected b c
  let a := 2*b-r
  let g := 3*r-5*b
  let u := r-c
  let d := 4*c-3*r
  let x := min (a/2) (g-a)
  let k := min (u/2) (d-u)
  obtain ⟨hq,hb,hp,hc,ha,hg,hx,hu,hd,hr⟩ := h
  apply bounded_of_complex
  apply full_owner_witness
  exact JointWitness.of_slot_data a g u d _ _ _ _ le_rfl hq hb hp hc
    (slots (x:=x) (k:=k) ha hg hx hu hd hr)

theorem first : BoundedWitness 43 63 (expected 43 63) := by
  exact by_test 43 63 (by decide +kernel)
theorem next_three : BoundedWitness 52 76 (expected 52 76) ∧
    BoundedWitness 53 76 (expected 53 76) ∧ BoundedWitness 53 78 (expected 53 78) :=
  ⟨by_test _ _ (by decide +kernel),by_test _ _ (by decide +kernel),by_test _ _ (by decide +kernel)⟩

def Remaining : Prop := ∀ b c d : ℕ,34≤b → b+1<c → c<2*b-4 →
    (42≤b ∨ VariableWidth.Hard b c) → 4*b+12 ≤ (3*(c-b)+1)*(c-b-1) →
    4*expected b c < (2*b-c)^2 → ¬VariableWidth.Covered b c → ¬Test b c →
    GapBound.Between b (c-b) d → 4*d+5 ≤ c-b → ((c-b)%2=0 → 6*d+6 ≤ c-b) →
    ComplexWitness b c (expected b c)

theorem exact_iff : RectOfficial.H2 ↔ Remaining := by
  rw [RectOfficial.exact_iff]
  constructor
  · intro h b c d hb hs hu he hp hq hc _ ht hd hg
    exact h b c d hb hs hu he hp hq hc ht hd hg
  · intro h b c d hb hs hu he hp hq hc ht hd hg
    by_cases hn : Test b c
    · exact complex_of_bounded (by_test b c hn)
    · exact h b c d hb hs hu he hp hq hc hn ht hd hg
end ResearchVerification.Friedland.RectH2.TwinWidth

namespace ResearchVerification.Friedland.RectH2.TwinWidth
open OrderedPathWitness
open scoped Nat

theorem balanced (b c : ℕ) (hb : 5 ≤ b) (hs : b < c) (hc : c < 2*(b-1))
    (h₁ : 16*b≤9*expected b c) (h₂ : 11*c≤9*expected b c)
    (h₃ : 4*expected b c≤5*c) : BoundedWitness b c (expected b c) := by
  by_cases he : c=b+1
  · subst c;exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  obtain ⟨ha,_,_,_,_,_,_,_,_⟩ := global_path_parameters b c hb (by omega) hc
  apply by_test
  unfold Test
  dsimp only
  let a := 2*b-expected b c
  let g := 3*expected b c-5*b
  let u := expected b c-c
  let d := 4*c-3*expected b c
  have hleft : min (a/2) (g-a)=a/2 := min_eq_left (by unfold a g;omega)
  have hright : min (u/2) (d-u)=d-u := min_eq_right (by unfold u d;omega)
  rw [hleft,hright]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  have hd : u+(d-u)=d := by unfold d u;omega
  have hu : d-u≤4*u+d := by omega
  have he := Nat.mul_le_mul_right (d-u) (show a ≤ 2*(a/2)+1 by omega)
  change a*d≤a*u+2*(a/2*(d-u))+(4*u+d)
  nlinarith only [hu,he,congrArg (fun y => a*y) hd]

theorem multiple_rank (t : ℕ) (ht : 0<t) : expected (99*t) (144*t)=176*t := by
  rw [expected_eq]
  have hpos : 0<99*t+144*t+1 := by omega
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hpos).mpr
    nlinarith
  · by_contra! hn
    have h₁ := (ceilDiv_le_iff_le_mul hpos).mp (le_refl (3*(99*t)*(144*t) ⌈/⌉ (99*t+144*t+1)))
    have h₂ := Nat.mul_le_mul_right (99*t+144*t+1)
      (show 3*(99*t)*(144*t) ⌈/⌉ (99*t+144*t+1)+1 ≤ 176*t from hn)
    nlinarith only [h₁,h₂,ht]

theorem multiples (t : ℕ) (ht : 0<t) :
    BoundedWitness (99*t) (144*t) (expected (99*t) (144*t)) := by
  apply balanced _ _ (by omega) (by omega) (by omega) <;> rw [multiple_rank t ht] <;> omega
end ResearchVerification.Friedland.RectH2.TwinWidth
