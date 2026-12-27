import Latest267
open RectangularH3 RectangularH3.PaperPencil

namespace RectangularH3.Bank29
open scoped BigOperators
set_option maxHeartbeats 1100000

/-- The capacity for one leg of (89), j = k - 1. -/
def V (a j d q : ℕ) := min (a-d) (a-(1+(j+1-q)*(d-1)))

def P (a j d q : ℕ) := min (V a j d q) (min q j)

def U (a j d q : ℕ) := min (V a j d q) (a-(j+1))

def H (a j d q : ℕ) := min (V a j d q) (P a j d q+U a j d q)

/-- After removing a column of maximal height d there are x tall and y
short columns. These are the three cut capacities for two integral supplies. -/
def after (d x y : ℕ) (f:ℕ→ℕ) := x*f d+y*f (d-1)

def Feasible (a b E j : ℕ) : Prop :=
  let d:=(E+j)/b+1
  let x:=(E+j)%b
  let y:=b-(x+1)
  let need:=j*d*(a-(j+1))
  2≤d ∧ d≤a ∧
  1+(j+1-d)*(d-1)≤a ∧
  (0<y → 1+(j+1-(d-1))*(d-1)≤a) ∧
  j*j≤after d x y (P a j d) ∧
  need≤after d x y (U a j d) ∧
  j*j+need≤after d x y (H a j d)

instance (a b E j:ℕ) : Decidable (Feasible a b E j) := by
  unfold Feasible
  dsimp only
  infer_instance

theorem between {ι : Type*} [DecidableEq ι] (L R:ι→ℕ) (order:∀ i,L i≤R i)
    (s:Finset ι) {n:ℕ} (lo:∑ i∈s,L i ≤ n) (hi:n ≤ ∑ i∈s,R i) :
    ∃ f:ι→ℕ, (∀ i,L i≤f i ∧ f i≤R i) ∧ (∑ i∈s,f i)=n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.sum_empty] at hi ⊢
    exact ⟨L,fun i=>⟨le_rfl,order i⟩,by omega⟩
  | @insert i s notin ih =>
    rw [Finset.sum_insert notin] at lo hi
    let m:=max (L i) (n-∑ k∈s,R k)
    have hh:=order i
    have a : L i≤m ∧ m≤R i ∧ m≤n := by unfold m;omega
    have ll : ∑ k∈s,L k ≤ ∑ k∈s,R k:=Finset.sum_le_sum (fun k _=>order k)
    obtain ⟨f,ok,sum⟩:=ih (n:=n-m) (by unfold m;omega) (by unfold m;omega)
    refine ⟨fun k=>if k=i then m else f k,?_,?_⟩
    · intro k
      by_cases e:k=i
      · subst k; simp only; exact ⟨a.1,a.2.1⟩
      simpa only [if_neg e] using ok k
    rw [Finset.sum_insert notin,if_pos rfl]
    have e : (∑ k∈s, if k=i then m else f k)=∑ k∈s,f k:=by
      refine Finset.sum_congr rfl fun k hk=>if_neg ?_
      rintro rfl
      exact notin hk
    rw [e,sum]
    omega

/-- Elementary integral two-commodity allocation. Start by reserving H-U for
the first supply, then add just enough to reach the requested amount. -/
theorem allocate {b A B : ℕ} (P U H:Fin b→ℕ)
    (hp:∀ i,P i≤H i) (hu:∀ i,U i≤H i) (mix:∀ i,H i≤P i+U i)
    (needP:A≤∑ i,P i) (needU:B≤∑ i,U i) (needH:A+B≤∑ i,H i) :
    ∃ p u:Fin b→ℕ, A≤∑ i,p i ∧ B≤∑ i,u i ∧
      ∀ i,p i≤P i ∧ u i≤U i ∧ p i+u i=H i := by
  let L (i:Fin b):=H i-U i
  have lower (i:Fin b) : L i≤P i:=by have:=mix i;unfold L;omega
  have s : (∑ i,L i)+(∑ i,U i)=∑ i,H i:=by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _=>Nat.sub_add_cancel (hu i)
  have t:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>lower i)
  obtain ⟨p,ok,pay⟩:=between L P lower Finset.univ (n:=max A (∑ i,L i))
    (le_max_right _ _) (max_le needP t)
  let u (i:Fin b):=H i-p i
  have eq (i:Fin b) : p i+u i=H i:=Nat.add_sub_of_le ((ok i).2.trans (hp i))
  have a : (∑ i,p i)+(∑ i,u i)=∑ i,H i:=by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _=>eq i
  refine ⟨p,u,by omega,by omega,fun i=>⟨(ok i).2,?_,eq i⟩⟩
  have h:= (ok i).1
  unfold L at h
  have := eq i
  omega

def balanced (b d x : ℕ) (i:Fin b) := if i.val<x+1 then d else d-1

theorem total {b d x y : ℕ} (size:b=x+1+y) (f:ℕ→ℕ) :
    (∑ i,f (balanced b d x i))=f d+after d x y f := by
  subst b
  rw [Fin.sum_univ_add]
  have tall (i:Fin (x+1)) : f (balanced (x+1+y) d x (Fin.castAdd y i))=f d := by
    exact congrArg f (if_pos i.isLt)
  have short (i:Fin y) : f (balanced (x+1+y) d x (Fin.natAdd (x+1) i))=f (d-1) := by
    unfold balanced
    exact congrArg f (if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)))
  simp only [tall,short,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,after]
  ring

theorem dropOne {b d x y : ℕ} (size:b=x+1+y) (f:ℕ→ℕ) (rise:f (d-1)≤f d)
    (ell:Fin b) :
    after d x y f ≤ ∑ i, if i=ell then 0 else f (balanced b d x i) := by
  have le:f (balanced b d x ell)≤f d:=by unfold balanced;split;exact le_rfl;exact rise
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ ell),if_pos rfl,zero_add]
  have same: (∑ i∈Finset.univ.erase ell,if i=ell then 0 else f (balanced b d x i))=
      ∑ i∈Finset.univ.erase ell,f (balanced b d x i) := by
    exact Finset.sum_congr rfl fun i hi=>if_neg (Finset.mem_erase.mp hi).1
  rw [same]
  have h:=total (d:=d) size f
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ ell)] at h
  omega


/-- Balancing the b marked columns uses only one pair of consecutive heights.
It suffices to test the three scalar cuts with one of the tallest columns omitted. -/
theorem ratios {a b E j:ℕ} (bo:1<b) (cond:Feasible a b E j) :
    ∃ q:Fin b→ℕ, (∑ i,q i)=E+(j+1) ∧ (∀ i,0<q i) ∧
      ∀ ell:Fin b, ∃ p u:Fin b→ℕ, p ell=0 ∧ u ell=0 ∧
        j*j≤∑ i,p i ∧ j*(q ell)*(a-(j+1)) ≤∑ i,u i ∧
        ∀ i, i≠ell → p i≤q i ∧ p i≤j ∧ u i≤a-(j+1) ∧ u i+q i≤a ∧
          p i+u i+q ell≤a ∧ p i+u i+1+(j+1-q i)*(q ell-1)≤a := by
  let d:=(E+j)/b+1
  let x:=(E+j)%b
  let y:=b-(x+1)
  let q:=balanced b d x
  let need:=j*d*(a-(j+1))
  unfold Feasible at cond
  dsimp only at cond
  obtain ⟨dl,du,bd,small,cp,cu,ch⟩:=cond
  change 2≤d at dl
  change d≤a at du
  change 1+(j+1-d)*(d-1)≤a at bd
  change 0<y → 1+(j+1-(d-1))*(d-1)≤a at small
  change j*j ≤ after d x y (P a j d) at cp
  change need ≤ after d x y (U a j d) at cu
  change j*j+need ≤ after d x y (H a j d) at ch
  have xm : x < b:=Nat.mod_lt (E+j) (by omega)
  have size : b=x+1+y:=by unfold y;omega
  have bound (i:Fin b) : 0<q i ∧ q i≤d ∧ 1+(j+1-q i)*(d-1)≤a := by
    unfold q balanced
    split
    · exact ⟨by omega,le_rfl,bd⟩
    exact ⟨by omega,by omega,small (by omega)⟩
  refine ⟨q,?_,fun i=>(bound i).1,?_⟩
  · have h:=total (d:=d) size id
    change (∑ i,q i)=d+(x*d+y*(d-1)) at h
    rw [h]
    have hd : b*(d-1)+x=E+j := by
      unfold d x
      rw [Nat.add_sub_cancel]
      exact Nat.div_add_mod _ _
    calc
      _ = (x+1+y)*(d-1)+x+1 := by
        have t : d=(d-1)+1 := by omega
        generalize d-1=v at *
        rw [t]
        ring
      _ = _ := by rw [←size,hd];omega
  intro ell
  have vv: V a j d (d-1)≤V a j d d:=by
    have h:=Nat.mul_le_mul_right (d-1) (show j+1-d ≤ j+1-(d-1) by omega)
    unfold V;omega
  have pp: P a j d (d-1)≤P a j d d:=by unfold P;omega
  have uu: U a j d (d-1)≤U a j d d:=by unfold U;omega
  have hh: H a j d (d-1)≤H a j d d:=by unfold H;omega
  let del (f:ℕ→ℕ) (i:Fin b) := if i=ell then 0 else f (q i)
  let s:=del (P a j d)
  let t:=del (U a j d)
  let h:=del (H a j d)
  have payP : j*j≤∑ i,s i:=cp.trans (dropOne size _ pp ell)
  have payU : need≤∑ i,t i:=cu.trans (dropOne size _ uu ell)
  have payH : j*j+need≤∑ i,h i:=ch.trans (dropOne size _ hh ell)
  have ok (i) : s i≤h i ∧ t i≤h i ∧ h i≤s i+t i := by
    unfold s t h del
    split
    · omega
    unfold H P U
    omega
  obtain ⟨p,u,left,right,bounds⟩:=allocate s t h (fun i=>(ok i).1) (fun i=>(ok i).2.1)
    (fun i=>(ok i).2.2) payP payU payH
  have zero:=bounds ell
  simp only [s,t,h,del,if_pos rfl] at zero
  refine ⟨p,u,by omega,by omega,left,?_,?_⟩
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left j (bound ell).2.1)) right
  intro i ne
  obtain ⟨l,r,z⟩:=bounds i
  simp only [s,t,h,del,if_neg ne] at l r z
  have smallV : p i+u i ≤ V a j d (q i):=z.le.trans (min_le_left _ _)
  have p1 : p i≤min (q i) j:=l.trans (min_le_right _ _)
  have u1 : u i≤ a-(j+1):=r.trans (min_le_right _ _)
  have lowQ:=(bound i).2
  have lowE:=(bound ell).2.1
  have mul:=Nat.mul_le_mul_left (j+1-q i) (show q ell-1≤d-1 by omega)
  unfold V at smallV
  omega

#print axioms ratios
end RectangularH3.Bank29
