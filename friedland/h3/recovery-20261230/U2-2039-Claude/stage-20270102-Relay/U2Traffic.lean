import U2LowTests
namespace RectangularH3.U2Jan.Relay.Plan
open Compact Finset
noncomputable section
set_option maxHeartbeats 9500000
set_option maxRecDepth 30000
set_option Elab.async false
variable {a b : ℕ} (u : Relay.Plan a) (i j : Fin a)
theorem reciprocal (lo : 5≤a) (hi : a≤8) :
    ∀ x y : Fin a, arc x y → arc y x → y=A x ∨ y=B x := by
  interval_cases a <;> decide +kernel

def flux := if j=A i then u.v i else u.h i-u.v i
def arrivals := (u.internal {i,j}).filter fun h => h.1=i

theorem load (ij : j=A i ∨ j=B i) : (u.arrivals i j).card ≤ u.flux i j := by
  obtain ⟨_,_,d,_,e,f,_⟩ := u.distinct i
  have details (h : u.Link) (m : h∈u.arrivals i j) : h.1=i ∧ u.target h=j := by
    obtain ⟨hit,r⟩ := mem_filter.mp m
    have tr := (mem_filter.mp hit).2.2
    exact ⟨r,mem_singleton.mp ((mem_insert.mp tr).resolve_left
      (fun bad => u.no_loop h (bad.trans r.symm)))⟩
  have n : next59 i≠j := fun eq => ij.elim (fun r => d (r.symm.trans eq.symm)) (fun r => e (r.symm.trans eq.symm))
  let W := ({h // h∈u.arrivals i j})
  let idx (h : W) := h.val.2.1.val
  let lower := if j=A i then 0 else u.v i
  have bound (h : W) : lower≤ idx h ∧ idx h<lower+u.flux i j ∧ h.val.2.2=true := by
    rcases h with ⟨⟨l,x,t⟩,m⟩
    obtain ⟨eq,hit⟩ := details _ m
    change l=i at eq
    subst l
    cases t
    · exact (n hit).elim
    change (if x.val<u.v i then A i else B i)=j at hit
    change lower≤x.val ∧ x.val<lower+u.flux i j ∧ true=true
    unfold lower flux
    split at hit
    · subst j;simp;omega
    subst j;simp [f];omega
  let slot : W → Fin (u.flux i j) := fun h => ⟨idx h-lower,by have := bound h;omega⟩
  have inj : Function.Injective slot := by
    rintro ⟨⟨k,x,t⟩,hx⟩ ⟨⟨l,y,s⟩,hy⟩ he
    have k0 : k=i := (details _ hx).1
    have l0 : l=i := (details _ hy).1
    subst k;subst l
    have h1 := bound ⟨⟨i,x,t⟩,hx⟩
    have h2 := bound ⟨⟨i,y,s⟩,hy⟩
    have eq : x.val-lower=y.val-lower := congrArg Fin.val he
    have t0 : t=true := h1.2.2
    have s0 : s=true := h2.2.2
    have x0 : lower≤x.val := h1.1
    have y0 : lower≤y.val := h2.1
    have : x=y := Fin.ext (by omega)
    subst y;subst t;subst s;rfl
  simpa [W] using Fintype.card_le_of_injective slot inj

def PassPairs (b : ℕ) : Prop :=
  ∀ i j : Fin a, arc i j → arc j i → b+u.flux i j+u.flux j i≤u.M i+u.M j

theorem by_flux (v : u.PassPairs b) : ∀ i,u.opposite b i := by
  intro p q pq qp
  have sub : u.internal {p,q} ⊆ u.arrivals p q ∪ u.arrivals q p := by
    intro h hit
    rcases mem_insert.mp (mem_filter.mp hit).2.1 with l|r
    · exact mem_union_left _ (mem_filter.mpr ⟨hit,l⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨by rwa [Finset.pair_comm],mem_singleton.mp r⟩)
  have left := u.load p q (reciprocal u.lo u.hi p q pq qp)
  have right := u.load q p (reciprocal u.lo u.hi q p qp pq)
  have cap := v p q pq qp
  have le := (card_le_card sub).trans (card_union_le _ _)
  omega

#print axioms by_flux
end
end RectangularH3.U2Jan.Relay.Plan
