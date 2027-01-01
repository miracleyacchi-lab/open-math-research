import U2Split231
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
open scoped Classical
variable {i j g:Fin a} {s:ℕ}

abbrev Sky (g:Fin a):={i:Fin a//out g i}
abbrev Ord (g:Fin a):={p:u.Point//out g (u.blk p) ∧ u.tag p≠2 ∧ u.runs p≠g}
abbrev Seat (g:Fin a):={p:u.Point//out g (u.blk p) ∧ u.idle g p}

def ord (g:Fin a):u.Ord g↪u.Point:=⟨Subtype.val,Subtype.val_injective⟩
def station (g:Fin a):u.Seat g↪u.Point:=⟨Subtype.val,Subtype.val_injective⟩
def room (g:Fin a) (p:u.Ord g):Finset (u.Seat g):=
  Finset.univ.filter fun x=>u.blk p.val=u.blk x.val ∧ u.tag p.val=u.tag x.val

theorem skyLe (g:Fin a):Fintype.card (Sky g)≤a:=by
  simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective
    (fun x:Sky g=>x.val) Subtype.val_injective)

theorem ordLe (g:Fin a):Fintype.card (u.Ord g)≤Fintype.card u.Point:=
  Fintype.card_le_of_injective (u.ord g) (u.ord g).injective

theorem roomSize (g:Fin a) (p:u.Ord g):
    u.n (u.blk p.val) (u.tag p.val)-3*u.D≤(u.room g p).card:=by
  let i:=u.blk p.val
  let t:=u.tag p.val
  let k:=u.n i t-3*u.D
  have bound (r:Fin k):3*u.D+r.val<u.n i t:=by unfold k at r;omega
  let place:Fin k→u.Point:=fun r=>u.atPos i t ⟨3*u.D+r.val,bound r⟩
  have prop (r:Fin k):out g (u.blk (place r)) ∧ u.idle g (place r):=
    ⟨p.property.1,p.property.2.1,Nat.le_add_right _ _,p.property.2.2⟩
  let f:Fin k→↥(u.room g p):=fun r=>⟨⟨place r,prop r⟩,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,rfl,rfl⟩⟩
  have inj:Function.Injective f:=by
    intro x y e
    have v:3*u.D+x.val=3*u.D+y.val:=congrArg (fun z:↥(u.room g p)=>u.num z.val.val) e
    exact Fin.ext (Nat.add_left_cancel v)
  have z:=Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at z
  exact z

theorem points (w:send i 0=g) (v:send j 1=g):
    Fintype.card u.Point≤u.M g+u.M (prev59 g)+u.n i 0+u.n j 1+
      Fintype.card (Sky g)+Fintype.card (u.Ord g):=by
  let f:(zset193 u.blk next59 g) ⊕ Fin (u.n i 0) ⊕ Fin (u.n j 1) ⊕ Sky g ⊕ u.Ord g→u.Point:=
    Sum.elim (fun x=>x.val) (Sum.elim (u.atPos i 0) (Sum.elim (u.atPos j 1)
      (Sum.elim (fun x=>u.star x.val) (u.ord g))))
  have sur:Function.Surjective f:=by
    rintro ⟨k,t,l⟩
    by_cases h:out g k
    · by_cases ht:t=2
      · subst t
        have y:Subsingleton (Fin (u.n k 2)):=by rw [u.one];infer_instance
        refine ⟨.inr (.inr (.inr (.inl ⟨k,h⟩))),?_⟩
        change u.star k=⟨k,2,l⟩
        exact congrArg (u.atPos k 2) (y.elim (⟨0,by rw [u.one];decide⟩:Fin (u.n k 2)) l)
      by_cases hs:send k t=g
      · have nx:Function.Injective (@next59 a):=Function.LeftInverse.injective (fun i=>u.back i)
        have z:t=0 ∨ t=1:=by omega
        rcases z with rfl|rfl
        · have e:k=i:=nx (nx (show A k=A i from hs.trans w.symm))
          subst k
          exact ⟨.inr (.inl l),rfl⟩
        have e:k=j:=nx (nx (nx (show B k=B j from hs.trans v.symm)))
        subst k
        exact ⟨.inr (.inr (.inl l)),rfl⟩
      exact ⟨.inr (.inr (.inr (.inr ⟨⟨k,t,l⟩,h,ht,hs⟩))),rfl⟩
    have e:k=g ∨ next59 k=g:=by unfold out at h;tauto
    exact ⟨.inl ⟨⟨k,t,l⟩,e⟩,rfl⟩
  have z:=Fintype.card_le_of_surjective f sur
  have h:=u.dropped g
  rw [Nat.card_eq_fintype_card] at h
  simp only [Fintype.card_sum,Fintype.card_fin,h] at z
  omega

#print axioms roomSize
#print axioms points
end Plan
end
end RectangularH3.U2Jan.Split
