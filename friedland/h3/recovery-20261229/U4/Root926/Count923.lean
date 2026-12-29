import Board922
import Share917
namespace RectangularH3.Join914
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside.Batch
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 96000
variable {a b c r s v p:ℕ}
namespace Packet
variable (P:Packet a b c r s v p)
theorem payRow (d:Fin c) (h:Fin v) :
    2*fee (P.board d) (.inl h)=
    ∑ j∈(Finset.range s).filter (fun j=>P.G.rt d j=P.startP h),2*j:=by
  rw [Finset.sum_filter,←Fin.sum_univ_eq_sum_range (fun j=>if P.G.rt d j=P.startP h then 2*j else 0) s]
  unfold fee
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h0:P.G.rt d i.val=P.startP h <;> simp [P.hit_iff,h0]
theorem arcTotal (h:Fin v): Atlas.nArc P.board (.inl h)=2*p:=by
  unfold Atlas.nArc
  rw [arcCount,Finset.mul_sum,←P.fixed (P.startP h) h.isLt]
  simp_rw [P.payRow]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro d _ no
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨l,e⟩:=Finset.mem_filter.mp hj
  have k:=P.G.source d j ((Finset.mem_range.mp l).trans_le (P.sk d))
  rw [e] at k
  exact (no k).elim

theorem pairCount {G:Type} (fr:Mix918.frame a b c r s v p) {Z:Board c s G} {x:G}
    (total:Fintype.card (Arc Z x)=2*p):∃ n,n+(2*s+1)+Fintype.card (Point Z x)=r ∧
      Outside.Count a b s (a+b-2) r (s*(a+b-2)+(a*b-r-s*(a+b-2))) (a*b-r-s*(a+b-2)) n
        (Fintype.card (Arc Z x)) 0 (Fintype.card (Test Z x)+s)
        (Fintype.card (Point Z x)+s):=by
  unfold Mix918.frame at fr
  dsimp only at fr
  obtain ⟨ls,_,_,ha,ab,_,vol,gap,room,all,cap,_⟩:=fr
  have ca:=count Z x
  have ll:a+b-2+2=a+b:=by omega
  rw [show Fintype.card (Test Z x)=Fintype.card (Arc Z x)+Fintype.card (Point Z x)
    from Fintype.card_sum]
  refine ⟨r-(2*s+1)-Fintype.card (Point Z x),by omega,ll,ha,ab,ls,vol,
    rfl,gap,by omega,by omega,by omega,by omega,by omega⟩

theorem pairFull {w:ℕ} (D:Atlas s v w c r) (h:Fin v) (fr:Mix918.frame a b c r s v p)
    (k:Atlas.nArc D.z (.inl h)=2*p):D.full (.inl h) a b:=by
  obtain ⟨n,z,cnt⟩:=pairCount (Z:=D.z) (x:=.inl h) fr k
  obtain ⟨⟨A⟩,⟨B⟩⟩:=Outside.room fr.2.2.2.1 fr.2.2.2.2.1
  have shelf:=fr.2.2.2.2.2.2.2.2.2.2.2
  exact D.pairFull (n:=n) h (Atlas.adaptSize z) A B
    (Atlas.readyFlex (z:=D.z) (g:=.inl h) A B cnt shelf k.le)
theorem full (h:Fin v): P.atlas.full (.inl h) a b:=pairFull P.atlas h P.fr (P.arcTotal h)
end Packet
theorem fromCheck {z y:ℕ} (cert:Mix918.check a b c r s v p z y=true):GridSpan a b c r:=by
  obtain ⟨P⟩:=supply920 cert
  exact P.blend.grid P.full
#print axioms fromCheck
end
end RectangularH3.Join914
