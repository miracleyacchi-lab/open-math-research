import Joint934
namespace RectangularH3.Join914
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside.Batch MvPolynomial
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 17000000
set_option maxRecDepth 136000
variable {a b c r s v w:ℕ}

structure Shift (a b c r s v w:ℕ) where
  G : Mixed912 a b c r
  D : Atlas s v w c r
  sz : 4≤s
  sk : ∀ d,s≤G.K d
  point : ∀ d i,D.point d i=G.mark ⟨d,Fin.castLE (sk d) i⟩
  extra : ∀ h,G.origin (D.hub h)=D.base ⟨.inl h,(1:Fin 2)⟩ ∧ G.index (D.hub h)=s
  same : ∀ h k,G.single (D.base ⟨.inr h,k⟩)
  other : ∀ h k,¬G.single (D.base ⟨.inl h,k⟩)
  next : ∀ q,G.single q → G.single (G.mate q)
  buddy:Fin v→Fin v
  paired : ∀ q,G.paired q=1 → G.single q ∨ ∃ m,q=D.base ⟨.inl m,(0:Fin 2)⟩
  mates : ∀ m,G.mate (D.base ⟨.inl m,(0:Fin 2)⟩)=D.base ⟨.inl (buddy m),(0:Fin 2)⟩
  plain : ∀ d (i:Fin s) x,D.z d i=some x → i.val=1 → G.paired (G.rt d 1)=1 → d≠G.tag (G.rt d 1)
  dummy : ∀ d j,s≤j → j<G.K d → ¬G.single (G.rt d j)
  trace : ∀ d i x,D.z d i=some x → G.rt d i.val=D.base ⟨x,start x⟩

namespace Shift
variable (B:Shift a b c r s v w)
def home (h:Fin v):Fin c:=B.D.base ⟨.inl h,(0:Fin 2)⟩
theorem follow (h:Fin v):B.G.mate (B.home h)=B.home (B.buddy h):=B.mates h
theorem injHome:Function.Injective B.home:=by
  intro m l e
  exact Sum.inl.inj (congrArg Sigma.fst (B.D.base.injective e))
theorem back (h:Fin v):B.buddy (B.buddy h)=h:=by
  apply B.injHome
  rw [←B.follow,←B.follow,B.G.invol (B.home h)]
def origin (h:Fin v):Fin c:=B.G.block (B.home h)
def group (q:Fin c) : Fin c ⊕ Fin c :=
  match (B.D.base.symm q).1 with
  | .inl h => .inl (B.origin h)
  | .inr _ => .inr (B.G.block q)
def src (t:Fin r) (q:Fin c) := if B.G.index t<s then B.G.chart.src t q else B.D.project.src t q
def lead (p:PointPair B.G.K) (q:Fin c) :=
  if B.G.index (B.G.chart.chosen p)<s then B.G.chart.lead p q else 0
theorem together (h:Fin v) (k:Fin 2) : B.group (B.D.base ⟨.inl h,k⟩)=.inl (B.origin h) := by
  simp [group]
theorem alone (q:Fin c) (yes:B.G.single q) : B.group q=.inr (B.G.block q) := by
  obtain ⟨⟨h,k⟩,rfl⟩:=B.D.base.surjective q
  cases h with
  | inl i=>exact (B.other i k yes).elim
  | inr i=>simp [group]
theorem connects (p:PointPair B.G.K) (q:Fin c) (h:B.G.chart.reaches p q):
    B.group (B.G.direct p)=B.group q:=by
  have rel:=B.G.support p q h
  rcases h with h|⟨_,e,f⟩
  · exact congrArg B.group h
  change B.G.paired (B.G.direct p)=1 at e
  change B.G.mate (B.G.direct p)=q at f
  rcases B.paired _ e with main|⟨m,z⟩
  · rw [B.alone _ main,B.alone _ (f ▸ B.next _ main),rel]
  change B.G.direct p=B.home m at z
  change B.G.mate (B.G.direct p)=q at f
  rw [z,B.follow] at f
  rw [z,←f] at rel ⊢
  exact (B.together m 0).trans ((congrArg Sum.inl rel).trans (B.together (B.buddy m) 0).symm)

theorem fronts (d:Fin c) (i:Fin s):
    B.G.origin (B.D.point d i)=d ∧ B.G.index (B.D.point d i)=i.val:=by
  rw [B.point]
  constructor
  · simp [Mixed912.origin,fullBase]
  exact congrArg (fun t:Σ d,Fin (B.G.K d)=>t.2.val) (B.G.mark.symm_apply_apply ⟨d,Fin.castLE (B.sk d) i⟩)
theorem cc (t:Fin r) (q:Fin c) :
    constantCoeff (B.src t q)=constantCoeff (B.D.project.src t q):=by
  obtain ⟨p,rfl⟩:=B.D.idx.surjective t
  rcases p with ⟨d,i⟩|h
  · change constantCoeff (B.src (B.D.point d i) q)=_
    rw [src,if_pos (by rw [(B.fronts d i).2];exact i.isLt)]
    have val:B.G.chart.o (B.D.point d i)=d:=(B.fronts d i).1
    simp only [Chart.src,map_add,map_mul,map_pow,constantCoeff_X,zero_pow (B.G.chart.pos _).ne',zero_mul,add_zero,val]
    simp [Atlas.project,Atlas.source,Atlas.ownRay,Atlas.unit]
  change constantCoeff (B.src (B.D.hub h) q)=_
  rw [src,if_neg (by rw [(B.extra h).2];omega)]
  rfl
theorem onSolo (t:Fin r) (q:Fin c) (yes:B.G.single q) :
    constantCoeff (B.src t q)=(if B.G.chart.o t=q then 1 else 0):=by
  obtain ⟨p,rfl⟩:=B.D.idx.surjective t
  rcases p with ⟨d,i⟩|h
  · change constantCoeff (B.src (B.D.point d i) q)=_
    rw [src,if_pos (by rw [(B.fronts d i).2];exact i.isLt)]
    by_cases m:B.G.chart.o (B.D.point d i)=q
    · have h:B.G.chart.o (B.D.idx (Sum.inl (d,i)))=q:=m
      rw [if_pos h];simp only [Chart.src,if_pos m,map_add,map_mul,map_pow,constantCoeff_X,zero_pow (B.G.chart.pos _).ne',zero_mul,add_zero];simp
    have h:B.G.chart.o (B.D.idx (Sum.inl (d,i)))≠q:=m
    rw [if_neg h];simp only [Chart.src,if_neg m,map_add,map_mul,map_pow,constantCoeff_X,zero_pow (B.G.chart.pos _).ne',zero_mul,add_zero];simp
  have val:B.G.chart.o (B.D.hub h)≠q:=by
    change B.G.origin (B.D.hub h)≠q
    rw [(B.extra h).1];intro e;exact B.other _ _ (e.symm ▸ yes)
  have miss : (B.D.base.symm q).1≠Sum.inl h:=by
    obtain ⟨⟨x,k⟩,rfl⟩:=B.D.base.surjective q
    simp only [Equiv.symm_apply_apply]
    rintro rfl
    exact B.other _ _ yes
  change constantCoeff (B.src (B.D.hub h) q)=(if B.G.chart.o (B.D.hub h)=q then 1 else 0)
  rw [B.cc,if_neg val]
  simp [Atlas.hub,Atlas.project,Atlas.source,miss]

theorem own (t:Fin r) (q:Fin c) (h:B.group (B.G.chart.o t)≠B.group q) :
    constantCoeff (B.src t q)=0:=by
  rw [B.cc]
  obtain ⟨p,rfl⟩:=B.D.idx.surjective t
  rcases p with ⟨d,i⟩|h'
  · have val:B.G.chart.o (B.D.point d i)=d:=(B.fronts d i).1
    have neq:d≠q:=fun e=>h (congrArg B.group (val.trans e))
    simp [Atlas.project,Atlas.source,Atlas.ownRay,Atlas.unit,neq]
  have val:B.G.chart.o (B.D.hub h')=B.D.base ⟨.inl h',(1:Fin 2)⟩:=(B.extra h').1
  obtain ⟨⟨x,k⟩,rfl⟩:=B.D.base.surjective q
  have ne:x≠Sum.inl h':=by
    rintro rfl
    apply h
    change B.group (B.G.chart.o (B.D.hub h'))=_
    rw [val]
    simp [group]
  simp [Atlas.project,Atlas.source,ne]

theorem move (t:ℂ) (nt:t≠0) (p:PointPair B.G.K) :
    ∃u:ℂ,∀ q,eval (fun _=>t) (B.lead p q)=u*(eval (fun _=>t) (B.src (B.G.chart.l p) q)-
    eval (fun _=>t) (B.src (B.G.chart.m p) q)):=by
  by_cases h:B.G.index (B.G.chart.chosen p)<s
  · obtain ⟨u,e⟩:=B.G.chart.normalize t nt p
    have hl:=h
    rw [(B.G.ordered p).2.2.1,max_lt_iff] at hl
    refine ⟨u,fun q=>?_⟩
    rw [lead,if_pos h,src,if_pos hl.2,src,if_pos hl.1]
    exact e q
  exact ⟨0,fun q=>by simp [lead,h]⟩
theorem bound (p:PointPair B.G.K) (q:Fin c) (ne:B.group (B.G.direct p)≠B.group q):
    constantCoeff (B.lead p q)=0:=by
  have miss:¬B.G.chart.reaches p q:=fun f=>ne (B.connects p q f)
  have z:=B.G.chart.read p q
  rw [if_neg miss] at z
  unfold lead
  split
  · simpa using z
  exact map_zero _
#print axioms move
#print axioms bound
#print axioms own
end Shift
end
end RectangularH3.Join914
