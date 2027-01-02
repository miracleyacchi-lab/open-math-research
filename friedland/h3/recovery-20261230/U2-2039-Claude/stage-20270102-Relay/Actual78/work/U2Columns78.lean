import U2Strong78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2700000
variable {a b c t n z : ℕ} {T:Table}
variable {U:Fin a → Submodule ℂ (C b)}
namespace Assembly
variable (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n)
    (Y:Matrix (Fin n) (Fin b) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (v:Fin n → ℂ) (i:Fin a)

theorem maximum_at (ha:3≤a) (lg:D.Large) (run:D.Routed u Y E W)
    (ker:LinearMap.ker (Pic E Y i)=U (killedGroup i)) :
    let j:=prev59 i
    let F:=(D.f j).W.map (D.common j (Pic E Y i))
    let G:=(D.f j).W.map (D.special j (Pic E Y i))
    finrank ℂ ↥(F ⊔ G) = min ((site (instanceTable a b t) z i.val)).K (((site (instanceTable a b t) z i.val)).g+(((site (instanceTable a b t) z i.val)).g-kept (instanceTable a b t) z j.val)) := by
  have im:=(run i).1
  let j:=prev59 i
  have kerB:LinearMap.ker (Pic E Y i)=U (Compact.B j):= by
    unfold j
    rw [prev_target ha,ker]
  have bd:=lg (prev59 i)
  rw [(cycle59 ha i).2.1] at bd
  dsimp only
  apply Nat.le_antisymm
  · exact (chart_upper _ _).trans (le_of_eq (congrArg (min ((site (instanceTable a b t) z i.val)).K)
      (congrArg₂ Nat.add im.full im.partialRank)))
  exact bd.trans_eq (chart_sum _ kerB _ _ _ _ _).symm

theorem range_full {l k m:ℕ} {P:Submodule ℂ (C m)} {F:C m →ₗ[ℂ] C k}
    (x:Fin l → ↥P) (h:LinearIndependent ℂ (fun i=>F (x i))) (dim:finrank ℂ ↥(P.map F)=l) :
    span ℂ (Set.range (fun i=>F (x i)))=P.map F := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(x i).property,rfl⟩
  rw [finrank_span_eq_card h,Fintype.card_fin,dim]

theorem columns_max (ha:3≤a) (lg:D.Large) (run:D.Routed u Y E W)
    (ker:LinearMap.ker (Pic E Y i)=U (killedGroup i)) (ok:((site (instanceTable a b t) z i.val)).Ok) (star:((site (instanceTable a b t) z i.val)).f=1) :
    finrank ℂ ↥(span ℂ (Set.range (D.commonCols Y E W i)) ⊔
      span ℂ (Set.range (D.lastCols Y E W i ok))) = min ((site (instanceTable a b t) z i.val)).K (((site (instanceTable a b t) z i.val)).g+((site (instanceTable a b t) z i.val)).b) := by
  obtain ⟨im,ord⟩:=run i
  let j:=prev59 i
  let Q:=Pic E Y i
  have E0:span ℂ (Set.range (D.commonCols Y E W i))=(D.f j).W.map (D.common j Q):=
    range_full (fun l:Fin ((site (instanceTable a b t) z i.val)).g=> W j l) ord.1 im.full
  have E1:span ℂ (Set.range (D.lastCols Y E W i ok))=(D.f j).W.map (D.special j Q):=
    range_full (fun l:Fin ((site (instanceTable a b t) z i.val)).b=> W j (lastIndex ok.extra.le l)) (ord.2.2 ok.extra.le) (im.starRank star)
  rw [E0,E1]
  have d:((site (instanceTable a b t) z i.val)).g-kept (instanceTable a b t) z j.val=((site (instanceTable a b t) z i.val)).b:=im.partialRank.symm.trans (im.starRank star)
  rw [←d]
  exact D.maximum_at u Y E W i ha lg run ker
end Assembly
#print axioms Assembly.maximum_at
#print axioms Assembly.columns_max
end
end RectangularH3.U2Jan.High77
