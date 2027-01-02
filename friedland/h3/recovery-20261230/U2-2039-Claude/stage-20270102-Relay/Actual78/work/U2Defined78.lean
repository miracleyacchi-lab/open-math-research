import U2Extras78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2500000
variable {a b c t n z : ℕ} {T:Table}

variable {U:Fin a → Submodule ℂ (C b)}
namespace Assembly
variable (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n)
    (Y:Matrix (Fin n) (Fin b) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (v:Fin n → ℂ) (i:Fin a)

#check D
#check W
#check D.common (prev59 i) (Pic E Y i)
#check W (prev59 i)
def commonCols : Fin ((site (instanceTable a b t) z i.val)).g → C ((site (instanceTable a b t) z i.val)).K :=
  fun l=>D.common (prev59 i) (Pic E Y i) (W (prev59 i) l)
#check commonCols
def lastCols (h:((site (instanceTable a b t) z i.val)).Ok) : Fin ((site (instanceTable a b t) z i.val)).b → C ((site (instanceTable a b t) z i.val)).K :=
  fun l=>D.special (prev59 i) (Pic E Y i) (W (prev59 i) (lastIndex h.extra.le l))

def localData (h:((site (instanceTable a b t) z i.val)).Ok) (hp:((site (instanceTable a b t) z i.val)).P≤((instanceTable a b t)).M i.val) : Local ℂ (site (instanceTable a b t) z i.val) :=
  front (D.S i) hp (readGroup u v i) (D.f i).W (W i)
    (repeatCols (site (instanceTable a b t) z i.val) (D.commonCols Y E W i)) (markCols (site (instanceTable a b t) z i.val) (D.lastCols Y E W i h))

theorem connected (run:D.Routed u Y E W) (h:((site (instanceTable a b t) z i.val)).Ok) (hp:((site (instanceTable a b t) z i.val)).P≤((instanceTable a b t)).M i.val) :
    links h (D.localData u Y E W v i h hp) (D.commonCols Y E W i) (D.lastCols Y E W i h) := by
  have good:=(run i).2
  exact give_links h _ _ _ good.1 (good.2.2 h.extra.le) rfl rfl

theorem omission (run:D.Routed u Y E W) (ha:3≤a)
    (h:((site (instanceTable a b t) z i.val)).Ok) (e:((site (instanceTable a b t) z i.val)).e=1) (j:Fin ((site (instanceTable a b t) z i.val)).d) :
    (Sum.inr (⟨((site (instanceTable a b t) z i.val)).p,by unfold Site.P;omega⟩,j):Main ((site (instanceTable a b t) z i.val)).P ((site (instanceTable a b t) z i.val)).d)∉((site (instanceTable a b t) z i.val)).omitAt h →
       (W i j).val∈(D.f i).E := by
  have ord:=(run (next59 i)).2
  rw [(cycle59 ha i).1] at ord
  rw [truncation h e]
  exact fun x=>ord.2.1 _ (Nat.lt_of_not_le x) e

theorem active (h:((site (instanceTable a b t) z i.val)).Ok) (hp:((site (instanceTable a b t) z i.val)).P≤((instanceTable a b t)).M i.val)
    {ι:Type} {m:ℕ} (J:Points (site (instanceTable a b t) z i.val) ι m → C ((site (instanceTable a b t) z i.val)).K) (Z:Points (site (instanceTable a b t) z i.val) ι m → C ((site (instanceTable a b t) z i.val)).l) :
    Ranked h (D.localData u Y E W v i h hp) J Z ↔
    fills h (D.localData u Y E W v i h hp) J Z :=
  front_iff _ _ _ _ _ _ _ _ (D.sites i).1 (D.f i).support _ _

end Assembly
#print axioms Assembly.connected
#print axioms Assembly.omission
#print axioms Assembly.active
end
end RectangularH3.U2Jan.High77
