import U2Renewed78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Glue78
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {σ:Type} {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases) (v:Fin n → ℂ)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)

variable (F:Family78 (instanceTable a b t) a b)

namespace Relax
theorem raw_eq (pr:Admissible D F) (s:C (site (instanceTable a b t) z i.val).P) :
    raw D u Y E W i h hp F s=setSpeed ((renewed D F pr).localData u (place u Y F) E W 0 i h hp) s := by
  let M:=renewed D F pr
  let Q:=Pic E (place u Y F) i
  let J:=Q.comp (F (prev59 i))
  have rr:(fun l=>J (preR D W i l))=repeatCols (site (instanceTable a b t) z i.val) (M.commonCols (place u Y F) E W i):=by
    funext l
    unfold preR repeatCols
    split
    · rw [map_neg];rfl
    rw [map_zero]
  have mm:(fun l=>J (preM D W i h l))=markCols (site (instanceTable a b t) z i.val) (M.lastCols (place u Y F) E W i h):=by
    funext l
    rcases l with y|⟨y,k⟩
    · exact map_zero J
    cases k using Fin.cases with
    | zero => exact map_zero J
    | succ j => exact map_neg J _
  change setSpeed (front (D.S i) hp 0 (D.f i).W (W i) (fun l=>J (preR D W i l))
      (fun l=>J (preM D W i h l))) s=_
  rw [rr,mm]
  rfl

theorem can_cover (pr:Admissible D F) (w:Wins D u Y E W i h hp F) :
    sufficesAt (renewed D F pr) u (place u Y F) E W i h hp := by
  obtain ⟨s,Z,v⟩:=w
  rw [raw_eq D u Y E W i h hp F pr s] at v
  exact ⟨s,Z,v⟩

/-- Each receiver may choose all second vectors anew, even singular ones,
subject only to the indicated linear constraints, and the speeds and third vectors. -/
def Each :=
  ∀ i:Fin a, ∃ (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val) (F:Family78 (instanceTable a b t) a b),
    Addresses u E i hp ∧ Legal D F ∧ Wins D u Y E W i h hp F

theorem glue (one:Each D u Y E W) :
    ∃ (F:Family78 (instanceTable a b t) a b) (pr:Admissible D F), Separate (renewed D F pr) u (place u Y F) E W := by
  choose h hp J adr can w using one
  let L:Option (Fin a) → Family78 (instanceTable a b t) a b :=fun q=>q.elim (original D) J
  have permits (i:Option (Fin a)) :Legal D (L i):=by
    cases i with
    | none => exact legal_original D
    | some j => exact can j
  have ok:=open_inputs D L permits none rfl
  have win (j:Fin a):Often fun x=>Wins D u Y E W j (h j) (hp j) (blend L x):=
    win_open D u Y E W j (h j) (hp j) L (some j) (w j)
  obtain ⟨y,pr,all⟩:=(ok.both (Often.all win)).get
  refine ⟨blend L y,pr,fun i=>⟨h i,hp i,adr i,?_⟩⟩
  exact can_cover D u Y E W i (h i) (hp i) (blend L y) pr (all i)

#print axioms glue
end Relax
end Glue78
end
end RectangularH3.U2Jan.High77
