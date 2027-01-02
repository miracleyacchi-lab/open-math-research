import U2Blend78
import U2Ray78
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

def commonPre (l:Fin (site (instanceTable a b t) z i.val).g) :=
  let j:=prev59 i
  diagonal (weight (D.S j).s (D.S j).x) (W j l).val
def lastPre (l:Fin (site (instanceTable a b t) z i.val).b) :=
  let j:=prev59 i
  diagonal (weight (D.S j).s (D.S j).y) (W j (lastIndex h.extra.le l)).val

def preR (l:Fin ((site (instanceTable a b t) z i.val).d+1)) : C (((instanceTable a b t)).M (prev59 i).val) :=
  if e:l.val<(site (instanceTable a b t) z i.val).g then -commonPre D W i ⟨l.val,e⟩ else 0

def preM : Demand (site (instanceTable a b t) z i.val).q (site (instanceTable a b t) z i.val).f (site (instanceTable a b t) z i.val).b → C (((instanceTable a b t)).M (prev59 i).val) :=
  Sum.elim (fun _=>0) (fun p=>Fin.cases 0 (fun k=> -lastPre D W i h k) p.2)

def raw (s:C (site (instanceTable a b t) z i.val).P) :=
  let Q:=Pic E (place u Y F) i
  let J:=Q.comp (F (prev59 i))
  setSpeed (front (D.S i) hp 0 (D.f i).W (W i)
      (fun l=>J (preR D W i l)) (fun l=>J (preM D W i h l))) s

theorem raw_eq (pr:Works D F) (s:C (site (instanceTable a b t) z i.val).P) :
    raw D u Y E W i h hp F s=setSpeed ((again D F pr).localData u (place u Y F) E W 0 i h hp) s := by
  let M:=again D F pr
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

def Wins :=
  ∃ (s:Fin (site (instanceTable a b t) z i.val).P → ℂ) (Z:AtPoint (instanceTable a b t) a z i.val → C (site (instanceTable a b t) z i.val).l),
    Covers h (raw D u Y E W i h hp F s) (py (place u Y F) E i) Z

theorem can_cover (pr:Works D F) (w:Wins D u Y E W i h hp F) :
    sufficesAt (again D F pr) u (place u Y F) E W i h hp := by
  obtain ⟨s,Z,v⟩:=w
  rw [raw_eq D u Y E W i h hp F pr s] at v
  exact ⟨s,Z,v⟩

#print axioms raw_eq
#print axioms can_cover
end Glue78
end
end RectangularH3.U2Jan.High77
