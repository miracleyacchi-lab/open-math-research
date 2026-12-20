import Upper47RawReducedEquations

namespace RectangularH3.External.Upper47

variable {G : Type*} [DecidableEq G]
variable (L : MarkedLayout G) (g h : G)

/-- For each unmarked source label the original code appends all target
second arms, followed by the first arms only on a true self pair. -/
def literalUnmarkedRows : List (ReducedRow L g h) :=
  (List.finRange (L.unmarked g)).flatMap fun l =>
    (List.finRange (L.width h)).map (ReducedRow.unmarkedSecond l) ++
      if e : g = h then
        (List.finRange L.a).map (ReducedRow.unmarkedFirst e l)
      else []

/-- Domain cells and their target first-axis positions, in the original order:
ordinary low cells in lexicographic order, then high cells in the marked column. -/
def literalDomainSites (k : Nat) : List (Cell L g × Fin L.a) :=
  let low := (List.finRange L.a).filter fun i => i.val < k
  let ordinary := (List.finRange (L.width g)).filter fun u =>
    match L.mark g with
    | none => true
    | some (_,j) => u != j
  let regular := low.flatMap fun i => ordinary.map fun u => ((i,u),i)
  let marked := match L.mark g with
    | none => []
    | some (c,j) =>
        ((List.finRange L.a).filter fun i => k ≤ i.val).map fun i => ((i,j),c)
  regular ++ marked

/-- The actual roster excludes arbitrary candidate rows of ReducedRow. A
marked target gets additional first-arm tests only at the matching target
axis, omitting that axis from its first-arm scan. -/
def literalReducedRows (k : Nat) : List (ReducedRow L g h) :=
  literalUnmarkedRows L g h ++
    (literalDomainSites L g k).flatMap fun (u,v) =>
      (List.finRange (L.width h)).map (ReducedRow.domainSecond u v) ++
        match L.mark h with
        | none => []
        | some (c,j) =>
            if v = c then
              ((List.finRange L.a).filter fun i => i != c).map
                (ReducedRow.domainFirst u j)
            else []

def rowCode : ReducedRow L g h → Nat × Nat × Nat × Nat
  | .unmarkedSecond l j => (0,l.val,j.val,0)
  | .unmarkedFirst _ l i => (1,l.val,i.val,0)
  | .domainSecond (i,u) v j => (2,i.val,u.val,v.val * L.width h + j.val)
  | .domainFirst (i,u) j v => (3,i.val,u.val,v.val * L.width h + j.val)

/-- First self-width-one key from the archived 117-key certificate. -/
abbrev selfWidthOne25 : MarkedLayout Unit where
  a := 25
  width _ := 1
  unmarked _ := 24
  mark _ := none

theorem selfWidthOne25_count :
    (literalReducedRows selfWidthOne25 () () 5).length = 629 := by
  have hd : (literalDomainSites selfWidthOne25 () 5).length = 5 := by decide
  simp [literalReducedRows, literalUnmarkedRows, selfWidthOne25]
  rw [hd]

theorem selfWidthOne25_selected :
    [1,27,53,79].map
      (fun i => ((literalReducedRows selfWidthOne25 () () 5)[i]?).map
        (rowCode selfWidthOne25 () ())) =
    [some (1,0,0,0), some (1,1,0,0), some (1,2,0,0), some (1,3,0,0)] := by decide

end RectangularH3.External.Upper47

#print axioms RectangularH3.External.Upper47.selfWidthOne25_count
#print axioms RectangularH3.External.Upper47.selfWidthOne25_selected
