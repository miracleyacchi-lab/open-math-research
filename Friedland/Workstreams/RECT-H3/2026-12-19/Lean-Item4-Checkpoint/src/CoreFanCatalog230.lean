import SmallWideCoreRoster149
import Mathlib.Data.Fin.VecNotation

/-! The six finite CORE_FANS rows. This module knows only key coverage,
not the rank result of a receipt. Vertex coordinates are (width, excess). -/
namespace RectangularH3.FortyEight.SmallWide

abbrev FanVertex230 := ℕ × ℕ

def fanHeight230 (r : Fin 6) : ℕ := ![4,5,6,7,8,8] r

def fanFirst230 (r : Fin 6) : ℕ := ![9,12,14,17,20,19] r

def fanVertices230 (r : Fin 6) : List FanVertex230 :=
  ![[(1,0),(2,1),(1,1)],[(1,0),(2,1),(1,1)],
    [(1,0),(3,1),(2,1),(1,1)],[(1,0),(3,1),(2,1),(1,1)],
    [(1,0),(3,1),(2,1),(1,1)],[(4,1),(3,1),(2,1),(1,1)]] r

def fanEdges230 : List FanVertex230 → List (FanVertex230 × FanVertex230)
  | a::b::rest => (a,b)::fanEdges230 (b::rest)
  | _ => []

structure FanKey230 where
  p : ℕ
  k : ℕ
  n : ℕ
  H : ℕ
  m : ℕ
  G : ℕ
  self : Bool
deriving DecidableEq, Repr

def fanDim230 (r : Fin 6) (u : FanVertex230) : ℕ :=
  (fanHeight230 r - 1) * u.1 + u.2

def fanKey230 (r : Fin 6) (u v : FanVertex230) (self : Bool) : FanKey230 :=
  ⟨fanFirst230 r, fanHeight230 r + 2, u.1, fanDim230 r u, v.1, fanDim230 r v,self⟩

def fanRowKeys230 (r : Fin 6) : List FanKey230 :=
  ((fanVertices230 r).flatMap fun u => [fanKey230 r u u false, fanKey230 r u u true]) ++
    (fanEdges230 (fanVertices230 r)).flatMap fun (u,v) =>
      [fanKey230 r u v false, fanKey230 r v u false]

def fanCatalog230 : List FanKey230 := (List.finRange 6).flatMap fanRowKeys230

theorem fan_key_total230 :
    fanCatalog230.length = 76 ∧ fanCatalog230.Nodup ∧
      (fanCatalog230.filter (·.self)).length = 22 := by decide +kernel

theorem fan_edge_vertices230 {xs : List FanVertex230} {u v : FanVertex230}
    (he : (u,v) ∈ fanEdges230 xs) : u ∈ xs ∧ v ∈ xs := by
  induction xs with
  | nil => simp [fanEdges230] at he
  | cons a xs ih =>
    cases xs with
    | nil => simp [fanEdges230] at he
    | cons b xs =>
      simp only [fanEdges230,List.mem_cons] at he
      rcases he with he | he
      · cases he
        simp
      · exact ⟨List.mem_cons_of_mem _ (ih he).1, List.mem_cons_of_mem _ (ih he).2⟩

theorem fan_vertex_keys230 {r : Fin 6} {u : FanVertex230}
    (hu : u ∈ fanVertices230 r) (self : Bool) :
    fanKey230 r u u self ∈ fanCatalog230 := by
  apply List.mem_flatMap.mpr
  refine ⟨r,by simp, List.mem_append_left _ ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨u,hu,?_⟩
  cases self <;> simp

theorem fan_edge_keys230 {r : Fin 6} {u v : FanVertex230}
    (he : (u,v) ∈ fanEdges230 (fanVertices230 r)) :
    fanKey230 r u v false ∈ fanCatalog230 ∧ fanKey230 r v u false ∈ fanCatalog230 := by
  constructor <;> apply List.mem_flatMap.mpr <;>
    refine ⟨r,by simp,List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u,v),he,?_⟩)⟩ <;> simp

theorem fan_cert_edge_data230 :
    ∀ r : Fin 6, ∀ e ∈ fanEdges230 (fanVertices230 r),
      e.1.1 * e.2.2 = e.2.1 * e.1.2 + 1 := by
  intro r
  have hs : ∀ t : Fin 6, (fanEdges230 (fanVertices230 t)).all
      (fun e => decide (e.1.1 * e.2.2 = e.2.1 * e.1.2 + 1)) = true := by decide +kernel
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp (hs r) e he)

theorem fan_cert_vertex_data230 :
    ∀ r : Fin 6, ∀ u ∈ fanVertices230 r,
      0 < u.1 ∧ fanDim230 r u ≤ fanFirst230 r * u.1 := by
  intro r
  have hs : ∀ t : Fin 6, (fanVertices230 t).all
      (fun u => decide (0 < u.1 ∧ fanDim230 t u ≤ fanFirst230 t * u.1)) = true := by decide +kernel
  intro u hu
  exact of_decide_eq_true (List.all_eq_true.mp (hs r) u hu)

#print axioms fan_key_total230
#print axioms fan_edge_keys230
#print axioms fan_cert_edge_data230
end RectangularH3.FortyEight.SmallWide
