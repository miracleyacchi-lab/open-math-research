import M3FiniteCheck0534
namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat
open EarlyTransport46

def flatCheap0615 (x0 x1 x2 x3 x4 x5 x6 : ℕ) : Bool :=
  let M0 := 8-(x1+x3+x5)
  let M1 := 8-(x2+x4+x6)
  let M2 := 8-(x3+x5+x0)
  let M3 := 8-(x4+x6+x1)
  let M4 := 8-(x5+x0+x2)
  let M5 := 8-(x6+x1+x3)
  let M6 := 8-(x0+x2+x4)
  let N0 := (7-M0)*(17-(M0+M6))-(29-M0-M6)
  let N1 := (7-M1)*(17-(M1+M0))-(29-M1-M0)
  let N2 := (7-M2)*(17-(M2+M1))-(29-M2-M1)
  let N3 := (7-M3)*(17-(M3+M2))-(29-M3-M2)
  let N4 := (7-M4)*(17-(M4+M3))-(29-M4-M3)
  let N5 := (7-M5)*(17-(M5+M4))-(29-M5-M4)
  let N6 := (7-M6)*(17-(M6+M5))-(29-M6-M5)
  decide (M0≤7 ∧ M1≤7 ∧ M2≤7 ∧ M3≤7 ∧ M4≤7 ∧ M5≤7 ∧ M6≤7 ∧
    (0<M0 → x0+1≤M0) ∧ (0<M1 → x1+1≤M1) ∧ (0<M2 → x2+1≤M2) ∧ (0<M3 → x3+1≤M3) ∧ (0<M4 → x4+1≤M4) ∧ (0<M5 → x5+1≤M5) ∧ (0<M6 → x6+1≤M6) ∧
    N0+N1+N2+N3+N4+N5+N6≤x0*M0+x1*M1+x2*M2+x3*M3+x4*M4+x5*M5+x6*M6)

theorem flatCheap_sound0615 (w : Fin 7→ℕ) (h : ownerValid w) :
    flatCheap0615 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)=true := by
  obtain ⟨hM,_,_,hedge,htotal⟩:=h
  have hp (i : Fin 7) : 0<owner w i → w i+1≤owner w i := by
    intro hi
    obtain ⟨g,hg⟩:=hedge i hi
    exact hg.2.2.2
  simp only [Fin.sum_univ_succ] at htotal
  unfold flatCheap0615
  apply decide_eq_true
  refine ⟨hM 0,hM 1,hM 2,hM 3,hM 4,hM 5,hM 6,hp 0,hp 1,hp 2,hp 3,hp 4,hp 5,hp 6,?_⟩
  change need (owner w) 0 + need (owner w) 1 + need (owner w) 2 + need (owner w) 3 + need (owner w) 4 + need (owner w) 5 + need (owner w) 6≤w 0*owner w 0 + w 1*owner w 1 + w 2*owner w 2 + w 3*owner w 3 + w 4*owner w 4 + w 5*owner w 5 + w 6*owner w 6
  change need (owner w) 0+(need (owner w) 1+(need (owner w) 2+(need (owner w) 3+(need (owner w) 4+(need (owner w) 5+(need (owner w) 6))))))≤w 0*owner w 0+(w 1*owner w 1+(w 2*owner w 2+(w 3*owner w 3+(w 4*owner w 4+(w 5*owner w 5+(w 6*owner w 6)))))) at htotal
  omega

def words0615 (mx : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0,total => if total=0 then [[]] else []
  | n+1,total => (List.range (min mx total+1)).flatMap
       fun x => (words0615 mx n (total-x)).map (fun l=>x::l)

theorem words_complete0615 (mx : ℕ) (l : List ℕ) (h : ∀ x∈l,x≤mx) :
    l ∈ words0615 mx l.length l.sum := by
  induction l with
  | nil => simp [words0615]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self)
    have hxs : ∀ y∈xs,y≤mx := fun y hy=>h y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons,List.sum_cons,words0615,List.mem_flatMap]
    refine ⟨x,?_,?_⟩
    · simp only [List.mem_range]
      omega
    · rw [Nat.add_sub_cancel_left]
      exact List.mem_map.mpr ⟨xs,ih hxs,rfl⟩

def ownerWord0615 (l : List ℕ) : Bool :=
  flatCheap0615 (l[0]?.getD 0) (l[1]?.getD 0) (l[2]?.getD 0) (l[3]?.getD 0)
    (l[4]?.getD 0) (l[5]?.getD 0) (l[6]?.getD 0)

def candidates0615 : List (List ℕ) := [
  [2,0,0,1,2,2,2],
  [2,0,0,2,2,1,2],
  [2,0,1,2,1,1,2],
  [2,1,0,0,2,2,2],
  [2,1,0,1,1,2,2],
  [2,1,0,1,2,1,2],
  [2,1,0,1,2,2,1],
  [2,1,0,2,2,1,1],
  [2,1,1,0,1,2,2],
  [2,1,1,1,1,1,2],
  [2,1,1,1,2,1,1],
  [2,1,1,2,1,0,2],
  [2,1,1,2,1,1,1],
  [2,1,1,2,2,0,1],
  [2,1,2,1,0,1,2],
  [2,1,2,2,0,0,2],
  [2,1,2,2,1,0,1],
  [2,2,0,0,1,2,2],
  [2,2,0,0,2,2,1],
  [2,2,0,1,2,1,1],
  [2,2,1,0,0,2,2],
  [2,2,1,0,1,1,2],
  [2,2,1,0,1,2,1],
  [2,2,1,1,0,1,2],
  [2,2,1,1,1,1,1],
  [2,2,1,1,2,1,0],
  [2,2,1,2,1,0,1],
  [2,2,1,2,2,0,0],
  [2,2,2,0,0,1,2],
  [2,2,2,1,0,0,2],
  [2,2,2,1,0,1,1],
  [2,2,2,1,1,0,1],
  [2,2,2,2,0,0,1],
  [2,2,2,2,1,0,0],
  [3,2,1,1,1,0,1]]

def classified0615 (m : ℕ) : Bool :=
  (words0615 m 6 (9-m)).all fun xs=>
      !ownerWord0615 (m::xs) || candidates0615.contains (m::xs)

#print axioms flatCheap_sound0615
#print axioms words_complete0615
end RectangularH3.Backwards107.M3Check0534
