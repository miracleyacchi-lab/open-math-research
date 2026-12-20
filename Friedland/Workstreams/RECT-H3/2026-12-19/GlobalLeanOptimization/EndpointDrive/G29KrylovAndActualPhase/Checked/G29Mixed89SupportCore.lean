import G29Mixed89Address

namespace RectangularH3.External.G29.Mixed89
open RectangularH3.Packet RectangularH3.SparsePeeling Matrix
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

def addressOpt (s : Fin 2) (u v : Nat) : Option (Fin 1387) :=
  if ownerKeep s u ∧ ownerKeep s v then some (encoded s u v) else none

def recipeSupport (j : Fin 1387) : List (Fin 1387) :=
  (List.finRange 2).flatMap fun s =>
    if actives j s then
      (xAxes (lLabel j)).flatMap fun u =>
        (yAxes (rLabel j)).filterMap (addressOpt s u)
    else []

private theorem xAxes_lt {i : Fin 608} {u : Nat} (h : u ∈ xAxes i) : u<25 := by
  unfold xAxes axisList at h
  exact of_decide_eq_true (List.mem_filter.mp h).2
private theorem yAxes_lt {i : Fin 608} {u : Nat} (h : u ∈ yAxes i) : u<47 := by
  unfold yAxes axisList at h
  exact of_decide_eq_true (List.mem_filter.mp h).2

theorem recipeSupport_exact (i j : Fin 1387) :
    i∈recipeSupport j ↔ actives j (sideOfAddr i)=true ∧
      (toPhys i).1.val∈xAxes (lLabel j) ∧ (toPhys i).2.1.val∈yAxes (rLabel j) := by
  constructor
  · intro h
    unfold recipeSupport at h
    obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp h
    by_cases ha : actives j s = true
    · rw [if_pos ha] at hs
      obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hs
      obtain ⟨v,hv,he⟩ := List.mem_filterMap.mp h
      unfold addressOpt at he
      split at he
      · rename_i hk
        have he' : encoded s u v=i := Option.some.inj he
        subst i
        rw [encodedSide (xAxes_lt hu) (yAxes_lt hv) hk.1 hk.2,
          toPhys_encoded (xAxes_lt hu) (yAxes_lt hv) hk.1 hk.2]
        exact ⟨ha,hu,hv⟩
      · contradiction
    · rw [if_neg ha] at hs
      simp at hs
  · rintro ⟨ha,hu,hv⟩
    unfold recipeSupport
    refine List.mem_flatMap.mpr ⟨sideOfAddr i,by simp,?_⟩
    rw [if_pos ha]
    refine List.mem_flatMap.mpr ⟨(toPhys i).1.val,hu,?_⟩
    refine List.mem_filterMap.mpr ⟨(toPhys i).2.1.val,hv,?_⟩
    rw [addressOpt,if_pos (toPhys_keep i),encoded_toPhys]

theorem z_axis_read (j : Fin 1387) (s : Fin 2) :
    zWitness j (sideAxis s) = if actives j s then 1 else 0 := by
  rcases side_cases s with h|h
  · subst s
    rfl
  · subst s
    have he : sideAxis 1 ≠ (8 : Fin 75) := by decide
    have he' : sideAxis 1 = (9 : Fin 75) := rfl
    simp only [zWitness,if_neg he,if_pos he']

def projected89 : Matrix (Fin 1387) (Fin 1387) ℂ :=
  Matrix.of fun i j => wideBlock classify (4 : Fin 38) pointRows xWitness yWitness (toPhys i) j

theorem projected89_read (i j : Fin 1387) :
    projected89 i j = if i∈recipeSupport j then 1 else 0 := by
  change xWitness (lLabel j) (toPhys i).1 *
    (yWitness (rLabel j) (toPhys i).2.1*zWitness j (sideAxis (sideOfAddr i))) = _
  rw [z_axis_read]
  unfold xWitness yWitness
  simp only [recipeSupport_exact]
  by_cases ha : actives j (sideOfAddr i)=true <;>
    by_cases hu : (toPhys i).1.val ∈ xAxes (lLabel j) <;>
    by_cases hv : (toPhys i).2.1.val ∈ yAxes (rLabel j) <;> simp [ha,hu,hv]

def orderedSupport (i : Fin 1387) : List (Fin 1387) :=
  (recipeSupport (atIndex rowTape i)).map (atIndex colInverseTape)

theorem colBack (j : Fin 1387) : atIndex colInverseTape (colOrder j)=j :=
  check_left_inverse _ _ cols_check j

theorem orderedSupport_exact (i j : Fin 1387) :
    j∈orderedSupport i ↔ colOrder j∈recipeSupport (rowOrder i) := by
  change j ∈ (recipeSupport (rowOrder i)).map (atIndex colInverseTape) ↔ _
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := List.mem_map.mp h
    obtain ⟨v,rfl⟩ := colOrder.surjective k
    rw [colBack] at he
    exact he ▸ hk
  · intro h
    exact List.mem_map.mpr ⟨colOrder j,h,colBack j⟩

def edgeAllowed (i j : Fin 1387) : Bool :=
  if i=j then true else (⟨i,j,1⟩ : Edge 1387).check rowFirst

def checkIndex (i : Fin 1387) : Bool :=
  decide (i∈orderedSupport i) && (orderedSupport i).all (edgeAllowed i)

#print axioms recipeSupport_exact
#print axioms projected89_read
#print axioms orderedSupport_exact
end
end RectangularH3.External.G29.Mixed89
