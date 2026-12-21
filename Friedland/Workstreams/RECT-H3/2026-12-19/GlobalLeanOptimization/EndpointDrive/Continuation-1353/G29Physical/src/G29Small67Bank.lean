import G29Small67FullLift
import G29TwoBankReadback
import G29KrylovModularBridge
import G29PartialPeeling

namespace RectangularH3.External.G29.Small67
open Matrix RectangularH3.SparsePeeling
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 16000

def ordRow (s : Fin 2) (i : Fin 1103) : Fin 2208 := ⟨1103*s.val+i.val,by
  have := s.isLt
  have := i.isLt
  omega⟩
def sharedRow (b : Fin 2) : Fin 2208 := ⟨2206+b.val,by have := b.isLt; omega⟩

def physPair : Fin 2 × Fin 1104 ≃ Fin 2208 := finProdFinEquiv

def leadingCol (s : Fin 2) (i : Fin 1103) : Fin 2208 := physPair (s,i.castSucc)

def bank01Int (s : Fin 2) : Matrix (Fin 1103) (Fin 1103) ℤ :=
  projected01Int.transpose.submatrix (ordRow s) (leadingCol s)

def bank01Mod (s : Fin 2) : Matrix (Fin 1103) (Fin 1103) (ZMod 1009) :=
  (bank01Int s).map (Int.castRingHom _)

def bankWide01Mod (s : Fin 2) : Matrix (Fin 1103) (Fin 1104) (ZMod 1009) :=
  (projected01Int.transpose.submatrix (ordRow s) (fun i => physPair (s,i))).map (Int.castRingHom _)

def projectedBank01Mod : Matrix (Fin 2 × Fin 1104) (Fin 2208) (ZMod 1009) :=
  ((projected01Int.submatrix physPair id)).map (Int.castRingHom _)

def bankCandidate (s : Fin 2) (j : Fin 2208) (a b : Fin 4) : Option (Fin 1104) :=
  let x := (factor xTape (lLabel j) a).1
  let y := (factor yTape (rLabel j) b).1
  if x<25 ∧ y<47 ∧ ownerKeep s x ∧ ownerKeep s y then
    some (Fin.ofNat 1104 (46*compressAxis s x+compressAxis s y))
  else none

def bankCandidates (s : Fin 2) (j : Fin 2208) : List (Fin 1104) :=
  (List.finRange 4).flatMap fun a =>
    (List.finRange 4).filterMap fun b => bankCandidate s j a b

theorem addr_physPair (s : Fin 2) (i : Fin 1104) :
    sideOfAddr (physPair (s,i))=s ∧ localAddr (physPair (s,i))=i.val := by
  have hi := i.isLt
  have h : (physPair (s,i)).val = s.val*1104+i.val := by
    change i.val+1104*s.val=s.val*1104+i.val
    omega
  rcases side_cases s with hs|hs <;> subst s
  · norm_num [sideOfAddr,localAddr,firstOffset,h,hi]
  · norm_num [localAddr,sideOfAddr,firstOffset,h]

theorem bankCandidate_of_phys {s : Fin 2} {i : Fin 1104} {j : Fin 2208} {a b : Fin 4}
    (hx : (factor xTape (lLabel j) a).1=(toPhys (physPair (s,i))).1.val)
    (hy : (factor yTape (rLabel j) b).1=(toPhys (physPair (s,i))).2.1.val) :
    bankCandidate s j a b = some i := by
  let p := physPair (s,i)
  have hp := addr_physPair s i
  have hk := toPhys_keep p
  change (factor xTape (lLabel j) a).1 = (toPhys p).1.val at hx
  change (factor yTape (rLabel j) b).1 = (toPhys p).2.1.val at hy
  change sideOfAddr p=s ∧ localAddr p=i.val at hp
  rw [hp.1] at hk
  unfold bankCandidate
  dsimp only
  rw [hx,hy,if_pos ⟨(toPhys p).1.isLt,(toPhys p).2.1.isLt,hk.1,hk.2⟩]
  congr 1
  apply Fin.ext
  change (46 * compressAxis s (expandAxis (sideOfAddr p) (localAddr p / 46)) +
      compressAxis s (expandAxis (sideOfAddr p) (localAddr p % 46))) % 1104 = i.val
  rw [hp.1,hp.2,compress_expand,compress_expand]
  have hi := i.isLt
  omega

private theorem slot_of_eval {t : Nat} {j : Fin 608} {u : Nat}
    (h : evalTape t j u ≠ 0) : ∃ a, (factor t j a).1=u := by
  by_contra hn
  have hnone (a : Fin 4) : (factor t j a).1 ≠ u := fun ha => hn ⟨a,ha⟩
  apply h
  unfold evalTape
  have hz : ((List.finRange 4).map fun a => let v := factor t j a;
      if v.1=u then v.2 else (0:ℤ)) = (List.finRange 4).map (fun _ => (0:ℤ)) := by
    apply List.map_congr_left
    intro a _
    exact if_neg (hnone a)
  rw [hz]
  simp

theorem bankCandidates_covers {s : Fin 2} {i : Fin 1104} {j : Fin 2208}
    (h : projected01Int (physPair (s,i)) j ≠ 0) :
    i ∈ bankCandidates s j := by
  change evalTape xTape (lLabel j) (toPhys (physPair (s,i))).1.val *
    (evalTape yTape (rLabel j) (toPhys (physPair (s,i))).2.1.val * _) ≠ 0 at h
  obtain ⟨a,ha⟩ := slot_of_eval (left_ne_zero_of_mul h)
  obtain ⟨b,hb⟩ := slot_of_eval (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  exact List.mem_flatMap.mpr ⟨a,by simp,List.mem_filterMap.mpr
    ⟨b,by simp,bankCandidate_of_phys ha hb⟩⟩

theorem bankCandidates_mod_covers {s : Fin 2} {i : Fin 1104} {j : Fin 2208}
    (h : projectedBank01Mod (s,i) j ≠ 0) : i ∈ bankCandidates s j := by
  apply bankCandidates_covers
  intro hz
  exact h (by simpa [projectedBank01Mod] using congrArg (fun x : ℤ => (x : ZMod 1009)) hz)

private theorem side_on_left : ∀ i : Fin 1103, actives (ordRow 0 i) 1=false := by decide +kernel
private theorem side_on_right : ∀ i : Fin 1103, actives (ordRow 1 i) 0=false := by decide +kernel

theorem bankOffLeft (i : Fin 1103) (q : Fin 1104) :
    projectedBank01Mod (1,q) (ordRow 0 i) = 0 := by
  have h := (addr_physPair 1 q).1
  have hz : projected01Int (physPair (1,q)) (ordRow 0 i)=0 := by
    unfold projected01Int
    simp [h,side_on_left]
  simp [projectedBank01Mod,hz]

theorem bankOffRight (i : Fin 1103) (q : Fin 1104) :
    projectedBank01Mod (0,q) (ordRow 1 i) = 0 := by
  have h := (addr_physPair 0 q).1
  have hz : projected01Int (physPair (0,q)) (ordRow 1 i)=0 := by
    unfold projected01Int
    simp [h,side_on_right]
  simp [projectedBank01Mod,hz]

#print axioms bankCandidates_mod_covers
#print axioms bankOffLeft
#print axioms bankOffRight
end
end RectangularH3.External.G29.Small67
