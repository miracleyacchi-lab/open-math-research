import G29Mixed89SparseData
import G29Block01DataAudit

namespace RectangularH3.External.G29.Mixed89
open RectangularH3.Packet
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev Phys89 := WideBlockIndex classify (4 : Fin 38) 25 47

def ownerKeep (s : Fin 2) (u : Nat) : Prop :=
  if s=0 then 6 ≤ u else u < 6 ∨ 15 ≤ u
instance (s : Fin 2) (u : Nat) : Decidable (ownerKeep s u) := by
  unfold ownerKeep
  split <;> infer_instance

def expandAxis (s : Fin 2) (u : Nat) :=
  if s=0 then u+6 else if u<6 then u else u+9
def compressAxis (s : Fin 2) (u : Nat) :=
  if s=0 then u-6 else if u<6 then u else u-9
def hWidth (s : Fin 2) := if s=0 then 19 else 16
def wWidth (s : Fin 2) := if s=0 then 41 else 38
def firstOffset (s : Fin 2) := if s=0 then 0 else 779
def sideOfAddr (i : Fin 1387) : Fin 2 := if i.val < 779 then 0 else 1
def localAddr (i : Fin 1387) := i.val - firstOffset (sideOfAddr i)
def encode (s : Fin 2) (u v : Nat) :=
  firstOffset s + (compressAxis s u) * wWidth s + compressAxis s v

theorem side_cases (s : Fin 2) : s=0 ∨ s=1 := by
  by_cases h : s.val=0
  · exact Or.inl (Fin.ext h)
  · have := s.isLt
    exact Or.inr (Fin.ext (by omega))

theorem local_bounds (i : Fin 1387) :
    localAddr i < hWidth (sideOfAddr i)*wWidth (sideOfAddr i) := by
  have h := i.isLt
  by_cases h0 : i.val<779 <;>
    simp only [localAddr,sideOfAddr,h0,if_true,if_false,firstOffset,hWidth,wWidth] <;>
    norm_num at * <;> omega

theorem axis_inv {s : Fin 2} {u : Nat} (h : ownerKeep s u) :
    expandAxis s (compressAxis s u)=u := by
  rcases side_cases s with hs|hs
  · subst s
    simp only [ownerKeep,if_true] at h
    simp [expandAxis,compressAxis,Nat.sub_add_cancel h]
  · subst s
    have he : (1 : Fin 2) ≠ 0 := by decide
    simp only [ownerKeep,he,if_false] at h
    rcases h with h|h
    · simp [expandAxis,compressAxis,he,h]
    · have hl : ¬u<6 := by omega
      have hc : ¬u-9<6 := by omega
      simp [expandAxis,compressAxis,he,hl,hc,Nat.sub_add_cancel (show 9≤u by omega)]

theorem expand_keep (s : Fin 2) (u : Nat) : ownerKeep s (expandAxis s u) := by
  rcases side_cases s with hs|hs
  · subst s
    simp [ownerKeep,expandAxis]
  · subst s
    have he : (1 : Fin 2) ≠ 0 := by decide
    by_cases hu : u<6
    · simp [ownerKeep,expandAxis,he,hu]
    · simp only [ownerKeep,expandAxis,he,hu,if_false]
      right
      omega

theorem compress_expand (s : Fin 2) (u : Nat) :
    compressAxis s (expandAxis s u)=u := by
  rcases side_cases s with hs|hs
  · subst s
    simp [expandAxis,compressAxis]
  · subst s
    have he : (1 : Fin 2) ≠ 0 := by decide
    by_cases hu : u<6
    · simp [expandAxis,compressAxis,he,hu]
    · have hk : ¬u+9<6 := by omega
      simp [expandAxis,compressAxis,he,hu,hk]

theorem expand_lt (s : Fin 2) (u n : Nat) (h : u < n-(if s=0 then 6 else 9)) :
    expandAxis s u<n := by
  by_cases hs : s=0
  · simp only [expandAxis,hs,if_true] at *
    omega
  · by_cases hu : u<6
    · simp only [expandAxis,hs,hu,if_false,if_true] at *
      omega
    · simp only [expandAxis,hs,hu,if_false] at *
      omega

theorem compress_lt {s : Fin 2} {u n : Nat}
    (hN : 15≤n) (hn : u<n) (hk : ownerKeep s u) :
    compressAxis s u < n-(if s=0 then 6 else 9) := by
  rcases side_cases s with hs|hs
  · subst s
    simp only [ownerKeep,if_true] at hk
    simp only [compressAxis,if_true]
    omega
  · subst s
    have he : (1 : Fin 2) ≠ 0 := by decide
    simp only [ownerKeep,compressAxis,he,if_false] at *
    split
    · omega
    · omega

theorem phys_x_bound (i : Fin 1387) :
    expandAxis (sideOfAddr i) (localAddr i / wWidth (sideOfAddr i)) < 25 := by
  apply expand_lt
  have h := local_bounds i
  rcases side_cases (sideOfAddr i) with hs|hs
  · rw [hs] at h ⊢
    norm_num [hWidth,wWidth] at *
    omega
  · rw [hs] at h ⊢
    norm_num [hWidth,wWidth] at *
    omega

theorem phys_y_bound (i : Fin 1387) :
    expandAxis (sideOfAddr i) (localAddr i % wWidth (sideOfAddr i)) < 47 := by
  apply expand_lt
  rcases side_cases (sideOfAddr i) with hs|hs
  · rw [hs]
    norm_num [wWidth]
    exact Nat.mod_lt _ (by decide)
  · rw [hs]
    norm_num [wWidth]
    exact Nat.mod_lt _ (by decide)

theorem classifier_sideAxis (s : Fin 2) : classify (sideAxis s) = 4 := by
  apply Fin.ext
  change (s.val+8)/2=4
  have := s.isLt
  omega

def toPhys (i : Fin 1387) : Phys89 :=
  (⟨expandAxis (sideOfAddr i) (localAddr i / wWidth (sideOfAddr i)),phys_x_bound i⟩,
   ⟨expandAxis (sideOfAddr i) (localAddr i % wWidth (sideOfAddr i)),phys_y_bound i⟩,
   ⟨sideAxis (sideOfAddr i),classifier_sideAxis _⟩)

theorem toPhys_keep (i : Fin 1387) : ownerKeep (sideOfAddr i) (toPhys i).1.val ∧
    ownerKeep (sideOfAddr i) (toPhys i).2.1.val := ⟨expand_keep _ _,expand_keep _ _⟩

theorem encode_lt {s : Fin 2} {u v : Nat} (hu : u<25) (hv : v<47)
    (hKu : ownerKeep s u) (hKv : ownerKeep s v) : encode s u v < 1387 := by
  have h1 := compress_lt (by decide : 15≤25) hu hKu
  have h2 := compress_lt (by decide : 15≤47) hv hKv
  rcases side_cases s with hs|hs
  · subst s
    norm_num [encode,firstOffset,wWidth] at *
    omega
  · subst s
    norm_num [encode,firstOffset,wWidth] at *
    omega

def encoded (s : Fin 2) (u v : Nat) : Fin 1387 := Fin.ofNat 1387 (encode s u v)

theorem encoded_read {s : Fin 2} {u v : Nat} (hu : u<25) (hv : v<47)
    (hKu : ownerKeep s u) (hKv : ownerKeep s v) :
    (encoded s u v).val=encode s u v :=
  Nat.mod_eq_of_lt (encode_lt hu hv hKu hKv)

theorem encodedSide {s : Fin 2} {u v : Nat} (hu : u<25) (hv : v<47)
    (hKu : ownerKeep s u) (hKv : ownerKeep s v) :
    sideOfAddr (encoded s u v)=s := by
  have h1 := compress_lt (by decide : 15≤25) hu hKu
  have h2 := compress_lt (by decide : 15≤47) hv hKv
  unfold sideOfAddr
  rw [encoded_read hu hv hKu hKv]
  rcases side_cases s with hs|hs
  · subst s
    norm_num [encode,firstOffset,wWidth] at *
    omega
  · subst s
    norm_num [encode,firstOffset,wWidth] at *
    omega

theorem toPhys_encoded {s : Fin 2} {u v : Nat} (hu : u<25) (hv : v<47)
    (hKu : ownerKeep s u) (hKv : ownerKeep s v) :
    toPhys (encoded s u v) = (⟨u,hu⟩,⟨v,hv⟩,⟨sideAxis s,classifier_sideAxis s⟩) := by
  have hLoc : localAddr (encoded s u v) =
      compressAxis s u*wWidth s+compressAxis s v := by
    rw [localAddr,encoded_read hu hv hKu hKv,encodedSide hu hv hKu hKv,encode]
    omega
  have hc := compress_lt (by decide : 15≤47) hv hKv
  have hd :
      (compressAxis s u*wWidth s+compressAxis s v)/wWidth s=compressAxis s u ∧
      (compressAxis s u*wWidth s+compressAxis s v)%wWidth s=compressAxis s v := by
    rcases side_cases s with hs|hs
    · subst s
      norm_num [wWidth] at *
      omega
    · subst s
      norm_num [wWidth] at *
      omega
  apply Prod.ext
  · apply Fin.ext
    change expandAxis (sideOfAddr (encoded s u v)) _ = u
    rw [encodedSide hu hv hKu hKv,hLoc,hd.1,axis_inv hKu]
  · apply Prod.ext
    · apply Fin.ext
      change expandAxis (sideOfAddr (encoded s u v)) _ = v
      rw [encodedSide hu hv hKu hKv,hLoc,hd.2,axis_inv hKv]
    · apply Subtype.ext
      change sideAxis (sideOfAddr (encoded s u v))=sideAxis s
      rw [encodedSide hu hv hKu hKv]

theorem encoded_toPhys (i : Fin 1387) :
    encoded (sideOfAddr i) (toPhys i).1.val (toPhys i).2.1.val=i := by
  apply Fin.ext
  rw [encoded_read (toPhys i).1.isLt (toPhys i).2.1.isLt (toPhys_keep i).1 (toPhys_keep i).2]
  change encode (sideOfAddr i)
      (expandAxis (sideOfAddr i) (localAddr i/wWidth (sideOfAddr i)))
      (expandAxis (sideOfAddr i) (localAddr i%wWidth (sideOfAddr i))) = i.val
  unfold encode
  rw [compress_expand,compress_expand]
  have hi := i.isLt
  by_cases h : i.val<779
  · simp only [localAddr,sideOfAddr,h,if_true,firstOffset,wWidth,Nat.sub_zero,zero_add]
    omega
  · have he : (1 : Fin 2) ≠ 0 := by decide
    simp only [localAddr,sideOfAddr,h,he,if_false,firstOffset,wWidth]
    omega

#print axioms toPhys_encoded
#print axioms encoded_toPhys
end
end RectangularH3.External.G29.Mixed89
