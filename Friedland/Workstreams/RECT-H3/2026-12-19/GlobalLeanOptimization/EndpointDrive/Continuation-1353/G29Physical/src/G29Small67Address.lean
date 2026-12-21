import G29Small67Literal

namespace RectangularH3.External.G29.Small67
open RectangularH3.Packet
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev Phys01 := WideBlockIndex classify (3 : Fin 38) 25 47

def ownerKeep (s : Fin 2) (u : Nat) : Prop := u ≠ s.val
instance (s : Fin 2) (u : Nat) : Decidable (ownerKeep s u) := by
  unfold ownerKeep
  infer_instance

def expandAxis (s : Fin 2) (u : Nat) := if u<s.val then u else u+1
def compressAxis (s : Fin 2) (u : Nat) := if u<s.val then u else u-1
def wWidth (_ : Fin 2) := 46
def firstOffset (s : Fin 2) := if s=0 then 0 else 1104
def sideOfAddr (i : Fin 2208) : Fin 2 := if i.val < 1104 then 0 else 1
def localAddr (i : Fin 2208) := i.val - firstOffset (sideOfAddr i)
def encode (s : Fin 2) (u v : Nat) :=
  firstOffset s + (compressAxis s u) * wWidth s + compressAxis s v

theorem side_cases (s : Fin 2) : s=0 ∨ s=1 := by
  by_cases h : s.val=0
  · exact Or.inl (Fin.ext h)
  · have := s.isLt
    exact Or.inr (Fin.ext (by omega))

theorem local_bounds (i : Fin 2208) : localAddr i < 1104 := by
  have h := i.isLt
  by_cases h0 : i.val<1104 <;>
    simp only [localAddr,sideOfAddr,h0,if_true,if_false,firstOffset] <;>
    norm_num at * <;> omega

theorem axis_inv {s : Fin 2} {u : Nat} (h : ownerKeep s u) :
    expandAxis s (compressAxis s u)=u := by
  have hs := s.isLt
  unfold ownerKeep at h
  unfold expandAxis compressAxis
  split <;> (try split) <;> omega

theorem expand_keep (s : Fin 2) (u : Nat) : ownerKeep s (expandAxis s u) := by
  unfold ownerKeep expandAxis
  split <;> omega

theorem compress_expand (s : Fin 2) (u : Nat) :
    compressAxis s (expandAxis s u)=u := by
  unfold compressAxis expandAxis
  split <;> (try split) <;> omega

theorem expand_lt (s : Fin 2) (u n : Nat) (h : u < n-1) :
    expandAxis s u<n := by
  unfold expandAxis
  split <;> omega

theorem compress_lt {s : Fin 2} {u n : Nat}
    (hN : 2≤n) (hn : u<n) (_hk : ownerKeep s u) :
    compressAxis s u < n-1 := by
  have hs := s.isLt
  unfold compressAxis ownerKeep at *
  split <;> omega

theorem phys_x_bound (i : Fin 2208) :
    expandAxis (sideOfAddr i) (localAddr i / wWidth (sideOfAddr i)) < 25 := by
  apply expand_lt
  have h := local_bounds i
  unfold wWidth
  omega

theorem phys_y_bound (i : Fin 2208) :
    expandAxis (sideOfAddr i) (localAddr i % wWidth (sideOfAddr i)) < 47 := by
  apply expand_lt
  unfold wWidth
  omega

theorem classifier_sideAxis (s : Fin 2) : classify (sideAxis s) = 3 := by
  apply Fin.ext
  change (s.val+6)/2=3
  have := s.isLt
  omega

def toPhys (i : Fin 2208) : Phys01 :=
  (⟨expandAxis (sideOfAddr i) (localAddr i / wWidth (sideOfAddr i)),phys_x_bound i⟩,
   ⟨expandAxis (sideOfAddr i) (localAddr i % wWidth (sideOfAddr i)),phys_y_bound i⟩,
   ⟨sideAxis (sideOfAddr i),classifier_sideAxis _⟩)

theorem toPhys_keep (i : Fin 2208) : ownerKeep (sideOfAddr i) (toPhys i).1.val ∧
    ownerKeep (sideOfAddr i) (toPhys i).2.1.val := ⟨expand_keep _ _,expand_keep _ _⟩

theorem encode_lt {s : Fin 2} {u v : Nat} (hu : u<25) (hv : v<47)
    (hKu : ownerKeep s u) (hKv : ownerKeep s v) : encode s u v < 2208 := by
  have h1 := compress_lt (by decide : 2≤25) hu hKu
  have h2 := compress_lt (by decide : 2≤47) hv hKv
  rcases side_cases s with hs|hs
  · subst s
    norm_num [encode,firstOffset,wWidth] at *
    omega
  · subst s
    norm_num [encode,firstOffset,wWidth] at *
    omega

def encoded (s : Fin 2) (u v : Nat) : Fin 2208 := Fin.ofNat 2208 (encode s u v)

theorem encoded_read {s : Fin 2} {u v : Nat} (hu : u<25) (hv : v<47)
    (hKu : ownerKeep s u) (hKv : ownerKeep s v) :
    (encoded s u v).val=encode s u v :=
  Nat.mod_eq_of_lt (encode_lt hu hv hKu hKv)

theorem encodedSide {s : Fin 2} {u v : Nat} (hu : u<25) (hv : v<47)
    (hKu : ownerKeep s u) (hKv : ownerKeep s v) :
    sideOfAddr (encoded s u v)=s := by
  have h1 := compress_lt (by decide : 2≤25) hu hKu
  have h2 := compress_lt (by decide : 2≤47) hv hKv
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
  have hc := compress_lt (by decide : 2≤47) hv hKv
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

theorem encoded_toPhys (i : Fin 2208) :
    encoded (sideOfAddr i) (toPhys i).1.val (toPhys i).2.1.val=i := by
  apply Fin.ext
  rw [encoded_read (toPhys i).1.isLt (toPhys i).2.1.isLt (toPhys_keep i).1 (toPhys_keep i).2]
  change encode (sideOfAddr i)
      (expandAxis (sideOfAddr i) (localAddr i/wWidth (sideOfAddr i)))
      (expandAxis (sideOfAddr i) (localAddr i%wWidth (sideOfAddr i))) = i.val
  unfold encode
  rw [compress_expand,compress_expand]
  have hi := i.isLt
  by_cases h : i.val<1104
  · simp only [localAddr,sideOfAddr,h,if_true,firstOffset,wWidth,Nat.sub_zero,zero_add]
    omega
  · have he : (1 : Fin 2) ≠ 0 := by decide
    simp only [localAddr,sideOfAddr,h,he,if_false,firstOffset,wWidth]
    omega

#print axioms toPhys_encoded
#print axioms encoded_toPhys
end
end RectangularH3.External.G29.Small67
