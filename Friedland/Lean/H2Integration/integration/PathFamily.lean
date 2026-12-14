import PathSizes
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix PathDimensions Module LinearMap
noncomputable section
set_option maxHeartbeats 2400000

def longS (low : Bool) (t : ℕ) := if low then t-1 else t+1
def shortS (low : Bool) (t : ℕ) := if low then t-1 else t
def donor (n h k t : ℕ) :=
  (replicateMap (Fin n × Fin h) (pair t (t+1)).mulVecLin).prodMap
    (replicateMap (Fin n × Fin k) (pair t (t+1)).mulVecLin)
def receivers (n h w d a b t : ℕ) :=
  ((replicateMap (Fin w × Fin h) (pair (a+2) a).mulVecLin).prodMap
    (replicateMap (Fin n × Fin h) (pair (b+1) b).mulVecLin)).prodMap
    (replicateMap (Fin d) (pair (t+1) t).mulVecLin)
/-- The two balanced subfamilies have different lengths in LOW. -/
def balanced (low : Bool) (n h k w e t : ℕ) :=
  let u := if low then t else t+1
  let v := if low then t+1 else t
  (replicateMap (Fin n × Fin e) (pair u u).mulVecLin).prodMap
    (replicateMap (Fin w × Fin (h+k)) (pair v v).mulVecLin)

def family (low : Bool) (n h k w e t : ℕ) :=
  ((donor n h k t).prodMap
    (receivers n h w (e*w) (shortS low t) (longS low t) t)).prodMap
    (balanced low n h k w e t)

theorem donor_counts (n h k t : ℕ) :
    Counts (donor n h k t) ((h+k)*n) 0 := by
  have x : Counts (pair t (t+1)).mulVecLin 1 0 := by
    simpa using pair_counts t (t+1)
  have z := (x.many (Fin n × Fin h)).join (x.many (Fin n × Fin k))
  simp only [Fintype.card_prod,Fintype.card_fin,mul_one,mul_zero,add_zero] at z
  rw [show (h+k)*n=n*h+n*k by ring]
  exact z

theorem receiver_counts (n h w d a b t : ℕ) :
    Counts (receivers n h w d a b t) 0 (h*n+2*h*w+d) := by
  have one (s : ℕ) : Counts (pair (s+1) s).mulVecLin 0 1 := by
    simpa using pair_counts (s+1) s
  have two : Counts (pair (a+2) a).mulVecLin 0 2 := by
    simpa using pair_counts (a+2) a
  have z := ((two.many (Fin w × Fin h)).join ((one b).many (Fin n × Fin h))).join
    ((one t).many (Fin d))
  simp only [Fintype.card_prod,Fintype.card_fin,mul_one,mul_zero,add_zero] at z
  rw [show h*n+2*h*w+d=w*h*2+n*h+d by ring]
  exact z

theorem balanced_counts (low : Bool) (n h k w e t : ℕ) :
    Counts (balanced low n h k w e t) 0 0 := by
  have sq (s : ℕ) : Counts (pair s s).mulVecLin 0 0 := by simpa using pair_counts s s
  have z := ((sq (if low then t else t+1)).many (Fin n × Fin e)).join
    ((sq (if low then t+1 else t)).many (Fin w × Fin (h+k)))
  simp only [mul_zero,add_zero] at z
  exact z

theorem family_counts (low : Bool) (n h k w e t : ℕ) :
    Counts (family low n h k w e t) ((h+k)*n) (h*n+2*h*w+e*w) := by
  have z := ((donor_counts n h k t).join
    (receiver_counts n h w (e*w) (shortS low t) (longS low t) t)).join
      (balanced_counts low n h k w e t)
  simp only [zero_add,add_zero] at z
  exact z
#print axioms family_counts
end
end ResearchVerification.Friedland.RectH2.Chain
