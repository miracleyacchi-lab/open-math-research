import PairBase39
import PairGlue39


/-!
Simultaneous two-axis extension. The old first and second dimensions
are I⊕J and I⊕H. Their matched I parts need not be all of either axis.
After adding U,V the two cross strips I×V and U×I form one mixed
interpolation problem on I×(U⊕V). For the nonemptiness of that rank
test alone align the two I projections of each owner, and of each new
third arm. No identification is imposed on the old chart. This module
proves nonemptiness on a single unrestricted common parameter space.
-/
namespace RectangularH3.Split26.Pair39.Dual
noncomputable section
open Matrix MvPolynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev Ax (I J U : Type) := (I ⊕ J) ⊕ U
abbrev Nil := Fin 0
abbrev Slots (I J H U V K R C D : Type) :=
  Par (Ax I J U) (Ax I H V) K R Nil Nil (C ⊕ D)
abbrev EdgeCols (I U V K R D : Type) :=
  Col I (U ⊕ V) K Nil Nil R D
abbrev BaseCols (I J H K R C : Type) :=
  Col (I ⊕ J) (I ⊕ H) K R Nil Nil C
abbrev NewCols (I J H U V K R C D : Type) :=
  Col (Ax I J U) (Ax I H V) K R Nil Nil (C ⊕ D)

variable {I J H U V K R C D : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq H]
variable [DecidableEq U] [DecidableEq V] [DecidableEq K]

def edgeRow : Row I (U ⊕ V) K → Row (Ax I J U) (Ax I H V) K
  | (i,.inl u,k) => (.inr u,.inl (.inl i),k)
  | (i,.inr v,k) => (.inl (.inl i),.inr v,k)

def edgeCol : EdgeCols I U V K R D → NewCols I J H U V K R C D
  | .inl (t,_) => Fin.elim0 t
  | .inr (.inl (t,_)) => Fin.elim0 t
  | .inr (.inr (.inl (r,.inl u))) => .inl (r,.inl (.inr u))
  | .inr (.inr (.inl (r,.inr v))) => .inl (r,.inr (.inl (.inr v)))
  | .inr (.inr (.inr (d,k))) => .inr (.inr (.inr (.inr d,k)))

def oldSlots : Par (I ⊕ J) (I ⊕ H) K R Nil Nil C ↪ Slots I J H U V K R C D :=
  .sumMap (.prodMap (.sumMap (.refl _) (.sumMap (.refl _) .inl)) .inl)
    (.sumMap (.prodMap (.sumMap (.refl _) (.sumMap (.refl _) .inl)) .inl) (.refl _))

def edge (p : Slots I J H U V K R C D → ℂ) :
    Matrix (Row I (U ⊕ V) K) (EdgeCols I U V K R D) ℂ :=
  (matrix p).submatrix edgeRow edgeCol

def align (q : Par I (U ⊕ V) K Nil Nil R D → ℂ) :
    Slots I J H U V K R C D → ℂ
  | .inl (.inl r,.inl (.inl i)) => x q (.inr (.inl r)) i
  | .inr (.inl (.inl r,.inl (.inl i))) => x q (.inr (.inl r)) i
  | .inl (.inr (.inr (.inr d)),.inl (.inl i)) => x q (.inr (.inr d)) i
  | .inr (.inl (.inr (.inr (.inr d)),.inl (.inl i))) => x q (.inr (.inr d)) i
  | .inl (.inr (.inr (.inr d)),.inr u) => y q (.inr (.inr d)) (.inl u)
  | .inr (.inl (.inr (.inr (.inr d)),.inr v)) => y q (.inr (.inr d)) (.inr v)
  | .inr (.inr (.inl r,k)) => z q (.inr (.inr r)) k
  | _ => 0

theorem aligned (q : Par I (U ⊕ V) K Nil Nil R D → ℂ) :
    edge (align (J:=J) (H:=H) (C:=C) q) = matrix q := by
  ext i j
  rcases j with ⟨t,_⟩|⟨t,_⟩|⟨r,u|v⟩|⟨d,k⟩
  · exact Fin.elim0 t
  · exact Fin.elim0 t
  all_goals rcases i with ⟨i,s|s,k'⟩
  all_goals simp [edge,edgeRow,edgeCol,matrix,x,y,z,align,mul_comm]

variable [Fintype I] [Fintype J] [Fintype H] [Fintype U] [Fintype V] [Fintype K]
variable [Fintype R] [Fintype C] [Fintype D]

omit [Fintype J] [Fintype H] [Fintype C] in
theorem edge_generic (h : Realized I (U ⊕ V) K Nil Nil R D) :
    Contact.Generic (fun p : Slots I J H U V K R C D → ℂ =>
      Function.Surjective (edge p).mulVec) := by
  let Ω := Slots I J H U V K R C D
  let N : Matrix (Row I (U ⊕ V) K) (EdgeCols I U V K R D) (MvPolynomial Ω ℂ) :=
    (Mat (id : Ω → Ω)).submatrix edgeRow edgeCol
  have mapN (p : Ω → ℂ) : N.map (eval p) = edge p := by
    ext i j
    exact congrFun (congrFun (map_eval (id : Ω → Ω) p)
      (edgeRow (J:=J) (H:=H) i)) (edgeCol (J:=J) (H:=H) (C:=C) j)
  have ex : ∃ p : Ω → ℂ, Function.Surjective (N.map (eval p)).mulVec := by
    obtain ⟨q,hq⟩ := h
    refine ⟨align q,?_⟩
    rw [mapN,aligned]
    exact hq
  simpa only [mapN] using Contact.generic_surjective N ex

theorem together (ha : Realized (I ⊕ J) (I ⊕ H) K R Nil Nil C)
    (hb : Realized I (U ⊕ V) K Nil Nil R D) :
    ∃ p : Slots I J H U V K R C D → ℂ,
      At (p ∘ oldSlots) ∧ Function.Surjective (edge p).mulVec := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact ((generic oldSlots ha).and (edge_generic hb)).nonempty

#print axioms aligned
#print axioms edge_generic
#print axioms together
end
end RectangularH3.Split26.Pair39.Dual



/-! Triangular lifting on the actual matrix. Unmatched cells receive a
separate third arm each. Combined-band columns need not vanish on the
old rectangle or those cells. The reverse cross block is the zero one. -/
namespace RectangularH3.Split26.Pair39.Dual
noncomputable section
open Matrix
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev Cap (J H U V : Type) := (J × V) ⊕ ((U × H) ⊕ (U × V))
abbrev Tot (J H U V C D : Type) := (C ⊕ D) ⊕ Cap J H U V
abbrev WholeCols (I J H U V K R C D : Type) :=
  Col (Ax I J U) (Ax I H V) K R Nil Nil (Tot J H U V C D)
abbrev Rest (I J H U V K : Type) := (Cap J H U V × K) ⊕ Row I (U ⊕ V) K

variable {I J H U V K R C D : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq H]
variable [DecidableEq U] [DecidableEq V] [DecidableEq K]

def place : Cap J H U V → Ax I J U × Ax I H V
  | .inl (j,v) => (.inl (.inr j),.inr v)
  | .inr (.inl (u,h)) => (.inr u,.inl (.inr h))
  | .inr (.inr (u,v)) => (.inr u,.inr v)

def rows : Row (I ⊕ J) (I ⊕ H) K ⊕ Rest I J H U V K ≃
    Row (Ax I J U) (Ax I H V) K where
  toFun
    | .inl (i,j,k) => (.inl i,.inl j,k)
    | .inr (.inl (s,k)) => ((place s).1,(place s).2,k)
    | .inr (.inr r) => edgeRow r
  invFun
    | (.inl i,.inl j,k) => .inl (i,j,k)
    | (.inl (.inr j),.inr v,k) => .inr (.inl (.inl (j,v),k))
    | (.inr u,.inl (.inr h),k) => .inr (.inl (.inr (.inl (u,h)),k))
    | (.inr u,.inr v,k) => .inr (.inl (.inr (.inr (u,v)),k))
    | (.inr u,.inl (.inl i),k) => .inr (.inr (i,.inl u,k))
    | (.inl (.inl i),.inr v,k) => .inr (.inr (i,.inr v,k))
  left_inv := by
    rintro (⟨i,j,k⟩|⟨⟨j,v⟩|⟨u,h⟩|⟨u,v⟩,k⟩|⟨i,u|v,k⟩) <;> rfl
  right_inv := by
    rintro ⟨i|u,j|v,k⟩
    · rfl
    · cases i <;> rfl
    · cases j <;> rfl
    · rfl

def padAxis {W T P : Type} [DecidableEq W] [DecidableEq T]
    (f : XLab R Nil (C ⊕ D) → (W ⊕ T) → ℂ) (pos : P → W ⊕ T) :
    XLab R Nil ((C ⊕ D) ⊕ P) → W ⊕ T → ℂ
  | .inr (.inr (.inr s)),i => if i=pos s then 1 else 0
  | .inr (.inr (.inl (.inr d))),i => f (.inr (.inr (.inr d))) i
  | .inr (.inr (.inl (.inl c))),.inl i => f (.inr (.inr (.inl c))) (.inl i)
  | .inl r,.inl i => f (.inl r) (.inl i)
  | _,_ => 0

def pad (p : Slots I J H U V K R C D → ℂ) :
    Par (Ax I J U) (Ax I H V) K R Nil Nil (Tot J H U V C D) → ℂ
  | .inl (r,i) => padAxis (x p) (fun s => (place s).1) r i
  | .inr (.inl (r,j)) => padAxis (y p) (fun s => (place s).2) r j
  | .inr (.inr (r,k)) => z p r k

def coreCol : BaseCols I J H K R C → WholeCols I J H U V K R C D
  | .inl (r,.inl i) => .inl (r,.inl (.inl i))
  | .inl (r,.inr (.inl j)) => .inl (r,.inr (.inl (.inl j)))
  | .inl (r,.inr (.inr k)) => .inl (r,.inr (.inr k))
  | .inr (.inl (t,_)) => Fin.elim0 t
  | .inr (.inr (.inl (t,_))) => Fin.elim0 t
  | .inr (.inr (.inr (c,k))) => .inr (.inr (.inr (.inl (.inl c),k)))

def capCol (s : Cap J H U V × K) : WholeCols I J H U V K R C D :=
  .inr (.inr (.inr (.inr s.1,s.2)))

def stripCol (j : EdgeCols I U V K R D) : WholeCols I J H U V K R C D :=
  subC (.inl : C ⊕ D ↪ Tot J H U V C D) (edgeCol j)

variable (p : Slots I J H U V K R C D → ℂ)

theorem core_eq : (matrix (pad p)).submatrix (fun i => rows (.inl i)) coreCol =
    matrix (p ∘ oldSlots) := by
  ext ⟨i,j,k⟩ u
  rcases u with ⟨r,a|b|l⟩|⟨t,_⟩|⟨t,_⟩|⟨c,l⟩
  · simp [rows,coreCol,matrix,x,y,z,pad,padAxis,oldSlots]
  · simp [rows,coreCol,matrix,x,y,z,pad,padAxis,oldSlots]
  · rfl
  · exact Fin.elim0 t
  · exact Fin.elim0 t
  · rfl

theorem core_zero (i : Rest I J H U V K) (j : BaseCols I J H K R C) :
    matrix (pad p) (rows (.inr i)) (coreCol j)=0 := by
  rcases j with ⟨r,a|b|l⟩|⟨t,_⟩|⟨t,_⟩|⟨c,l⟩
  all_goals try exact Fin.elim0 t
  all_goals rcases i with ⟨⟨x₁,x₂⟩|⟨x₁,x₂⟩|⟨x₁,x₂⟩,k⟩|⟨w,u|v,k⟩
  all_goals simp [rows,edgeRow,place,coreCol,matrix,x,y,z,pad,padAxis]

theorem cap_eq (i : Row (Ax I J U) (Ax I H V) K) (s : Cap J H U V × K) :
    matrix (pad p) i (capCol s) = if i=rows (.inr (.inl s)) then 1 else 0 := by
  rcases i with ⟨i,j,k⟩
  rcases s with ⟨s,l⟩
  simp only [matrix,capCol,x,y,pad,padAxis,rows,Equiv.coe_fn_mk,Prod.mk.injEq]
  split_ifs <;> simp_all

theorem strip_eq : (matrix (pad p)).submatrix edgeRow stripCol = edge p := by
  ext i j
  rcases j with ⟨t,_⟩|⟨t,_⟩|⟨r,u|v⟩|⟨d,k⟩
  · exact Fin.elim0 t
  · exact Fin.elim0 t
  all_goals rcases i with ⟨w,s|s,k'⟩
  all_goals simp [edge,edgeRow,edgeCol,stripCol,subC,matrix,x,y,z,pad,padAxis]

theorem cascade {A B X Y P Q : Type} [Fintype Y] [Fintype P] [Fintype Q]
    (e : A ⊕ B ≃ X) (m : Matrix X Y ℂ) (j : P → Y) (k : Q → Y)
    (l : Function.Surjective (m.submatrix (fun i => e (.inl i)) j).mulVec)
    (h : Function.Surjective (m.submatrix (fun i => e (.inr i)) k).mulVec)
    (off : ∀ i c, m (e (.inr i)) (j c)=0) :
    Function.Surjective m.mulVec := by
  refine supplied e m _ _ l h ?_ ?_
  · intro c
    refine ⟨pick (j c) 1,fun i => at_unit m _ _,?_⟩
    intro i
    rw [at_unit,off]
  · intro c
    exact ⟨pick (k c) 1,fun i => at_unit m _ _⟩

variable [Fintype I] [Fintype J] [Fintype H] [Fintype U] [Fintype V] [Fintype K]
variable [Fintype R] [Fintype C] [Fintype D]

theorem join (ha : Realized (I ⊕ J) (I ⊕ H) K R Nil Nil C)
    (hb : Realized I (U ⊕ V) K Nil Nil R D) :
    Realized (Ax I J U) (Ax I H V) K R Nil Nil (Tot J H U V C D) := by
  obtain ⟨m,hm,hn⟩ := together ha hb
  refine ⟨pad m,?_⟩
  refine cascade rows (matrix (pad m)) coreCol id ?_ ?_ (core_zero m)
  · rw [core_eq]
    exact hm
  · let N := (matrix (pad m)).submatrix (fun i => rows (.inr i)) id
    apply cascade (Equiv.refl (Rest I J H U V K)) N capCol stripCol
    · have hi : N.submatrix Sum.inl capCol = 1 := by
        ext i j
        change matrix (pad m) (rows (.inr (.inl i))) (capCol j) = _
        rw [cap_eq,Matrix.one_apply]
        simp only [Equiv.apply_eq_iff_eq,Sum.inr.injEq,Sum.inl.injEq]
      change Function.Surjective (N.submatrix Sum.inl capCol).mulVec
      rw [hi]
      exact fun y => ⟨y,Matrix.one_mulVec _⟩
    · change Function.Surjective
        ((matrix (pad m)).submatrix edgeRow stripCol).mulVec
      rw [strip_eq]
      exact hn
    · intro i j
      change matrix (pad m) (rows (.inr (.inr i))) (capCol j) = 0
      rw [cap_eq]
      simp

#print axioms core_eq
#print axioms core_zero
#print axioms cap_eq
#print axioms strip_eq
#print axioms cascade
#print axioms join
end
end RectangularH3.Split26.Pair39.Dual

