import StarBlocksAssembly0338

namespace RectangularH3.StarBlocks0338
open Matrix
open scoped BigOperators

abbrev B (b n : ℕ) := Fin b ⊕ (Fin n × Fin 2)
abbrev S (r n : ℕ) := Fin r ⊕ (Fin n × Fin 5)
abbrev TIdx (b c n : ℕ) := Fin 5 × B b n × B c n
abbrev AIdx (b c r n : ℕ) := S r n × (Fin 5 ⊕ (B b n ⊕ B c n))
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1≠p.2}
abbrev Tag (n : ℕ) := Unit ⊕ (Fin n ⊕ Pair n)

def tag {b c n : ℕ} (i : TIdx b c n) : Tag n :=
  match i.2.1,i.2.2 with
  | .inl _,.inl _ => .inl ()
  | .inl _,.inr (q,_) => .inr (.inl q)
  | .inr (p,_),.inl _ => .inr (.inl p)
  | .inr (p,_),.inr (q,_) => if h : p=q then .inr (.inl p) else .inr (.inr ⟨(p,q),h⟩)

def level {n : ℕ} : Tag n → ℕ
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

abbrev LocRows (b c : ℕ) :=
  Fin 5 × ((Fin b × Fin 2) ⊕ ((Fin 2 × Fin c) ⊕ (Fin 2 × Fin 2)))
abbrev LocCols (b c r : ℕ) :=
  (Fin r ⊕ Fin 5) × (Fin 5 ⊕ ((Fin b ⊕ Fin 2) ⊕ (Fin c ⊕ Fin 2)))
abbrev CrossRows := Fin 5 × Fin 2 × Fin 2
abbrev CrossCols := (Fin 5 × Fin 2) ⊕ (Fin 5 × Fin 2)

def Rows (b c : ℕ) {n : ℕ} : Tag n → Type
  | .inl _ => TensorIndex 5 b c
  | .inr (.inl _) => LocRows b c
  | .inr (.inr _) => CrossRows

def Cols (b c r : ℕ) {n : ℕ} : Tag n → Type
  | .inl _ => ArmIndex 5 b c r
  | .inr (.inl _) => LocCols b c r
  | .inr (.inr _) => CrossCols

instance (b c n : ℕ) (j : Tag n) : Fintype (Rows b c j) := by
  rcases j with ⟨⟩|j|j
  · exact inferInstanceAs (Fintype (TensorIndex 5 b c))
  · exact inferInstanceAs (Fintype (LocRows b c))
  · exact inferInstanceAs (Fintype CrossRows)

instance (b c r n : ℕ) (j : Tag n) : Fintype (Cols b c r j) := by
  rcases j with ⟨⟩|j|j
  · exact inferInstanceAs (Fintype (ArmIndex 5 b c r))
  · exact inferInstanceAs (Fintype (LocCols b c r))
  · exact inferInstanceAs (Fintype CrossCols)

def blk {b n : ℕ} (i : Fin n) : Fin b ⊕ Fin 2 → B b n
  | .inl j => .inl j
  | .inr j => .inr (i,j)

def row {b c n : ℕ} : (j : Tag n) → Rows b c j → TIdx b c n
  | .inl (), (a,b,c) => (a,.inl b,.inl c)
  | .inr (.inl j), (a,.inl (b,c)) => (a,.inl b,.inr (j,c))
  | .inr (.inl j), (a,.inr (.inl (b,c))) => (a,.inr (j,b),.inl c)
  | .inr (.inl j), (a,.inr (.inr (b,c))) => (a,.inr (j,b),.inr (j,c))
  | .inr (.inr j), (a,b,c) => (a,.inr (j.val.1,b),.inr (j.val.2,c))

def col {b c r n : ℕ} : (j : Tag n) → Cols b c r j → AIdx b c r n
  | .inl (), (t,.inl i) => (.inl t,.inl i)
  | .inl (), (t,.inr (.inl k)) => (.inl t,.inr (.inl (.inl k)))
  | .inl (), (t,.inr (.inr k)) => (.inl t,.inr (.inr (.inl k)))
  | .inr (.inl _), (.inl t,.inl i) => (.inl t,.inl i)
  | .inr (.inl j), (.inl t,.inr (.inl k)) => (.inl t,.inr (.inl (blk j k)))
  | .inr (.inl j), (.inl t,.inr (.inr k)) => (.inl t,.inr (.inr (blk j k)))
  | .inr (.inl j), (.inr t,.inl i) => (.inr (j,t),.inl i)
  | .inr (.inl j), (.inr t,.inr (.inl k)) => (.inr (j,t),.inr (.inl (blk j k)))
  | .inr (.inl j), (.inr t,.inr (.inr k)) => (.inr (j,t),.inr (.inr (blk j k)))
  | .inr (.inr j), .inl (t,k) => (.inr (j.val.1,t),.inr (.inr (.inr (j.val.2,k))))
  | .inr (.inr j), .inr (t,k) => (.inr (j.val.2,t),.inr (.inl (.inr (j.val.1,k))))

theorem row_tag {b c n : ℕ} (j : Tag n) (u : Rows b c j) : tag (row j u)=j := by
  rcases j with ⟨⟩|j|j
  · rcases u with ⟨a,b,c⟩; rfl
  · rcases u with ⟨a,⟨b,c⟩|⟨b,c⟩|⟨b,c⟩⟩ <;> simp [row,tag]
  · rcases u with ⟨a,b,c⟩
    have h := j.property
    simp [row,tag,h]

theorem row_covers {b c n : ℕ} (i : TIdx b c n) (j : Tag n)
    (h : tag i=j) : ∃ u : Rows b c j, row j u=i := by
  rcases i with ⟨a,x|⟨p,x⟩,y|⟨q,y⟩⟩
  · subst j
    exact ⟨(a,x,y),rfl⟩
  · subst j
    exact ⟨(a,.inl (x,y)),rfl⟩
  · subst j
    exact ⟨(a,.inr (.inl (x,y))),rfl⟩
  · by_cases he : p=q
    · subst q
      simp [tag] at h
      subst j
      exact ⟨(a,.inr (.inr (x,y))),rfl⟩
    · simp [tag,he] at h
      subst j
      exact ⟨(a,x,y),rfl⟩

variable {K : Type*} [Semiring K]

structure Marks (b c r n : ℕ) (K : Type*) where
  x0 : Fin r → Fin 5 → K
  y0 : Fin r → Fin b → K
  z0 : Fin r → Fin c → K
  x1 : Fin n → Fin 5 → Fin 5 → K
  y1 : Fin n → Fin 5 → (Fin b ⊕ Fin 2) → K
  z1 : Fin n → Fin 5 → (Fin c ⊕ Fin 2) → K

def gx {b c r n} (P : Marks b c r n K) : S r n → Fin 5 → K
  | .inl t => P.x0 t
  | .inr (j,t) => P.x1 j t

def gy {b c r n} (P : Marks b c r n K) : S r n → B b n → K
  | .inl t,.inl k => P.y0 t k
  | .inl _,.inr _ => 0
  | .inr (j,t),.inl k => P.y1 j t (.inl k)
  | .inr (j,t),.inr (i,k) => if i=j then P.y1 j t (.inr k) else 0

def gz {b c r n} (P : Marks b c r n K) : S r n → B c n → K
  | .inl t,.inl k => P.z0 t k
  | .inl _,.inr _ => 0
  | .inr (j,t),.inl k => P.z1 j t (.inl k)
  | .inr (j,t),.inr (i,k) => if i=j then P.z1 j t (.inr k) else 0

def phys {b c r n} (P : Marks b c r n K) : Matrix (TIdx b c n) (AIdx b c r n) K :=
  fun (a,i,j) (t,s) =>
    match s with
    | .inl a' => if a'=a then gy P t i * gz P t j else 0
    | .inr (.inl i') => if i'=i then gx P t a * gz P t j else 0
    | .inr (.inr j') => if j'=j then gx P t a * gy P t i else 0

/-- Core columns affect only the core; within a star exactly one local strip
may be affected; a cross column affects only its own off-diagonal block at
level zero. This is the actual structural zero criterion. -/
theorem physical_zero {b c r n} (P : Marks b c r n K) (i : TIdx b c n) (j : Tag n)
    (hne : tag i≠j) (hlev : level (tag i)≤level j) (s : Cols b c r j) :
    phys P i (col j s)=0 := by
  rcases j with ⟨⟩|j|j
  · change ArmIndex 5 b c r at s
    rcases s with ⟨t,k|k|k⟩
    all_goals rcases i with ⟨a,b'|⟨p,b'⟩,c'|⟨q,c'⟩⟩
    all_goals simp [phys,col,gx,gy,gz,tag,level] at *
  · change LocCols b c r at s
    rcases s with ⟨t|t,k|k|k⟩ <;> try rcases k with k|k
    all_goals rcases i with ⟨a,b'|⟨p,b'⟩,c'|⟨q,c'⟩⟩
    all_goals simp [phys,col,gx,gy,gz,blk,tag,level] at *
    all_goals try split_ifs at * <;> simp_all
    all_goals (intros; subst_vars; simp_all)
  · change CrossCols at s
    rcases s with ⟨t,k⟩|⟨t,k⟩
    all_goals rcases i with ⟨a,b'|⟨p,b'⟩,c'|⟨q,c'⟩⟩
    all_goals simp [phys,col,gx,gy,gz,tag,level] at *
    all_goals (try split_ifs at *; simp_all [Subtype.ext_iff,Prod.ext_iff])

    all_goals (intros; subst_vars; simp_all)

/-- The diagonal block conditions refer to literal entries of the one common
supported marks configuration; no separate local witnesses are merged here. -/
theorem physical_surjective {K : Type*} [Field K] {b c r n} (P : Marks b c r n K)
    (h : ∀ j : Tag n, Function.Surjective
      ((phys P).submatrix (row j) (col j)).mulVec) :
    Function.Surjective (phys P).mulVec := by
  classical
  apply surjective_of_block_columns (phys P) tag level 3 (by rintro (⟨⟩|_|_) <;> simp [level]) (Cols b c r) col
  · intro j T
    obtain ⟨v,hv⟩ := h j (fun u => T ⟨row j u,row_tag j u⟩)
    refine ⟨v,funext fun i => ?_⟩
    have hh : tag i.val=j := i.property
    have hcover := row_covers i.val j hh
    obtain ⟨u,hu⟩ := hcover
    have hVu := congrFun hv u
    change (∑ s, phys P (row j u) (col j s)*v s)=_ at hVu
    change (∑ s, phys P i.val (col j s)*v s)=_
    calc
      _ = ∑ s, phys P (row j u) (col j s)*v s := congrArg (fun i => ∑ s, phys P i (col j s)*v s) hu.symm
      _ = T ⟨row j u,row_tag j u⟩ := hVu
      _ = T i := congrArg T (Subtype.ext hu)
  · exact physical_zero P

#print axioms physical_zero
#print axioms physical_surjective
end RectangularH3.StarBlocks0338
