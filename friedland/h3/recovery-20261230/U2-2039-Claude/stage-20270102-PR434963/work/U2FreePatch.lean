import U2Patch
namespace RectangularH3.U2Jan.Interpolate
open Module Submodule Matrix Finset RectangularH3.DuetU2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 27000
variable {I H K : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {a b c r m k l : ℕ} {blk : I → Fin a} {nxt A B : Fin a → Fin a} {tag : I → Fin 3}
    {pt p q : K → I} {toG : K → Fin a}
variable {s : Shape H blk nxt A B tag pt p q toG} {w : Scheme s}
    (d : Slots w) (g : Fin a)

/-- The destination coefficients are a matrix of free parameters.
    Entries at chosen pivots and outside the destination are enforced here. -/
def relations (B0 : Matrix H I ℂ) : Matrix H I ℂ :=
  Matrix.of fun h i =>
    if blk i≠w.target h then w.mark h i else
    if d.dest h=i then -1 else
    if ∃ t, d.dest t=i then 0 else B0 h i

theorem rel_off (B0 : Matrix H I ℂ) (h : H) (i : I) (ne : blk i≠w.target h) :
    relations d B0 h i = w.mark h i := by simp [relations,ne]

theorem rel_pivot (B0 : Matrix H I ℂ) (h j : H) :
    relations d B0 h (d.dest j) = if h=j then -1 else 0 := by
  by_cases e : h=j
  · subst h; simp [relations,d.block]
  have ne : d.dest h ≠ d.dest j := d.dest.injective.ne e
  simp [relations,e,d.empty]

theorem rel_id {L : Matrix H I ℂ}
    (off : ∀ h i, blk i≠w.target h → L h i=w.mark h i)
    (piv : ∀ h j, L h (d.dest j)=if h=j then -1 else 0) :
    relations d L=L := by
  ext h i
  by_cases u : blk i≠w.target h
  · rw [rel_off d L h i u,off _ _ u]
  by_cases v : ∃ t, d.dest t=i
  · obtain ⟨t,rfl⟩ := v
    rw [rel_pivot,piv]
  have ne : d.dest h≠i := fun q' => v ⟨h,q'⟩
  simp [relations,u,v,ne]

def compensate (L : Matrix H I ℂ) : Matrix I H ℂ :=
  let U : Matrix I H ℂ := Matrix.of fun i h => if d.dest h=i then -1 else 0
  let V : Matrix I H ℂ := Matrix.of fun i h => if d.src h=g then 0 else d.dual h i
  V+U*(1-L*V)

theorem cancel_relations (B0 : Matrix H I ℂ) (cross : ∀ h, d.src h ≠ w.target h) :
    let L := relations d B0
    L*compensate d g L=1 ∧ ∀ i, blk i=g → ∀ h, compensate d g L i h=0 := by
  let L := relations d B0
  have pivot : ∀ h j, L h (d.dest j) = if h=j then -1 else 0 := rel_pivot d B0
  have matchOff : ∀ h i, blk i≠w.target h → L h i=w.mark h i := rel_off d B0
  let U : Matrix I H ℂ := Matrix.of fun i h => if d.dest h=i then -1 else 0
  let V : Matrix I H ℂ := Matrix.of fun i h => if d.src h=g then 0 else d.dual h i
  have rightU : L*U=1 := by
    ext h j
    simp [Matrix.mul_apply,U,mul_ite,pivot,Matrix.one_apply]
    split <;> simp
  have vanish (i : I) (hi : blk i=g) (j : H) : V i j = 0 := by
    by_cases hj : d.src j=g
    · simp [V,hj]
    simp [V,hj,d.support j i (fun e => hj (e.symm.trans hi))]
  have loc (h : H) (hh : w.target h=g) (j : H) : (L*V) h j=(1:Matrix H H ℂ) h j := by
    rw [Matrix.mul_apply,Matrix.one_apply]
    by_cases hj : d.src j=g
    · have ne : h≠j := fun e => cross j (hj.trans (e ▸ hh.symm))
      simp [V,hj,ne]
    rw [←d.pair]
    apply sum_congr rfl
    intro i _
    by_cases hi : blk i=w.target h
    · have z := vanish i (hi.trans hh) j
      have z' := d.support j i (fun e => hj (e.symm.trans (hi.trans hh)))
      rw [z,z',mul_zero,mul_zero]
    simp [matchOff h i hi,V,hj]
  change L*(V+U*(1-L*V))=1 ∧ ∀ i, blk i=g → ∀ h, (V+U*(1-L*V) : Matrix I H ℂ) i h=0
  constructor
  · rw [Matrix.mul_add,←Matrix.mul_assoc,rightU,Matrix.one_mul,add_sub_cancel]
  intro i hi j
  rw [Matrix.add_apply,vanish _ hi,zero_add,Matrix.mul_apply]
  apply sum_eq_zero
  intro h _
  by_cases e : d.dest h=i
  · have hh := (d.block h).symm.trans ((congrArg blk e).trans hi)
    rw [Matrix.sub_apply,loc h hh,sub_self,mul_zero]
  simp [U,e]

def adjust (B0 : Matrix H I ℂ) (Y : Matrix I (Fin k) ℂ) : Matrix I (Fin k) ℂ :=
  let L := relations d B0
  Y - compensate d g L * (L * Y)

theorem adjusted (cross : ∀ h, d.src h ≠ w.target h) (B0 : Matrix H I ℂ) (Y : Matrix I (Fin k) ℂ) :
    relations d B0 * adjust d g B0 Y=0 ∧ ∀ i, blk i=g → adjust d g B0 Y i=Y i := by
  obtain ⟨a0,b0⟩ := cancel_relations d g B0 cross
  constructor
  · unfold adjust
    dsimp only
    rw [Matrix.mul_sub,←Matrix.mul_assoc,a0,Matrix.one_mul,sub_self]
  intro i hi
  funext j
  simp [adjust,Matrix.mul_apply,b0 i hi]

def FreePatch (b c : ℕ) :=
  ∃ (m k l : ℕ) (f : Fin m ↪ I) (B0 : Matrix H I ℂ) (Y : Matrix I (Fin k) ℂ)
    (T : Matrix I I ℂ) (Z : I → Fin l → ℂ) (u v : I → ℂ),
    b=m+k ∧ c=Nat.card (zset193 blk nxt g)+l ∧
    (∀ j, blk (f j)=g) ∧ (∀ j, Y (f j)=0) ∧
    Sparse183 blk tag T ∧ T.det ≠ 0 ∧ (∀ i, i∈zset193 blk nxt g → Z i=0) ∧
    Glue.Distinct blk tag u ∧
    short191 blk tag A B u v pt p q toG g (move183 T (adjust d g B0 Y)) Z T=⊤

theorem free_iff (cross : ∀ h, d.src h ≠ w.target h) :
    FreePatch d g b c ↔ Patch d g b c := by
  constructor
  · rintro ⟨m,k,l,f,B0,Y,T,Z,u,v,sz,ht,hf,zf,sp,nz,z0,dist,full⟩
    obtain ⟨dy,fixed⟩ := adjusted d g cross B0 Y
    refine ⟨m,k,l,f,relations d B0,adjust d g B0 Y,T,Z,u,v,sz,ht,hf,?_,rel_off d B0,
      rel_pivot d B0,dy,sp,nz,z0,dist,full⟩
    intro j
    rw [fixed _ (hf j),zf]
  rintro ⟨m,k,l,f,L,Y,T,Z,u,v,sz,ht,hf,zf,off,piv,ly,sp,nz,z0,dist,full⟩
  refine ⟨m,k,l,f,L,Y,T,Z,u,v,sz,ht,hf,zf,sp,nz,z0,dist,?_⟩
  have eq : adjust d g L Y=Y := by simp [adjust,rel_id d off piv,ly]
  rw [eq]
  exact full

theorem simultaneous_free [Fintype K] (ha : 0<a) (cnt : Fintype.card I=r)
    (count : ∀ u, b+(both d u).card ≤ (zone blk nxt u).card)
    (cross : ∀ h, d.src h ≠ w.target h)
    (h : ∀ g, FreePatch d g b c) : GridSpan a b c r :=
  all_patches d ha cnt count cross (fun i => (free_iff d i cross).mp (h i))

#print axioms free_iff
#print axioms simultaneous_free
end
end RectangularH3.U2Jan.Interpolate
