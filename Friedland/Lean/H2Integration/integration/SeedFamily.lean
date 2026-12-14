import SquareTemplates

/-! From the retained diagonal-stack integer seeds to the exact two
families of square minors. Local normalizations and index choices are
independent of the arithmetic check of those minors. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
noncomputable section
local instance seedPrime : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
variable {a q h k n r : ℕ}

def lcg (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | i+1 => (1664525*lcg seed i + 1013904223) % (2^32)
def draw (seed i : ℕ) : ℕ := ((lcg seed (i+1))/256)%1009
def scaleInt (b : Fin q) (i : Fin a) : ℤ :=
  ((1+draw 173 (b.val*a+i.val)%1008 : ℕ) : ℤ)
theorem scale_nz (b : Fin q) (i : Fin a) : (scaleInt b i : F) ≠ 0 := by
  unfold scaleInt
  rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

def slot (hn : 0<n) (b : Fin q) : Fin n := ⟨b.val%n,Nat.mod_lt _ hn⟩
def rep (hnq : n≤q) (i : Fin n) : Fin q := ⟨i.val,lt_of_lt_of_le i.isLt hnq⟩
theorem slot_rep (hn : 0<n) (hnq : n≤q) (i : Fin n) :
    slot hn (rep hnq i)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def axisCode (j : LA h) : ℕ := Sum.elim Fin.val (fun i => 2+i.val) j
def factors (a q h k n seed : ℕ) (hn : 0<n) (hk : k≤a) : Data ℤ a q h k :=
  let v := fun (b : Fin q) (t : Fin a) (j : ℕ) =>
    (draw seed (2*k*h+((slot hn b).val*a+t.val)*(a+2*(h+2))+j) : ℤ)
  { x := fun t i => match t with
      | .inl (b,u) => v b u i.val
      | .inr t => if i=Fin.castLE hk t then 1 else 0
    y := fun t j => match t with
      | .inl (b,u) => v b u (a+axisCode j)
      | .inr t => Sum.elim (fun _ => 0) (fun l => (draw seed (t.val*h+l.val) : ℤ)) j
    z := fun t j => match t with
      | .inl (b,u) => v b u (a+(h+2)+axisCode j)
      | .inr t => Sum.elim (fun _ => 0) (fun l => (draw seed (k*h+t.val*h+l.val) : ℤ)) j }

def input (a q h k n seed : ℕ) (hn : 0<n) (hk : k≤a) :=
  mapData (Int.castRingHom F) (factors a q h k n seed hn hk)

theorem same_local (D : Data F a q h k) (i j : Fin q)
    (hx : ∀ t u,D.x (.inl (i,t)) u = D.x (.inl (j,t)) u)
    (hy : ∀ t u,D.y (.inl (i,t)) u = D.y (.inl (j,t)) u)
    (hz : ∀ t u,D.z (.inl (i,t)) u = D.z (.inl (j,t)) u) :
    localMatrix D i=localMatrix D j := by
  have ey (v : Fin q) (t : Fin a) (u : LA h) :
      Y D (.inl (v,t)) (axisAt v u)=D.y (.inl (v,t)) u := by
    cases u <;> simp [Y,axisAt]
  have ez (v : Fin q) (t : Fin a) (u : LA h) :
      Z D (.inl (v,t)) (axisAt v u)=D.z (.inl (v,t)) u := by
    cases u <;> simp [Z,axisAt]
  have my (t : Fin k) (u : LA h) : Y D (.inr t) (axisAt i u)=Y D (.inr t) (axisAt j u) := by
    cases u <;> rfl
  have mz (t : Fin k) (u : LA h) : Z D (.inr t) (axisAt i u)=Z D (.inr t) (axisAt j u) := by
    cases u <;> rfl
  have ei (v : Fin q) (x : Fin 2) (u : LA h) :
      Sum.inl (v,x)=axisAt v u ↔ Sum.inl x=u := by
    change axisAt v (.inl x : LA h)=axisAt v u ↔ _
    exact (axisAt_injective v).eq_iff
  ext y x
  unfold LiteralParameterGlue.localMatrix localAt
  rcases localCode x with ⟨l,u,v⟩
  rcases leCode.symm y with ⟨t,z|z|z⟩|⟨t,z|z⟩ <;>
    simp only [localEq,entry,X,ey,ez,my,mz,hx,hy,hz,ei,(axisAt_injective i).eq_iff,
      (axisAt_injective j).eq_iff]

theorem template_local (a q h k n seed : ℕ) (hn : 0<n) (hk : k≤a) (hnq : n≤q)
    (i : Fin q) : localMatrix (input a q h k n seed hn hk) i =
      localMatrix (input a q h k n seed hn hk) (rep hnq (slot hn i)) := by
  apply same_local <;> intro t u <;> simp only [input,mapData,factors,slot_rep]

def SeedMinors (a q h k n r seed : ℕ) (hn : 0<n) (hk : k≤a) (hnq : n≤q) : Prop :=
  let D := input a q h k n seed hn hk
  let M := fun j => localMatrix D (rep hnq j)
  let B := fun j => border (b:=nb a h) (c:=nc a h) (M j)
  let W := fun j => center (b:=nb a h) (c:=nc a h) (M j)
  ∃ (p : Fin n → Fin (nb a h) → Fin (nl a h k)) (j : Fin n → Fin r → Fin (nl a h k))
    (e : Fin (nc a h) → Fin (ns a h k) ⊕ Fin q × Fin r),
    (∀ t, IsUnit ((B t).submatrix (p t) id)) ∧
    IsUnit ((reduced (coreMatrix D) (fun i : Fin q =>
      let t := slot hn i
      schurRows (B t) (W t) (p t) (j t) *
        weightMatrix a h (fun x => (scaleInt i x : F)))).submatrix e id)

theorem bounded_seed (a m q h k n r seed : ℕ) (ha : 2≤a) (hm : m=q*2+h)
    (hr : SquareWidthAnchors.expected a m=q*a+k) (hn : 0<n) (hk : k≤a) (hnq : n≤q)
    (H : SeedMinors a q h k n r seed hn hk hnq) :
    SquareWidthAnchors.BoundedSquare a m := by
  let D := input a q h k n seed hn hk
  let M := fun j => localMatrix D (rep hnq j)
  obtain ⟨p,j,e,hp,he⟩ := H
  apply bounded_templates (n:=n) (r:=r) m ha hm hr (factors a q h k n seed hn hk) scaleInt
  refine ⟨Fin.castLE hk,slot hn,fun j => border (M j),fun j => center (M j),
    p,j,e,?_,scale_nz,?_,?_,hp,he⟩
  · intro t i
    by_cases h' : i=Fin.castLE hk t <;> simp [mapData,factors,h']
  · intro i
    exact congrArg (border (b:=nb a h) (c:=nc a h)) (template_local a q h k n seed hn hk hnq i)
  · intro i
    exact congrArg (center (b:=nb a h) (c:=nc a h)) (template_local a q h k n seed hn hk hnq i)
#print axioms bounded_seed
end
end ResearchVerification.Friedland.SquareH2.PivotWitness
