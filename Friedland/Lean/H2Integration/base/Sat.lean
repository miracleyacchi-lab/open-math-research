import Sched
-- ResearchVerification.Friedland.SatelliteJetPrefixApplication
section


/-! Apply each concrete verified finite jet certificate to every
prefix of its actual external pairs. Keeping the original column
index type and zeroing the unused columns avoids any change of
factor arrays or introduction of independent artificial derivatives.
The prefix count is the exact count in the original proof. -/

namespace ResearchVerification.Friedland.SatelliteJetPrefixApplication

open scoped BigOperators
open SatelliteJetTemplates SatelliteJetLift SatellitePrefixRank MvPolynomial

variable {h t j e f p : ℕ}

def keep (l : ℕ) : Orig h t j e f p → Bool
  | .inr (.inr (s,_)) => decide (s.val < l)
  | _ => true

def keepAug (l : ℕ) : Aug h t j e f p → Bool
  | .inl u => keep l u
  | .inr _ => true

def mask {K : Type} [Zero K] (l : ℕ)
    (M : Matrix (Row h j e) (Orig h t j e f p) K) :
    Matrix (Row h j e) (Orig h t j e f p) K :=
  fun q u => if keep l u then M q u else 0

/-- The stored exact dependence only uses own columns, all of which
are retained at every prefix. -/
theorem keep_local (l : ℕ) (u : Fin (3*j)) (k : Fin 21) :
    keep (h:=h) (t:=t) (e:=e) (f:=f) (p:=p) l (localCol u k)=true := by
  rfl

theorem mask_product (l : ℕ)
    (M : Matrix (Row h j e) (Orig h t j e f p) ℤ)
    (d : Data h t j e f p) :
    mask l M*W d=M*W d := by
  rw [product_eq,product_eq]
  ext q u
  simp only [shortProd]
  apply Finset.sum_congr rfl
  intro k _
  simp [mask,keep_local]

/-- Number of independent augmented columns promised at a prefix.
The core and derivative columns come first, before any external pair. -/
def prefixCount (h j e l baseRank fillRank : ℕ) : ℕ :=
  min (n h j e) (baseRank+3*j+fillRank+3*l)

theorem keep_selected (sel : Fin (n h j e) → Aug h t j e f p)
    (baseRank fillRank l : ℕ)
    (hs : StagesOK sel baseRank fillRank)
    (i : Fin (prefixCount h j e l baseRank fillRank)) :
    keepAug l (sel (Fin.castLE (Nat.min_le_left _ _) i))=true := by
  let k : Fin (n h j e) := Fin.castLE (Nat.min_le_left _ _) i
  change keepAug l (sel k)=true
  have H := hs k
  have hb : k.val < baseRank+3*j+fillRank+3*l :=
    lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)
  rcases hsel : sel k with u|u
  · rcases u with u|u
    · rfl
    · rcases u with u|⟨s,a⟩
      · rfl
      · rw [hsel] at H
        change j+2+s.val=expectedStage j baseRank fillRank k.val at H
        unfold expectedStage at H
        split at H
        · omega
        · split at H
          · omega
          · split at H
            · omega
            · have hh : s.val < l := by omega
              simp [keepAug,keep,hh]
  · rfl

/-- The polynomial matrix at a prefix retains all own arms, all
allowed anchor fill columns, and exactly the first l external pairs;
remaining columns are literal zero. -/
noncomputable def prefixMatrix (d : Data h t j e f p) (l : ℕ) (eps : ℂ) :
    Matrix (Row h j e) (Orig h t j e f p) ℂ :=
  ((quadratic ((mask l (A d)).map (Int.castRingHom ℂ))
    ((B d).map (Int.castRingHom ℂ)) ((D d).map (Int.castRingHom ℂ))).map
      (eval (fun _ => eps)))

/-- The original own tangent columns, with actual perturbed y and z.
This identifies the formalized rank with the prescribed factors. -/
theorem own_column (d : Data h t j e f p) (l : ℕ) (eps : ℂ)
    (q : Row h j e) (s : Fin (r t j)) (v : Arm h j e) :
    prefixMatrix d l eps q (.inl (s,v)) =
      GroupedCollisionGlue.tangent
        (fun t i => (SatelliteJetTemplates.X d t i : ℂ))
        (fun t k => (Y d t k : ℂ)+eps*(dY d t k : ℂ))
        (fun t k => (Z d t k : ℂ)+eps*(dZ d t k : ℂ)) q (s,v) := by
  rcases v with i|k|k
  · by_cases hi : i=q.1
    · simp [prefixMatrix,quadratic,mask,keep,A,B,D,GroupedCollisionGlue.tangent,
        Matrix.map_apply,hi]
      ring
    · simp [prefixMatrix,quadratic,mask,keep,A,B,D,GroupedCollisionGlue.tangent,
        Matrix.map_apply,hi]
  · by_cases hi : k=q.2.1
    · simp [prefixMatrix,quadratic,mask,keep,A,B,D,GroupedCollisionGlue.tangent,
        Matrix.map_apply,hi]
      ring
    · simp [prefixMatrix,quadratic,mask,keep,A,B,D,GroupedCollisionGlue.tangent,
        Matrix.map_apply,hi]
  · by_cases hi : k=q.2.2
    · simp [prefixMatrix,quadratic,mask,keep,A,B,D,GroupedCollisionGlue.tangent,
        Matrix.map_apply,hi]
      ring
    · simp [prefixMatrix,quadratic,mask,keep,A,B,D,GroupedCollisionGlue.tangent,
        Matrix.map_apply,hi]

/-- External columns are actual radial rank-one long pairs, with
no additional derivative columns even before saturation. -/
theorem radial_column (d : Data h t j e f p) (l : ℕ) (eps : ℂ)
    (q : Row h j e) (s : Fin p) (i : Fin 3) :
    prefixMatrix d l eps q (.inr (.inr (s,i))) =
      if s.val < l ∧ i=q.1 then
        (get d.py (b h j) s.val q.2.1.val : ℂ)*
          (get d.pz (c h j e) s.val q.2.2.val : ℂ) else 0 := by
  by_cases hs : s.val < l <;> by_cases hi : i=q.1 <;>
    simp [prefixMatrix,quadratic,mask,keep,A,B,D,Matrix.map_apply,hs,hi]

/-- The cross-mode filler consists exactly of the prescribed anchor
coordinate columns, unaffected by the perturbation. -/
theorem filler_column (d : Data h t j e f p) (l : ℕ) (eps : ℂ)
    (q : Row h j e) (k : Fin f) :
    prefixMatrix d l eps q (.inr (.inl k)) =
      if q.2.1.val < h ∧ q.2.2.val < h ∧
        k.val=q.1.val*h*h+q.2.1.val*h+q.2.2.val then 1 else 0 := by
  by_cases hh : q.2.1.val < h ∧ q.2.2.val < h ∧
      k.val=q.1.val*h*h+q.2.1.val*h+q.2.2.val <;>
    simp [prefixMatrix,quadratic,mask,keep,A,B,D,Matrix.map_apply,hh]

/-- The same stored selected minor gives a polynomial rank condition
for every earlier external prefix. A genuine integer dependence is
used for each derivative combination. -/
theorem prefix_polynomial (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p)
    (baseRank fillRank : ℕ) (hc : Verified d sel baseRank fillRank)
    (l : ℕ) :
    ∃ Q : Poly,Q ≠ 0 ∧ ∀ eps : ℂ,eval (fun _ => eps) Q ≠ 0 →
      eps ≠ 0 ∧ prefixCount h j e l baseRank fillRank ≤ (prefixMatrix d l eps).rank := by
  classical
  let k := prefixCount h j e l baseRank fillRank
  have hk : k ≤ n h j e := Nat.min_le_left _ _
  let s : Fin k → Aug h t j e f p := fun i => sel (Fin.castLE hk i)
  let E := Int.castRingHom ℂ
  let a := (mask l (A d)).map E
  let b₀ := (B d).map E
  let D₀ := (D d).map E
  let w := (W d).map E
  have hw : a*w=0 := by
    change (mask l (A d)).map E*(W d).map E=0
    rw [← Matrix.map_mul,mask_product,hc.dependency]
    ext q u
    simp [Matrix.map_apply]
  have hProd : b₀*w=(shortProd (B d) d).map E := by
    change (B d).map E*(W d).map E=_
    rw [← Matrix.map_mul,product_eq]
  let M := ((augmented a b₀ D₀ w).submatrix id s).map (eval (fun _ => (0:ℂ)))
  have hM (q : Row h j e) (i : Fin k) : M q i=E (aug d q (s i)) := by
    have hkeep : keepAug l (s i)=true :=
      keep_selected sel baseRank fillRank l hc.stages i
    have H : (augmented a b₀ D₀ w).map (eval (fun _ => (0:ℂ))) q (s i)=
        M q i := rfl
    rw [augmented_zero,hProd] at H
    rw [← H]
    rcases hi : s i with u|u
    · have hkeep' : keep l u=true := by simpa [hi,keepAug] using hkeep
      simp [Matrix.of_apply,a,mask,Matrix.map_apply,hkeep',aug]
    · rfl
  let C₀ := ((minor d sel).map E).submatrix id (Fin.castLE hk)
  have hLI : LinearIndependent ℂ C₀.col := by
    exact SatelliteJetTemplates.prefix_independent d sel baseRank fillRank hc k hk
  have hi : Function.Injective M.mulVec := by
    intro v v' hv
    apply Matrix.mulVec_injective_iff.mpr hLI
    funext q
    have H := congrFun hv ((rowCode h j e).symm q)
    simpa [Matrix.mulVec,dotProduct,hM,C₀,minor,s,Matrix.map_apply,Matrix.submatrix_apply] using H
  obtain ⟨Q,hQ,hgood⟩ := selected_jet_polynomial a b₀ D₀ w hw s hi
  refine ⟨Q,hQ,?_⟩
  intro eps he
  have H := hgood eps he
  simpa only [Fintype.card_fin,prefixMatrix,k,a,b₀,D₀,E] using H

/-- All external prefix ranks of one finite template hold at a
single nonzero perturbation parameter. This is the exact all-prefix
conclusion, not a new choice of factors at each prefix. -/
theorem simultaneous_prefixes (d : Data h t j e f p)
    (sel : Fin (n h j e) → Aug h t j e f p)
    (baseRank fillRank : ℕ) (hc : Verified d sel baseRank fillRank) :
    ∃ eps : ℂ,eps ≠ 0 ∧ ∀ l ≤ p,
      prefixCount h j e l baseRank fillRank ≤ (prefixMatrix d l eps).rank := by
  classical
  choose Q hQ hgood using fun l : Fin (p+1) =>
    prefix_polynomial d sel baseRank fillRank hc l.val
  have hprod : (∏ l,Q l) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l _ => hQ l)
  have he : ∃ x : Unit → ℂ,eval x (∏ l,Q l) ≠ 0 := by
    by_contra! H
    apply hprod
    apply MvPolynomial.funext
    intro x
    rw [H x,map_zero]
  obtain ⟨x,hx⟩ := he
  have H : (∏ l,eval x (Q l)) ≠ 0 := by simpa only [map_prod] using hx
  have hconst : x=(fun _ => x ()) := by funext i; cases i; rfl
  have hne (l : Fin (p+1)) : eval (fun _ => x ()) (Q l) ≠ 0 := by
    rw [← hconst]
    exact Finset.prod_ne_zero_iff.mp H l (Finset.mem_univ l)
  refine ⟨x (), (hgood 0 _ (hne 0)).1,?_⟩
  intro l hl
  let ll : Fin (p+1) := ⟨l,by omega⟩
  exact (hgood ll _ (hne ll)).2


end ResearchVerification.Friedland.SatelliteJetPrefixApplication

end

-- ResearchVerification.Friedland.SquareH2.SatelliteJetProfiles
section


/-! Arithmetic profile formulas independent of the heavy rank certificates. -/
namespace ResearchVerification.Friedland.SquareH2.SatelliteJetLibrary

open SatelliteJetTemplates SatelliteJetPrefixApplication

structure Profile where
  h : ℕ
  t : ℕ
  j : ℕ
  e : ℕ
  f : ℕ
  p : ℕ
  baseRank : ℕ
  fillRank : ℕ

def profile (i : Fin 40) : Profile :=
  (![
    (⟨3,3,0,0,0,2,21,0⟩ : Profile),
    (⟨3,3,0,1,0,4,24,0⟩ : Profile),
    (⟨3,3,0,2,0,6,27,0⟩ : Profile),
    (⟨3,3,1,0,0,3,63,0⟩ : Profile),
    (⟨3,3,1,1,0,6,69,0⟩ : Profile),
    (⟨3,3,1,2,0,9,75,0⟩ : Profile),
    (⟨3,3,2,0,0,4,129,0⟩ : Profile),
    (⟨3,3,2,1,0,8,138,0⟩ : Profile),
    (⟨3,3,2,2,0,12,147,0⟩ : Profile),
    (⟨4,4,0,0,0,4,36,0⟩ : Profile),
    (⟨4,4,0,1,0,7,40,0⟩ : Profile),
    (⟨4,4,0,2,0,10,44,0⟩ : Profile),
    (⟨4,4,1,0,0,6,88,0⟩ : Profile),
    (⟨4,4,1,1,0,10,95,0⟩ : Profile),
    (⟨4,4,1,2,0,13,102,0⟩ : Profile),
    (⟨4,4,2,0,0,8,164,0⟩ : Profile),
    (⟨4,4,2,1,0,12,174,0⟩ : Profile),
    (⟨4,4,2,2,0,17,184,0⟩ : Profile),
    (⟨5,5,0,0,0,7,55,0⟩ : Profile),
    (⟨5,5,0,1,0,10,60,0⟩ : Profile),
    (⟨5,5,0,2,0,14,65,0⟩ : Profile),
    (⟨5,5,1,0,0,9,117,0⟩ : Profile),
    (⟨5,5,1,1,0,14,125,0⟩ : Profile),
    (⟨5,5,1,2,0,18,133,0⟩ : Profile),
    (⟨5,5,2,0,0,12,203,0⟩ : Profile),
    (⟨5,5,2,1,0,17,214,0⟩ : Profile),
    (⟨5,5,2,2,0,22,225,0⟩ : Profile),
    (⟨6,8,0,0,0,2,104,0⟩ : Profile),
    (⟨6,8,0,1,0,5,112,0⟩ : Profile),
    (⟨6,8,0,2,0,8,120,0⟩ : Profile),
    (⟨6,8,1,0,0,2,184,0⟩ : Profile),
    (⟨6,8,1,1,0,6,195,0⟩ : Profile),
    (⟨6,8,1,2,0,11,206,0⟩ : Profile),
    (⟨6,8,2,0,0,2,288,0⟩ : Profile),
    (⟨6,8,2,1,0,8,302,0⟩ : Profile),
    (⟨6,8,2,2,0,13,316,0⟩ : Profile),
    (⟨3,3,3,0,27,3,219,6⟩ : Profile),
    (⟨4,4,3,0,48,5,264,12⟩ : Profile),
    (⟨5,5,3,0,75,7,313,20⟩ : Profile),
    (⟨6,8,3,0,108,1,416,4⟩ : Profile)
  ] : Fin 40 → Profile) i

/-- The original 36 joint profiles, indexed by the anchor family,
residual satellite count and residual unmarked column count. -/
def jointIndex (a : Fin 4) (j e : Fin 3) : Fin 40 :=
  ⟨9*a.val+3*j.val+e.val,by omega⟩

def crossIndex (a : Fin 4) : Fin 40 := ⟨36+a.val,by omega⟩

abbrev anchorWidth (a : Fin 4) : ℕ := 3+a.val

abbrev anchorMarks (a : Fin 4) : ℕ :=
  if a.val=3 then 8 else anchorWidth a

def anchorExcess (a : Fin 4) : ℕ := 3*anchorWidth a-2*anchorMarks a

def anchorCorank (a : Fin 4) : ℕ :=
  3*(anchorWidth a)^2-anchorMarks a*(2*anchorWidth a+1)

def jointDeficit (a : Fin 4) (j e : Fin 3) : ℕ :=
  anchorCorank a+j.val*(2*anchorExcess a-3)+
    e.val*(3*anchorWidth a-anchorMarks a+3*j.val)

def crossDeficit (a : Fin 4) : ℕ := 3*(2*anchorExcess a-3)

abbrev jointProfile (a : Fin 4) (j e : Fin 3) : Profile :=
  let h := anchorWidth a
  let t := anchorMarks a
  let D := jointDeficit a j e
  ⟨h,t,j.val,e.val,0,(D+2)/3,n h j.val e.val-D-3*j.val,0⟩

abbrev crossProfile (a : Fin 4) : Profile :=
  let h := anchorWidth a
  let t := anchorMarks a
  let D := crossDeficit a
  ⟨h,t,3,0,3*h*h,(D+2)/3,n h 3 0-D-9-anchorCorank a,anchorCorank a⟩

/-- The concrete table and the symbolic profile formulas in the
existing overmark proof match exactly. -/
theorem joint_profile_eq (a : Fin 4) (j e : Fin 3) :
    profile (jointIndex a j e)=jointProfile a j e := by
  fin_cases a <;> fin_cases j <;> fin_cases e <;> rfl

theorem cross_profile_eq (a : Fin 4) :
    profile (crossIndex a)=crossProfile a := by
  fin_cases a <;> rfl

/-- The exact prefix lower bound for a joint profile is the row
count minus its residual deficit, plus the first l radial arms. -/
theorem joint_prefix_count (a : Fin 4) (j e : Fin 3) (l : ℕ) :
    prefixCount (jointProfile a j e).h (jointProfile a j e).j
      (jointProfile a j e).e l (jointProfile a j e).baseRank
        (jointProfile a j e).fillRank =
    min (n (anchorWidth a) j.val e.val)
      (n (anchorWidth a) j.val e.val-jointDeficit a j e+3*l) := by
  fin_cases a <;> fin_cases j <;> fin_cases e <;> rfl

theorem cross_prefix_count (a : Fin 4) (l : ℕ) :
    prefixCount (crossProfile a).h (crossProfile a).j (crossProfile a).e l
      (crossProfile a).baseRank (crossProfile a).fillRank =
    min (n (anchorWidth a) 3 0)
      (n (anchorWidth a) 3 0-crossDeficit a+3*l) := by
  fin_cases a <;> rfl



end ResearchVerification.Friedland.SquareH2.SatelliteJetLibrary

end

-- ResearchVerification.Friedland.SquareH2.SatelliteSquareLayout
section



/-! Exact square specialization of the uniform satellite architecture.
There are no residual unmarked long columns in the square case.
This module supplies the unbounded arithmetic decomposition and
literal block indices, not a numerical rank assertion. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSquareLayout

open SatelliteJetLibrary
open scoped Nat BigOperators

structure Layout where
  anchor : Fin 4
  ordinary : ℕ
  full : ℕ
  residual : Fin 3
  six_only : anchor.val=3 → ordinary=0

abbrev h (L : Layout) : ℕ := anchorWidth L.anchor
abbrev t (L : Layout) : ℕ := anchorMarks L.anchor
def satellites (L : Layout) : ℕ := 3*L.full+L.residual.val
def width (L : Layout) : ℕ := h L+3*L.ordinary+2*satellites L
def marks (L : Layout) : ℕ := t L+3*L.ordinary+3*satellites L

theorem anchor_shape (L : Layout) :
    (h L=3 ∧ t L=3) ∨ (h L=4 ∧ t L=4) ∨
    (h L=5 ∧ t L=5) ∨ (h L=6 ∧ t L=8) := by
  rcases L with ⟨a,k,l,j,hk⟩
  fin_cases a <;> norm_num [h,t,anchorWidth,anchorMarks]

theorem compatibility (L : Layout) :
    (L.ordinary:ℤ)*((t L:ℤ)-(h L:ℤ))=0 := by
  rcases L with ⟨a,k,l,j,hk⟩
  fin_cases a <;> simp_all [h,t,anchorWidth,anchorMarks]

/-- Every original square overmark format has precisely the paper's
anchor decomposition, including the six-width/eight-mark boundary. -/
theorem exists_layout (m d : ℕ) (hm : 5≤ m) (hd : 2*(m+d)≤3*m-2) :
    ∃ L : Layout,width L=m ∧ marks L=m+d := by
  have h2 : 2*d+2≤ m := by omega
  let v := m-2*d
  have hv : 2≤ v := by dsimp [v]; omega
  have hsum : v+2*d=m := by dsimp [v]; omega
  by_cases hsmall : v=2
  · have hd2 : 2≤ d := by omega
    let l := (d-2)/3
    let j : Fin 3 := ⟨(d-2)%3,by omega⟩
    let L : Layout := ⟨3,0,l,j,fun _ => rfl⟩
    have hU : 3*l+j.val=d-2 := by
      dsimp [l,j]
      omega
    refine ⟨L,?_,?_⟩
    · change 6+3*0+2*(3*l+j.val)=m
      omega
    · change 8+3*0+3*(3*l+j.val)=m+d
      omega
  · have hv3 : 3≤ v := by omega
    let a : Fin 4 := ⟨(v-3)%3,by omega⟩
    let k := (v-3)/3
    let l := d/3
    let j : Fin 3 := ⟨d%3,by omega⟩
    have ha : a.val≠3 := by dsimp [a]; omega
    let L : Layout := ⟨a,k,l,j,fun H => (ha H).elim⟩
    have hV : 3+a.val+3*k=v := by
      dsimp [a,k]
      omega
    have hU : 3*l+j.val=d := by
      dsimp [l,j]
      omega
    refine ⟨L,?_,?_⟩
    · change 3+a.val+3*k+2*(3*l+j.val)=m
      omega
    · change (if a.val=3 then 8 else 3+a.val)+3*k+3*(3*l+j.val)=m+d
      rw [if_neg ha]
      omega

/-- Macro blocks: zero is the anchor, ordinary triples follow,
then full three-satellite groups, then one possibly empty residual
group. The residual is always the last block. -/
def blocks (L : Layout) : ℕ := L.ordinary+L.full+2
abbrev Block (L : Layout) := Fin (blocks L)
def anchorBlock (L : Layout) : Block L := ⟨0,by unfold blocks; omega⟩
def residualBlock (L : Layout) : Block L :=
  ⟨L.ordinary+L.full+1,by unfold blocks; omega⟩
def ordinaryBlock (L : Layout) (i : Fin L.ordinary) : Block L :=
  ⟨i.val+1,by unfold blocks; have H := i.isLt; omega⟩
def fullBlock (L : Layout) (i : Fin L.full) : Block L :=
  ⟨L.ordinary+1+i.val,by unfold blocks; have H := i.isLt; omega⟩

def isOrdinary (L : Layout) (b : Block L) : Prop :=
  0<b.val ∧ b.val≤ L.ordinary
instance (L : Layout) (b : Block L) : Decidable (isOrdinary L b) := by
  unfold isOrdinary
  infer_instance

def isSatellite (L : Layout) (b : Block L) : Prop :=
  L.ordinary<b.val
instance (L : Layout) (b : Block L) : Decidable (isSatellite L b) := by
  unfold isSatellite
  infer_instance

def bw (L : Layout) (b : Block L) : ℕ :=
  if b.val=0 then h L
  else if isOrdinary L b then 3
  else if b=residualBlock L then 2*L.residual.val else 6

def bm (L : Layout) (b : Block L) : ℕ :=
  if b.val=0 then t L
  else if isOrdinary L b then 3
  else if b=residualBlock L then 3*L.residual.val else 9

/-- Coordinate partition in the original order, without any dummy
coordinates for an empty residual satellite group. -/
def blockOfCoord (L : Layout) (i : Fin (width L)) : Block L :=
  if h0 : i.val<h L then anchorBlock L
  else if h1 : i.val<h L+3*L.ordinary then
    ⟨1+(i.val-h L)/3,by
      have H : i.val-h L<3*L.ordinary := by omega
      unfold blocks
      omega⟩
  else if h2 : i.val<h L+3*L.ordinary+6*L.full then
    ⟨L.ordinary+1+(i.val-h L-3*L.ordinary)/6,by
      have H : i.val-h L-3*L.ordinary<6*L.full := by omega
      unfold blocks
      omega⟩
  else residualBlock L

def blockOfMark (L : Layout) (i : Fin (marks L)) : Block L :=
  if h0 : i.val<t L then anchorBlock L
  else if h1 : i.val<t L+3*L.ordinary then
    ⟨1+(i.val-t L)/3,by
      have H : i.val-t L<3*L.ordinary := by omega
      unfold blocks
      omega⟩
  else if h2 : i.val<t L+3*L.ordinary+9*L.full then
    ⟨L.ordinary+1+(i.val-t L-3*L.ordinary)/9,by
      have H : i.val-t L-3*L.ordinary<9*L.full := by omega
      unfold blocks
      omega⟩
  else residualBlock L

/-- Actual first coordinate of a macro block, in the same partition
as blockOfCoord and blockOfMark. -/
def coordStart (L : Layout) (b : Block L) : ℕ :=
  if b.val=0 then 0
  else if isOrdinary L b then h L+3*(b.val-1)
  else h L+3*L.ordinary+6*(b.val-L.ordinary-1)

def markStart (L : Layout) (b : Block L) : ℕ :=
  if b.val=0 then 0
  else if isOrdinary L b then t L+3*(b.val-1)
  else t L+3*L.ordinary+9*(b.val-L.ordinary-1)

theorem block_cases (L : Layout) (b : Block L) :
    b=anchorBlock L ∨ isOrdinary L b ∨
      (L.ordinary<b.val ∧ b.val<L.ordinary+L.full+1) ∨ b=residualBlock L := by
  have H := b.isLt
  change b.val<L.ordinary+L.full+2 at H
  by_cases h0 : b.val=0
  · exact Or.inl (Fin.ext h0)
  · right
    by_cases h1 : b.val≤ L.ordinary
    · exact Or.inl ⟨by omega,h1⟩
    · right
      by_cases h2 : b.val<L.ordinary+L.full+1
      · exact Or.inl ⟨by omega,h2⟩
      · exact Or.inr (Fin.ext (by dsimp [residualBlock]; omega))

theorem start_bound (L : Layout) (b : Block L) :
    coordStart L b+bw L b ≤ width L ∧ markStart L b+bm L b ≤ marks L := by
  rcases block_cases L b with rfl|ho|hf|rfl
  · have hc : coordStart L (anchorBlock L)=0 := rfl
    have hm : markStart L (anchorBlock L)=0 := rfl
    have hw : bw L (anchorBlock L)=h L := rfl
    have ht : bm L (anchorBlock L)=t L := rfl
    simp only [hc,hm,hw,ht,zero_add]
    unfold width marks
    omega
  · have hn : b.val≠0 := Nat.ne_of_gt ho.1
    have hO := ho.2
    simp only [coordStart,markStart,bw,bm,if_neg hn,if_pos ho,width,marks,satellites]
    omega
  · have hO := hf.1
    have hF := hf.2
    have hn : b.val≠0 := by omega
    have ho : ¬isOrdinary L b := fun h => (not_le_of_gt hO) h.2
    have hr : b≠residualBlock L := by
      intro he
      have H : b.val=L.ordinary+L.full+1 := congrArg Fin.val he
      omega
    simp only [coordStart,markStart,bw,bm,if_neg hn,if_neg ho,if_neg hr,width,marks,satellites]
    omega
  · have hn : (residualBlock L).val≠0 := by simp [residualBlock]
    have ho : ¬isOrdinary L (residualBlock L) := by
      unfold isOrdinary
      change ¬(0<L.ordinary+L.full+1 ∧ L.ordinary+L.full+1≤ L.ordinary)
      omega
    simp only [coordStart,markStart,bw,bm,if_neg hn,if_neg ho]
    change h L+3*L.ordinary+6*(L.ordinary+L.full+1-L.ordinary-1)+2*L.residual.val≤ width L ∧
      t L+3*L.ordinary+9*(L.ordinary+L.full+1-L.ordinary-1)+3*L.residual.val≤ marks L
    unfold width marks satellites
    omega

/-- Local coordinate and mark embeddings of every actual block. -/
def coordEmbed (L : Layout) (b : Block L) : Fin (bw L b) ↪ Fin (width L) where
  toFun i := ⟨coordStart L b+i.val,by
    have H := (start_bound L b).1
    have hi := i.isLt
    omega⟩
  inj' := by intro i j H; apply Fin.ext; have h := congrArg Fin.val H; simpa using h

def markEmbed (L : Layout) (b : Block L) : Fin (bm L b) ↪ Fin (marks L) where
  toFun i := ⟨markStart L b+i.val,by
    have H := (start_bound L b).2
    have hi := i.isLt
    omega⟩
  inj' := by intro i j H; apply Fin.ext; have h := congrArg Fin.val H; simpa using h

@[simp] theorem coordEmbed_val (L : Layout) (b : Block L) (i : Fin (bw L b)) :
    (coordEmbed L b i).val=coordStart L b+i.val := rfl

theorem coord_owner (L : Layout) (b : Block L) (i : Fin (bw L b)) :
    blockOfCoord L (coordEmbed L b i)=b := by
  have hi := i.isLt
  have hv := coordEmbed_val L b i
  rcases block_cases L b with rfl|ho|hf|rfl
  · have hw : bw L (anchorBlock L)=h L := rfl
    have H : i.val<h L := by simpa only [hw] using hi
    have H' : (coordEmbed L (anchorBlock L) i).val<h L := by
      rw [hv]
      change 0+i.val<h L
      omega
    unfold blockOfCoord
    split
    · rfl
    · contradiction
  · have hn : b.val≠0 := Nat.ne_of_gt ho.1
    have hO := ho.2
    have H : i.val<3 := by simpa only [bw,if_neg hn,if_pos ho] using hi
    have hv' : (coordEmbed L b i).val=h L+3*(b.val-1)+i.val := by
      rw [hv,coordStart,if_neg hn,if_pos ho]
    unfold blockOfCoord
    split
    · omega
    · split
      · apply Fin.ext
        change 1+((coordEmbed L b i).val-h L)/3=b.val
        omega
      · omega
  · have hO := hf.1
    have hF := hf.2
    have hn : b.val≠0 := by omega
    have ho : ¬isOrdinary L b := fun h => (not_le_of_gt hO) h.2
    have hr : b≠residualBlock L := by
      intro he
      have H : b.val=L.ordinary+L.full+1 := congrArg Fin.val he
      omega
    have H : i.val<6 := by simpa only [bw,if_neg hn,if_neg ho,if_neg hr] using hi
    have hv' : (coordEmbed L b i).val=h L+3*L.ordinary+6*(b.val-L.ordinary-1)+i.val := by
      rw [hv,coordStart,if_neg hn,if_neg ho]
    unfold blockOfCoord
    split
    · omega
    · split
      · omega
      · split
        · apply Fin.ext
          change L.ordinary+1+((coordEmbed L b i).val-h L-3*L.ordinary)/6=b.val
          omega
        · omega
  · have hn : (residualBlock L).val≠0 := by simp [residualBlock]
    have ho : ¬isOrdinary L (residualBlock L) := by
      unfold isOrdinary
      change ¬(0<L.ordinary+L.full+1 ∧ L.ordinary+L.full+1≤ L.ordinary)
      omega
    have hv' : (coordEmbed L (residualBlock L) i).val=h L+3*L.ordinary+6*L.full+i.val := by
      rw [hv,coordStart,if_neg hn,if_neg ho]
      change h L+3*L.ordinary+6*(L.ordinary+L.full+1-L.ordinary-1)+i.val=_
      omega
    unfold blockOfCoord
    split
    · omega
    · split
      · omega
      · split
        · omega
        · rfl

@[simp] theorem markEmbed_val (L : Layout) (b : Block L) (i : Fin (bm L b)) :
    (markEmbed L b i).val=markStart L b+i.val := rfl

theorem mark_owner (L : Layout) (b : Block L) (i : Fin (bm L b)) :
    blockOfMark L (markEmbed L b i)=b := by
  have hi := i.isLt
  have hv := markEmbed_val L b i
  rcases block_cases L b with rfl|ho|hf|rfl
  · have hm : bm L (anchorBlock L)=t L := rfl
    have H : i.val<t L := by simpa only [hm] using hi
    have H' : (markEmbed L (anchorBlock L) i).val<t L := by
      rw [hv]
      change 0+i.val<t L
      omega
    unfold blockOfMark
    split
    · rfl
    · contradiction
  · have hn : b.val≠0 := Nat.ne_of_gt ho.1
    have hO := ho.2
    have H : i.val<3 := by simpa only [bm,if_neg hn,if_pos ho] using hi
    have hv' : (markEmbed L b i).val=t L+3*(b.val-1)+i.val := by
      rw [hv,markStart,if_neg hn,if_pos ho]
    unfold blockOfMark
    split
    · omega
    · split
      · apply Fin.ext
        change 1+((markEmbed L b i).val-t L)/3=b.val
        omega
      · omega
  · have hO := hf.1
    have hF := hf.2
    have hn : b.val≠0 := by omega
    have ho : ¬isOrdinary L b := fun h => (not_le_of_gt hO) h.2
    have hr : b≠residualBlock L := by
      intro he
      have H : b.val=L.ordinary+L.full+1 := congrArg Fin.val he
      omega
    have H : i.val<9 := by simpa only [bm,if_neg hn,if_neg ho,if_neg hr] using hi
    have hv' : (markEmbed L b i).val=t L+3*L.ordinary+9*(b.val-L.ordinary-1)+i.val := by
      rw [hv,markStart,if_neg hn,if_neg ho]
    unfold blockOfMark
    split
    · omega
    · split
      · omega
      · split
        · apply Fin.ext
          change L.ordinary+1+((markEmbed L b i).val-t L-3*L.ordinary)/9=b.val
          omega
        · omega
  · have hn : (residualBlock L).val≠0 := by simp [residualBlock]
    have ho : ¬isOrdinary L (residualBlock L) := by
      unfold isOrdinary
      change ¬(0<L.ordinary+L.full+1 ∧ L.ordinary+L.full+1≤ L.ordinary)
      omega
    have hv' : (markEmbed L (residualBlock L) i).val=t L+3*L.ordinary+9*L.full+i.val := by
      rw [hv,markStart,if_neg hn,if_neg ho]
      change t L+3*L.ordinary+9*(L.ordinary+L.full+1-L.ordinary-1)+i.val=_
      omega
    unfold blockOfMark
    split
    · omega
    · split
      · omega
      · split
        · omega
        · rfl

/-- A common prefix rank target reduces to the signed sector budget
of the original paper. This is only the arithmetic, not a claim
that arbitrary tile ranks have been realized. -/
theorem square_budget (L : Layout) :
    (3*(width L:ℤ)^2-(marks L:ℤ)*(2*(width L:ℤ)+1))=
      SatelliteSectorBudget.earlier (h L) (t L) L.ordinary L.full L.residual.val 0 0+
      SatelliteSectorBudget.joint (h L) (t L) L.residual.val 0 := by
  have H := SatelliteSectorBudget.budget (h L) (t L) L.ordinary L.full L.residual.val
    0 0 (compatibility L)
  dsimp only at H
  push_cast [width,marks,satellites]
  push_cast [h,t,anchorWidth,anchorMarks] at H
  nlinarith only [H]


end ResearchVerification.Friedland.SquareH2.SatelliteSquareLayout

end

-- ResearchVerification.Friedland.SquareH2.SatelliteSquareSupport
section



/-! Literal triangular support of the perturbed square satellite
matrix. The local tile projections are taken from one actual
matrix. A satellite-to-anchor tail can only move a column into
its own or a later sector. No derivative is treated as a free
extra tensor column. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSquareSupport

open Matrix MvPolynomial SatelliteSquareLayout
open scoped Nat BigOperators Classical

/-- Ordered sector indices. Ordinary off-anchor tiles come first,
then the ordinary/anchor crosses, then the full satellite jets,
and finally the anchor/residual joint sector. -/
def early (N i j : ℕ) := i*N+j
def late (N i j : ℕ) := N*N+early N i j
def jet (N i : ℕ) := 2*N*N+i

def home (N k i j : ℕ) : ℕ :=
  if i=0 then
    if j=0 then jet N (N-1)
    else if k < j then jet N j else late N i j
  else if j=0 then
    if k < i then jet N i else late N i j
  else if i=j ∧ k < i then jet N i else early N i j

theorem early_lt (N i j : ℕ) (hi : i < N) (hj : j < N) :
    early N i j < N*N := by
  unfold early
  calc
    i*N+j < (i+1)*N := by rw [Nat.add_mul,one_mul]; omega
    _ ≤ N*N := Nat.mul_le_mul_right N (by omega)

theorem late_lt (N i j : ℕ) (hi : i < N) (hj : j < N) :
    late N i j < jet N 0 := by
  have H := early_lt N i j hi hj
  simp only [late,jet,Nat.mul_assoc,add_zero]
  omega

theorem early_le_jet (N i j z : ℕ) (hi : i < N) (hj : j < N) :
    early N i j ≤ jet N z := by
  have H := early_lt N i j hi hj
  simp only [jet,Nat.mul_assoc]
  omega

theorem home_bound (N k i j : ℕ) (hi : i < N) (hj : j < N) :
    home N k i j ≤ jet N (N-1) := by
  have h₁ := early_lt N i j hi hj
  unfold home
  split_ifs <;> simp only [jet,late,Nat.mul_assoc] at * <;> omega

/-- Moving one satellite factor to the anchor cannot move the
literal tangent column to an earlier sector. -/
theorem move_left (N k i j : ℕ) (hi : i < N) (hj : j < N) (hk : k < i) :
    home N k i j ≤ home N k 0 j := by
  have hi0 : i ≠ 0 := by omega
  by_cases hj0 : j=0
  · subst j
    rw [show home N k i 0 = jet N i by simp [home,hi0,hk],
      show home N k 0 0 = jet N (N-1) by simp [home]]
    unfold jet
    omega
  · by_cases hij : i=j
    · subst j
      simp [home,hi0,hk]
    · have hleft : home N k i j = early N i j := by
        simp [home,hi0,hj0,hij]
      rw [hleft]
      by_cases hjk : k < j
      · rw [show home N k 0 j = jet N j by simp [home,hj0,hjk]]
        exact early_le_jet N i j j hi hj
      · rw [show home N k 0 j = late N 0 j by simp [home,hj0,hjk]]
        have he := early_lt N i j hi hj
        unfold late
        omega

theorem move_right (N k i j : ℕ) (hi : i < N) (hj : j < N) (hk : k < j) :
    home N k i j ≤ home N k i 0 := by
  have hj0 : j ≠ 0 := by omega
  by_cases hi0 : i=0
  · subst i
    rw [show home N k 0 j = jet N j by simp [home,hj0,hk],
      show home N k 0 0 = jet N (N-1) by simp [home]]
    unfold jet
    omega
  · by_cases hij : i=j
    · subst i
      simp [home,hj0,hk]
    · have hleft : home N k i j = early N i j := by
        simp [home,hi0,hj0,hij]
      rw [hleft]
      by_cases hik : k < i
      · rw [show home N k i 0 = jet N i by simp [home,hi0,hik]]
        exact early_le_jet N i j i hi hj
      · rw [show home N k i 0 = late N i 0 by simp [home,hi0,hik]]
        have he := early_lt N i j hi hj
        unfold late
        omega

def sectorCount (L : Layout) : ℕ := jet (blocks L) (blocks L-1)+1

def sector (L : Layout) (i j : Block L) : Fin (sectorCount L) :=
  ⟨home (blocks L) L.ordinary i.val j.val,by
    have H := home_bound (blocks L) L.ordinary i.val j.val i.isLt j.isLt
    unfold sectorCount
    omega⟩

/-- An actual nonzero long coordinate is either on its original
macro block or on the anchor tail of a satellite mark. -/
def Move (L : Layout) (p q : Block L) : Prop :=
  q=p ∨ (isSatellite L p ∧ q=anchorBlock L)

theorem sector_mono (L : Layout) (i j i' j' : Block L)
    (hi : Move L i i') (hj : Move L j j') :
    sector L i j ≤ sector L i' j' := by
  have hleft : sector L i j ≤ sector L i' j := by
    rcases hi with rfl|⟨hs,rfl⟩
    · exact le_rfl
    · exact move_left (blocks L) L.ordinary i.val j.val i.isLt j.isLt hs
  have hright : sector L i' j ≤ sector L i' j' := by
    rcases hj with rfl|⟨hs,rfl⟩
    · exact le_rfl
    · exact move_right (blocks L) L.ordinary i'.val j.val i'.isLt j.isLt hs
  exact hleft.trans hright

/-- In the square case both long axes use the same actual coordinate
partition. The source type records one point per original mark. -/
abbrev Rows (L : Layout) := Fin 3 × Fin (width L) × Fin (width L)
abbrev OwnCol (L : Layout) :=
  Fin (marks L) × (Fin 3 ⊕ (Fin (width L) ⊕ Fin (width L)))

def rowHome (L : Layout) (q : Rows L) : Fin (sectorCount L) :=
  sector L (blockOfCoord L q.2.1) (blockOfCoord L q.2.2)

def ownHome (L : Layout) (c : OwnCol L) : Fin (sectorCount L) :=
  match c with
  | (p,.inl _) => sector L (blockOfMark L p) (blockOfMark L p)
  | (p,.inr (.inl j)) => sector L (blockOfCoord L j) (blockOfMark L p)
  | (p,.inr (.inr j)) => sector L (blockOfMark L p) (blockOfCoord L j)

variable {R : Type*} [CommSemiring R]

/-- This is an actual supported tangent arm over the scalar or
polynomial ring, rather than a matrix of independent entries. -/
def ownEntry (L : Layout) (x : Fin (marks L) → Fin 3 → R)
    (y z : Fin (marks L) → Fin (width L) → R)
    (q : Rows L) (c : OwnCol L) : R :=
  match c with
  | (p,.inl i) => if i=q.1 then y p q.2.1*z p q.2.2 else 0
  | (p,.inr (.inl j)) => if j=q.2.1 then x p q.1*z p q.2.2 else 0
  | (p,.inr (.inr j)) => if j=q.2.2 then x p q.1*y p q.2.1 else 0

def Supported (L : Layout) (y : Fin (marks L) → Fin (width L) → R) : Prop :=
  ∀ p i,¬Move L (blockOfMark L p) (blockOfCoord L i) → y p i=0

theorem own_zero_before (L : Layout) (x : Fin (marks L) → Fin 3 → R)
    (y z : Fin (marks L) → Fin (width L) → R)
    (hy : Supported L y) (hz : Supported L z)
    (q : Rows L) (c : OwnCol L) (h : rowHome L q < ownHome L c) :
    ownEntry L x y z q c=0 := by
  classical
  rcases c with ⟨p,l|j|k⟩
  · by_cases hy' : Move L (blockOfMark L p) (blockOfCoord L q.2.1)
    · by_cases hz' : Move L (blockOfMark L p) (blockOfCoord L q.2.2)
      · exact (not_lt_of_ge (sector_mono L _ _ _ _ hy' hz') h).elim
      · simp [ownEntry,hz p _ hz']
    · simp [ownEntry,hy p _ hy']
  · by_cases he : j=q.2.1
    · subst j
      by_cases hz' : Move L (blockOfMark L p) (blockOfCoord L q.2.2)
      · exact (not_lt_of_ge (sector_mono L _ _ _ _ (Or.inl rfl) hz') h).elim
      · simp [ownEntry,hz p _ hz']
    · simp [ownEntry,he]
  · by_cases he : k=q.2.2
    · subst k
      by_cases hy' : Move L (blockOfMark L p) (blockOfCoord L q.2.1)
      · exact (not_lt_of_ge (sector_mono L _ _ _ _ hy' (Or.inl rfl)) h).elim
      · simp [ownEntry,hy p _ hy']
    · simp [ownEntry,he]

/-- Probe supports for a pure cross, or the anchor-plus-satellite
jet block. Both use the same Move condition. -/
def ProbeAllowed (L : Layout) (i : Block L) (y : Fin (width L) → R) : Prop :=
  ∀ j,¬Move L i (blockOfCoord L j) → y j=0

theorem probe_zero_before (L : Layout) (i j : Block L)
    (y z : Fin (width L) → R)
    (hy : ProbeAllowed L i y) (hz : ProbeAllowed L j z)
    (p q : Fin (width L))
    (h : sector L (blockOfCoord L p) (blockOfCoord L q) < sector L i j) :
    y p*z q=0 := by
  classical
  by_cases h₁ : Move L i (blockOfCoord L p)
  · by_cases h₂ : Move L j (blockOfCoord L q)
    · exact (not_lt_of_ge (sector_mono L _ _ _ _ h₁ h₂) h).elim
    · rw [hz q h₂,mul_zero]
  · rw [hy p h₁,zero_mul]

/-- The actual global matrix with E first-only pairs, each assigned
to a source pair of macro blocks. -/
abbrev Col (L : Layout) (E : ℕ) := OwnCol L ⊕ (Fin E × Fin 3)

def actual (L : Layout) (E : ℕ) (x : Fin (marks L) → Fin 3 → R)
    (y z : Fin (marks L) → Fin (width L) → R)
    (u v : Fin E → Fin (width L) → R) : Matrix (Rows L) (Col L E) R :=
  fun q c => match c with
  | .inl c => ownEntry L x y z q c
  | .inr (p,l) => if l=q.1 then u p q.2.1*v p q.2.2 else 0

def colHome (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (c : Col L E) : Fin (sectorCount L) :=
  match c with
  | .inl c => ownHome L c
  | .inr (p,_) => sector L (a p) (b p)

theorem actual_zero_before (L : Layout) (E : ℕ)
    (x : Fin (marks L) → Fin 3 → R)
    (y z : Fin (marks L) → Fin (width L) → R)
    (u v : Fin E → Fin (width L) → R)
    (a b : Fin E → Block L)
    (hy : Supported L y) (hz : Supported L z)
    (hu : ∀ p,ProbeAllowed L (a p) (u p))
    (hv : ∀ p,ProbeAllowed L (b p) (v p))
    (q : Rows L) (c : Col L E) (h : rowHome L q < colHome L E a b c) :
    actual L E x y z u v q c=0 := by
  rcases c with c|⟨p,l⟩
  · exact own_zero_before L x y z hy hz q c h
  · have H := probe_zero_before L (a p) (b p) (u p) (v p)
        (hu p) (hv p) q.2.1 q.2.2 h
    simp [actual,H]

section Rank

variable {Q D P : Type} [Fintype Q] [Fintype D]

abbrev Fiber {T : Type} {n : ℕ} (f : T → Fin n) (i : Fin n) := {q : T // f q=i}

noncomputable def tile {n : ℕ}
    (M : Matrix Q D (MvPolynomial P ℂ)) (rh : Q → Fin n) (ch : D → Fin n)
    (i : Fin n) :
    Matrix (Fiber rh i) (Fiber ch i) (MvPolynomial P ℂ) :=
  M.submatrix Subtype.val Subtype.val

/-- Actual indexed row/column sectors, without treating the diagonal
tiles as independently chosen matrices. This consumes any proven
tile ranks on the SAME underlying polynomial matrix. -/
theorem rank_of_homes {n : ℕ}
    (M : Matrix Q D (MvPolynomial P ℂ)) (rh : Q → Fin n) (ch : D → Fin n)
    (k : Fin n → ℕ)
    (hz : ∀ q c,rh q < ch c → M q c=0)
    (hlocal : ∀ i,∃ x : P → ℂ,k i ≤((tile M rh ch i).map (eval x)).rank) :
    ∃ x : P → ℂ,(∑ i,k i) ≤(M.map (eval x)).rank := by
  classical
  let I (i : Fin n) := Fiber rh i
  let U (i : Fin n) := Fiber ch i
  let (i : Fin n) : Fintype (I i) := inferInstanceAs (Fintype (Fiber rh i))
  let (i : Fin n) : Fintype (U i) := inferInstanceAs (Fintype (Fiber ch i))
  let N : Matrix (Σ i,I i) (Σ i,U i) (MvPolynomial P ℂ) :=
    M.submatrix (fun p => p.2.val) (fun p => p.2.val)
  have hzero (b d : Fin n) (hbd : b < d) (i : I b) (j : U d) :
      N ⟨b,i⟩ ⟨d,j⟩=0 := by
    apply hz
    rw [i.property,j.property]
    exact hbd
  obtain ⟨A,hA,hgood⟩ := SatelliteOrderedPrefixAssembly.common_prefix_rank
    (T:=Unit) (fun _ => I) (fun _ => U) (fun _ => N) (fun _ => k)
    (fun _ => hzero) (fun _ i => hlocal i)
  have hex : ∃ x : P → ℂ,eval x A≠0 := by
    by_contra! h
    apply hA
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hex
  have H := hgood x hx ()
  refine ⟨x,H.trans ?_⟩
  exact Matrix.rank_submatrix_le (M.map (eval x))
    (fun p : Σ i,I i => p.2.val) (fun p : Σ i,U i => p.2.val)

end Rank


end ResearchVerification.Friedland.SquareH2.SatelliteSquareSupport

end

-- ResearchVerification.Friedland.SquareH2.SatelliteGlobalFamily
section


/-! A single polynomial family of the original full tangent arms.
The row and column sectors are those of the square satellite layout.
All allowed factor coordinates are independent variables; coordinates
outside the required support are literal zeros. Each finite witness
will specialize this SAME family, not a freely specified matrix. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteGlobalFamily

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open scoped BigOperators Classical

abbrev Mark (L : Layout) := Fin (marks L)
abbrev Coord (L : Layout) := Fin (width L)
abbrev Param (L : Layout) (E : ℕ) :=
  (Mark L × (Fin 3 ⊕ (Coord L ⊕ Coord L))) ⊕
    (Fin E × (Coord L ⊕ Coord L))

noncomputable def xp (L : Layout) (E : ℕ) (p : Mark L) (l : Fin 3) :
    MvPolynomial (Param L E) ℂ :=
  X (.inl (p,.inl l))

noncomputable def yp (L : Layout) (E : ℕ) (p : Mark L) (i : Coord L) :
    MvPolynomial (Param L E) ℂ :=
  if Move L (blockOfMark L p) (blockOfCoord L i) then
    X (.inl (p,.inr (.inl i))) else 0

noncomputable def zp (L : Layout) (E : ℕ) (p : Mark L) (i : Coord L) :
    MvPolynomial (Param L E) ℂ :=
  if Move L (blockOfMark L p) (blockOfCoord L i) then
    X (.inl (p,.inr (.inr i))) else 0

noncomputable def up (L : Layout) (E : ℕ) (a : Fin E → Block L)
    (p : Fin E) (i : Coord L) : MvPolynomial (Param L E) ℂ :=
  if Move L (a p) (blockOfCoord L i) then X (.inr (p,.inl i)) else 0

noncomputable def vp (L : Layout) (E : ℕ) (b : Fin E → Block L)
    (p : Fin E) (i : Coord L) : MvPolynomial (Param L E) ℂ :=
  if Move L (b p) (blockOfCoord L i) then X (.inr (p,.inr i)) else 0

noncomputable def matrix (L : Layout) (E : ℕ) (a b : Fin E → Block L) :
    Matrix (Rows L) (Col L E) (MvPolynomial (Param L E) ℂ) :=
  actual L E (xp L E) (yp L E) (zp L E) (up L E a) (vp L E b)

theorem zero_before (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (q : Rows L) (c : Col L E) (H : rowHome L q < colHome L E a b c) :
    matrix L E a b q c=0 := by
  classical
  apply actual_zero_before L E (xp L E) (yp L E) (zp L E)
    (up L E a) (vp L E b) a b
  · intro p i hp
    simp [yp,hp]
  · intro p i hp
    simp [zp,hp]
  · intro p i hp
    simp [up,hp]
  · intro p i hp
    simp [vp,hp]
  · exact H

def pack (L : Layout) (E : ℕ) (x : Mark L → Fin 3 → ℂ)
    (y z : Mark L → Coord L → ℂ) (u v : Fin E → Coord L → ℂ) :
    Param L E → ℂ
  | .inl (p,.inl l) => x p l
  | .inl (p,.inr (.inl i)) => y p i
  | .inl (p,.inr (.inr i)) => z p i
  | .inr (p,.inl i) => u p i
  | .inr (p,.inr i) => v p i

/-- The explicit factor tuple is realized in the shared family if
its nonzero entries satisfy the actual support restrictions. -/
theorem eval_pack (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (x : Mark L → Fin 3 → ℂ) (y z : Mark L → Coord L → ℂ)
    (u v : Fin E → Coord L → ℂ)
    (hy : Supported L y) (hz : Supported L z)
    (hu : ∀ p,ProbeAllowed L (a p) (u p))
    (hv : ∀ p,ProbeAllowed L (b p) (v p)) :
    (matrix L E a b).map (eval (pack L E x y z u v))=
      actual L E x y z u v := by
  classical
  let w := pack L E x y z u v
  have hx' (p : Mark L) (i : Fin 3) : eval w (xp L E p i)=x p i := by
    simp [w,xp,pack]
  have hy' (p : Mark L) (i : Coord L) : eval w (yp L E p i)=y p i := by
    by_cases h : Move L (blockOfMark L p) (blockOfCoord L i)
    · simp [yp,h,w,pack]
    · simp [yp,h,hy p i h]
  have hz' (p : Mark L) (i : Coord L) : eval w (zp L E p i)=z p i := by
    by_cases h : Move L (blockOfMark L p) (blockOfCoord L i)
    · simp [zp,h,w,pack]
    · simp [zp,h,hz p i h]
  have hu' (p : Fin E) (i : Coord L) : eval w (up L E a p i)=u p i := by
    by_cases h : Move L (a p) (blockOfCoord L i)
    · simp [up,h,w,pack]
    · simp [up,h,hu p i h]
  have hv' (p : Fin E) (i : Coord L) : eval w (vp L E b p i)=v p i := by
    by_cases h : Move L (b p) (blockOfCoord L i)
    · simp [vp,h,w,pack]
    · simp [vp,h,hv p i h]
  change (matrix L E a b).map (eval w)=_
  ext q c
  rcases c with ⟨p,l|i|i⟩|⟨p,l⟩
  · by_cases H : l=q.1 <;>
      simp [matrix,actual,ownEntry,Matrix.map_apply,H,hy',hz']
  · by_cases H : i=q.2.1 <;>
      simp [matrix,actual,ownEntry,Matrix.map_apply,H,hx',hz']
  · by_cases H : i=q.2.2 <;>
      simp [matrix,actual,ownEntry,Matrix.map_apply,H,hx',hy']
  · by_cases H : l=q.1 <;>
      simp [matrix,actual,Matrix.map_apply,H,hu',hv']

/-- Every scalar specialization of the common family is an original
mixed tangent matrix with the displayed (possibly supported) factors. -/
theorem eval_matrix (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (w : Param L E → ℂ) :
    (matrix L E a b).map (eval w)=
      actual L E (fun p l => eval w (xp L E p l))
        (fun p i => eval w (yp L E p i)) (fun p i => eval w (zp L E p i))
        (fun p i => eval w (up L E a p i)) (fun p i => eval w (vp L E b p i)) := by
  classical
  ext q c
  rcases c with ⟨p,l|i|i⟩|⟨p,l⟩
  · by_cases H : l=q.1 <;> simp [matrix,actual,ownEntry,Matrix.map_apply,H]
  · by_cases H : i=q.2.1 <;> simp [matrix,actual,ownEntry,Matrix.map_apply,H]
  · by_cases H : i=q.2.2 <;> simp [matrix,actual,ownEntry,Matrix.map_apply,H]
  · by_cases H : l=q.1 <;> simp [matrix,actual,Matrix.map_apply,H]

/-- Extend a local table to actual labels without adding any labels.
All off-image values are zero. The output type can be a function
space, so two independent label axes can be extended successively. -/
noncomputable def extend {A B V : Type} [Zero V] (e : A ↪ B)
    (f : A → V) (b : B) : V :=
  if h : ∃ a,e a=b then f (Classical.choose h) else 0

theorem extend_apply {A B V : Type} [Zero V] (e : A ↪ B)
    (f : A → V) (a : A) : extend e f (e a)=f a := by
  classical
  have h : ∃ j,e j=e a := ⟨a,rfl⟩
  unfold extend
  rw [dif_pos h,e.injective (Classical.choose_spec h)]

theorem extend_zero {A B V : Type} [Zero V] (e : A ↪ B)
    (f : A → V) (b : B) (h : ∀ a,e a=b → f a=0) :
    extend e f b=0 := by
  classical
  unfold extend
  split
  · exact h _ (Classical.choose_spec ‹∃ a,e a=b›)
  · rfl

noncomputable def extend2 {A B C D : Type} (e : A ↪ B) (f : C ↪ D)
    (g : A → C → ℂ) : B → D → ℂ :=
  extend e (fun a => extend f (g a))

theorem extend2_apply {A B C D : Type} (e : A ↪ B) (f : C ↪ D)
    (g : A → C → ℂ) (a : A) (c : C) :
    extend2 e f g (e a) (f c)=g a c := by
  simp only [extend2,extend_apply]

theorem extend2_zero {A B C D : Type} (e : A ↪ B) (f : C ↪ D)
    (g : A → C → ℂ) (b : B) (d : D)
    (h : ∀ a c,e a=b → f c=d → g a c=0) :
    extend2 e f g b d=0 := by
  classical
  by_cases h₁ : ∃ a,e a=b
  · have he : b=e (Classical.choose h₁) := (Classical.choose_spec h₁).symm
    rw [he]
    unfold extend2
    rw [extend_apply]
    apply extend_zero
    intro c hc
    exact h _ c (Classical.choose_spec h₁) hc
  · have he : extend e (fun a => extend f (g a)) b=0 :=
      extend_zero e _ b (fun a ha => (h₁ ⟨a,ha⟩).elim)
    change extend e (fun a => extend f (g a)) b d=0
    rw [he]
    rfl

/-- Lift a local matrix whose rows and columns have a fixed actual
home. This is a submatrix of one common polynomial family. -/
theorem tile_rank_of_entries (L : Layout) (E : ℕ)
    (a b : Fin E → Block L) (i : Fin (sectorCount L))
    {Q U : Type} [Fintype Q] [Fintype U]
    (rr : Q → Rows L) (cc : U → Col L E)
    (hr : ∀ q,rowHome L (rr q)=i)
    (hc : ∀ c,colHome L E a b (cc c)=i)
    (w : Param L E → ℂ) (A : Matrix Q U ℂ)
    (he : ∀ q c,(matrix L E a b).map (eval w) (rr q) (cc c)=A q c) :
    A.rank ≤((tile (matrix L E a b) (rowHome L) (colHome L E a b) i).map (eval w)).rank := by
  classical
  let B := (tile (matrix L E a b) (rowHome L) (colHome L E a b) i).map (eval w)
  let r' (q : Q) : Fiber (rowHome L) i := ⟨rr q,hr q⟩
  let c' (c : U) : Fiber (colHome L E a b) i := ⟨cc c,hc c⟩
  have H : B.submatrix r' c'=A := by
    ext q c
    exact he q c
  rw [← H]
  exact Matrix.rank_submatrix_le B r' c'

/-- Combine independently witnessed rank conditions only after
placing every tile in the common actual family. -/
theorem global_rank (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (k : Fin (sectorCount L) → ℕ)
    (h : ∀ i,∃ w : Param L E → ℂ,
      k i ≤((tile (matrix L E a b) (rowHome L) (colHome L E a b) i).map (eval w)).rank) :
    ∃ w : Param L E → ℂ,(∑ i,k i) ≤((matrix L E a b).map (eval w)).rank :=
  rank_of_homes (matrix L E a b) (rowHome L) (colHome L E a b) k
    (zero_before L E a b) h


end ResearchVerification.Friedland.SquareH2.SatelliteGlobalFamily

end

-- ResearchVerification.Friedland.SquareH2.SatelliteProbeAllocation
section


/-! Exact ordered probe allocation. Each early sector consumes a
whole number of three-dimensional radial pairs. Only the last
joint sector may waste one or two radial directions. The assigned
labels are disjoint subintervals of the ORIGINAL Fin E. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteProbeAllocation

open SatelliteSquareLayout SatelliteSquareSupport
open scoped BigOperators Nat Classical

def cumulativeCount (cap : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i,cap j

theorem prefix_zero (cap : ℕ → ℕ) : cumulativeCount cap 0=0 := by
  simp [cumulativeCount]

theorem prefix_succ (cap : ℕ → ℕ) (i : ℕ) :
    cumulativeCount cap (i+1)=cumulativeCount cap i+cap i := by
  simp only [cumulativeCount,Finset.sum_range_succ]

theorem prefix_mono (cap : ℕ → ℕ) : Monotone (cumulativeCount cap) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [prefix_succ]
  omega

def start (cap : ℕ → ℕ) (E i : ℕ) : ℕ := min E (cumulativeCount cap i)

def count (cap : ℕ → ℕ) (E i : ℕ) : ℕ :=
  min (E-cumulativeCount cap i) (cap i)

theorem start_mono (cap : ℕ → ℕ) (E : ℕ) : Monotone (start cap E) := by
  intro i j hij
  exact min_le_min le_rfl (prefix_mono cap hij)

theorem start_succ (cap : ℕ → ℕ) (E i : ℕ) :
    start cap E i+count cap E i=start cap E (i+1) := by
  unfold start count
  rw [prefix_succ]
  omega

theorem count_le (cap : ℕ → ℕ) (E i : ℕ) : count cap E i ≤ cap i :=
  Nat.min_le_right _ _

theorem sum_count (cap : ℕ → ℕ) (E n : ℕ) :
    (∑ i ∈ Finset.range n,count cap E i)=start cap E n := by
  induction n with
  | zero => simp [start,cumulativeCount]
  | succ n ih => rw [Finset.sum_range_succ,ih,start_succ]

theorem sum_count_le (cap : ℕ → ℕ) (E n : ℕ) :
    (∑ i ∈ Finset.range n,count cap E i) ≤ E := by
  rw [sum_count]
  exact Nat.min_le_left _ _

/-- The actual external labels, selected in their prescribed order. -/
def embed (cap : ℕ → ℕ) (E i : ℕ) : Fin (count cap E i) ↪ Fin E where
  toFun p := ⟨start cap E i+p.val,by
    have H := start_succ cap E i
    have H' : start cap E (i+1) ≤ E := Nat.min_le_left _ _
    have hp := p.isLt
    omega⟩
  inj' := by
    intro p q H
    apply Fin.ext
    have h := congrArg Fin.val H
    change start cap E i+p.val=start cap E i+q.val at h
    omega

theorem embed_lt (cap : ℕ → ℕ) (E i j : ℕ) (hij : i < j)
    (p : Fin (count cap E i)) (q : Fin (count cap E j)) :
    (embed cap E i p).val <(embed cap E j q).val := by
  have H := start_succ cap E i
  have H' := start_mono cap E (show i+1 ≤ j by omega)
  have hp := p.isLt
  change start cap E i+p.val < start cap E j+q.val
  omega

/-- All selected labels are distinct across sector boundaries too. -/
def combined (cap : ℕ → ℕ) (E n : ℕ) :
    (Σ i : Fin n,Fin (count cap E i.val)) ↪ Fin E where
  toFun q := embed cap E q.1.val q.2
  inj' := by
    rintro ⟨i,p⟩ ⟨j,q⟩ H
    have hij : i=j := by
      by_contra h
      rcases lt_or_gt_of_ne h with h₁|h₂
      · have hc := embed_lt cap E i.val j.val h₁ p q
        exact (ne_of_lt hc) (congrArg Fin.val H)
      · have hc := embed_lt cap E j.val i.val h₂ q p
        exact (ne_of_lt hc) (congrArg Fin.val H).symm
    subst j
    have hp : p=q := (embed cap E i.val).injective H
    subst q
    rfl

/-- Assign one source block per sector to each selected original
label. Any unused excess label is assigned the anchor and can be
specialized to zero. -/
noncomputable def source (L : Layout) (cap : ℕ → ℕ) (E n : ℕ)
    (a : Fin n → Block L) (p : Fin E) : Block L :=
  if h : ∃ q : Σ i : Fin n,Fin (count cap E i.val),
    combined cap E n q=p then a (Classical.choose h).1
  else anchorBlock L

theorem source_embed (L : Layout) (cap : ℕ → ℕ) (E n : ℕ)
    (a : Fin n → Block L) (i : Fin n) (p : Fin (count cap E i.val)) :
    source L cap E n a (embed cap E i.val p)=a i := by
  classical
  have h : ∃ q : Σ i : Fin n,Fin (count cap E i.val),
      combined cap E n q=embed cap E i.val p := ⟨⟨i,p⟩,rfl⟩
  unfold source
  rw [dif_pos h]
  have H : Classical.choose h=(⟨i,p⟩ : Σ i : Fin n,Fin (count cap E i.val)) :=
    (combined cap E n).injective (Classical.choose_spec h)
  rw [H]

/-- The cumulativeCount rank gain in all earlier sectors plus the final
joint sector equals the optimal original three-arm cumulativeCount gain.
Earlier capacities are whole radial-pair counts, not row counts. -/
theorem exact_gain (cap : ℕ → ℕ) (E n J : ℕ) :
    3*(∑ i ∈ Finset.range n,count cap E i)+
      min (3*(E-cumulativeCount cap n)) J=
      min (3*E) (3*cumulativeCount cap n+J) := by
  rw [sum_count]
  exact (SatelliteSectorBudget.prefix_capacity E (cumulativeCount cap n) J).symm

/-- The last joint sector has capacity ceil(J/3).
No unused suffix contributes rank beyond the actual row count. -/
theorem final_gain (cap : ℕ → ℕ) (E n J : ℕ) (hcap : cap n=(J+2)/3) :
    min (3*count cap E n) J=min (3*(E-cumulativeCount cap n)) J := by
  unfold count
  rw [hcap]
  omega

theorem allocated_gain (cap : ℕ → ℕ) (E n J : ℕ) (hcap : cap n=(J+2)/3) :
    3*(∑ i ∈ Finset.range n,count cap E i)+min (3*count cap E n) J=
      min (3*E) (3*cumulativeCount cap n+J) := by
  rw [final_gain cap E n J hcap,exact_gain]


end ResearchVerification.Friedland.SquareH2.SatelliteProbeAllocation

end

-- ResearchVerification.Friedland.SquareH2.SatelliteSectorAccounting
section


/-! The exact global rank accounting for the square overmark proof.
Charges are SIGNED before grouping: an individual satellite diagonal
can have negative expected corank. The jet sector includes both its
anchor crosses before conversion to naturals. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSectorAccounting

open SatelliteSquareLayout SatelliteSquareSupport
open scoped BigOperators Nat

abbrev Pair (L : Layout) := Block L × Block L
abbrev Sector (L : Layout) := Fin (sectorCount L)

theorem ordinary_shape (L : Layout) (q : Fin L.ordinary) :
    bw L (ordinaryBlock L q)=3 ∧ bm L (ordinaryBlock L q)=3 := by
  have hq := q.isLt
  have h0 : (ordinaryBlock L q).val≠0 := by simp [ordinaryBlock]
  have ho : isOrdinary L (ordinaryBlock L q) := by
    simp [isOrdinary,ordinaryBlock]
  simp [bw,bm,h0,ho]

theorem full_shape (L : Layout) (q : Fin L.full) :
    bw L (fullBlock L q)=6 ∧ bm L (fullBlock L q)=9 := by
  have hq := q.isLt
  have h0 : (fullBlock L q).val≠0 := by simp [fullBlock]
  have ho : ¬isOrdinary L (fullBlock L q) := by
    simp [isOrdinary,fullBlock]
    omega
  have hr : fullBlock L q≠residualBlock L := by
    intro h
    have H := congrArg Fin.val h
    simp [fullBlock,residualBlock] at H
    omega
  simp [bw,bm,h0,ho,hr]

theorem residual_shape (L : Layout) :
    bw L (residualBlock L)=2*L.residual.val ∧
      bm L (residualBlock L)=3*L.residual.val := by
  have h0 : (residualBlock L).val≠0 := by simp [residualBlock]
  have ho : ¬isOrdinary L (residualBlock L) := by
    simp [isOrdinary,residualBlock]
  simp [bw,bm,h0,ho]

/-- Exact enumeration of every macro block, including the possibly
empty residual group. This is a sum identity, not a rank estimate. -/
theorem sum_blocks {A : Type} [AddCommMonoid A] (L : Layout)
    (f : Block L → A) :
    (∑ b,f b)=f (anchorBlock L)+
      (∑ q : Fin L.ordinary,f (ordinaryBlock L q))+
      (∑ q : Fin L.full,f (fullBlock L q))+f (residualBlock L) := by
  let f' : Fin (L.ordinary+L.full+1+1) → A := fun b => f ⟨b.val,b.isLt⟩
  change (∑ b : Fin (L.ordinary+L.full+1+1),f' b)=_
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ,Fin.sum_univ_add]
  have hanchor : f' (Fin.castSucc 0)=f (anchorBlock L) := by
    rfl
  have hord (i : Fin L.ordinary) :
      f' ((Fin.castAdd L.full i).succ.castSucc)=f (ordinaryBlock L i) := by
    apply congrArg f
    apply Fin.ext
    simp [ordinaryBlock]
  have hfull (i : Fin L.full) :
      f' ((Fin.natAdd L.ordinary i).succ.castSucc)=f (fullBlock L i) := by
    change f (⟨L.ordinary+i.val+1, _⟩ : Block L)=_
    apply congrArg f
    apply Fin.ext
    simp [fullBlock]; omega
  have hres : f' (Fin.last (L.ordinary+L.full+1))=f (residualBlock L) := by
    rfl
  simp only [hanchor,hord,hfull,hres]
  abel

theorem sum_width (L : Layout) : (∑ b,bw L b)=width L := by
  rw [sum_blocks]
  simp only [show bw L (anchorBlock L)=h L from rfl,
    fun q => (ordinary_shape L q).1,fun q => (full_shape L q).1,
    (residual_shape L).1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change h L+L.ordinary*3+L.full*6+2*L.residual.val=width L
  unfold width satellites
  omega

theorem sum_marks (L : Layout) : (∑ b,bm L b)=marks L := by
  rw [sum_blocks]
  simp only [show bm L (anchorBlock L)=t L from rfl,
    fun q => (ordinary_shape L q).2,fun q => (full_shape L q).2,
    (residual_shape L).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change t L+L.ordinary*3+L.full*9+3*L.residual.val=marks L
  unfold marks satellites
  omega

def homePair (L : Layout) (p : Pair L) : Sector L :=
  sector L p.1 p.2

/-- Raw tensor rows in each ordered macro pair. -/
def rowCharge (L : Layout) (p : Pair L) : ℤ :=
  3*(bw L p.1:ℤ)*(bw L p.2:ℤ)

/-- Expected affine tangent dimension charged to this ordered pair.
The extra +1 is on the matching diagonal only. -/
def baseCharge (L : Layout) (p : Pair L) : ℤ :=
  (bm L p.1:ℤ)*(bw L p.2:ℤ)+(bm L p.2:ℤ)*(bw L p.1:ℤ)+
    (if p.1=p.2 then (bm L p.1:ℤ) else 0)

def deficitCharge (L : Layout) (p : Pair L) : ℤ :=
  rowCharge L p-baseCharge L p

noncomputable def push {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (g : A → ℤ) (b : B) : ℤ :=
  ∑ a,if f a=b then g a else 0

theorem sum_push {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (g : A → ℤ) : (∑ b,push f g b)=∑ a,g a := by
  classical
  unfold push
  rw [Finset.sum_comm]
  simp

noncomputable def rowZ (L : Layout) : Sector L → ℤ :=
  push (homePair L) (rowCharge L)

noncomputable def deficitZ (L : Layout) : Sector L → ℤ :=
  push (homePair L) (deficitCharge L)

theorem sum_outer {A : Type} [Fintype A] (f g : A → ℤ) :
    (∑ p : A × A,f p.1*g p.2)=(∑ i,f i)*(∑ j,g j) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

theorem sum_diagonal {A : Type} [Fintype A] [DecidableEq A] (f : A → ℤ) :
    (∑ p : A × A,if p.1=p.2 then f p.1 else 0)=∑ i,f i := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem sum_rowZ (L : Layout) : (∑ z,rowZ L z)=3*(width L:ℤ)^2 := by
  classical
  unfold rowZ
  rw [sum_push]
  have hw : (∑ i : Block L,(bw L i:ℤ))=width L := by
    exact_mod_cast sum_width L
  have H : (∑ p : Pair L,(bw L p.1:ℤ)*(bw L p.2:ℤ)) =
      (∑ i : Block L,(bw L i:ℤ))*(∑ i : Block L,(bw L i:ℤ)) :=
    sum_outer (A:=Block L) (fun i => (bw L i:ℤ)) (fun i => (bw L i:ℤ))
  calc
    (∑ p : Pair L,rowCharge L p) =
        3*(∑ p : Pair L,(bw L p.1:ℤ)*(bw L p.2:ℤ)) := by
      simp only [rowCharge,mul_assoc,Finset.mul_sum]
    _ = 3*(width L:ℤ)^2 := by rw [H,hw,pow_two]

theorem sum_baseCharge (L : Layout) :
    (∑ p : Pair L,baseCharge L p)=(marks L:ℤ)*(2*(width L:ℤ)+1) := by
  classical
  have hw : (∑ i : Block L,(bw L i:ℤ))=width L := by exact_mod_cast sum_width L
  have hm : (∑ i : Block L,(bm L i:ℤ))=marks L := by exact_mod_cast sum_marks L
  have h1 : (∑ p : Pair L,(bm L p.1:ℤ)*(bw L p.2:ℤ))=
      (∑ i : Block L,(bm L i:ℤ))*(∑ i : Block L,(bw L i:ℤ)) :=
    sum_outer (A:=Block L) (fun i => (bm L i:ℤ)) (fun i => (bw L i:ℤ))
  have h2 : (∑ p : Pair L,(bw L p.1:ℤ)*(bm L p.2:ℤ))=
      (∑ i : Block L,(bw L i:ℤ))*(∑ i : Block L,(bm L i:ℤ)) :=
    sum_outer (A:=Block L) (fun i => (bw L i:ℤ)) (fun i => (bm L i:ℤ))
  have h3 : (∑ p : Pair L,if p.1=p.2 then (bm L p.1:ℤ) else 0)=
      ∑ i : Block L,(bm L i:ℤ) :=
    sum_diagonal (A:=Block L) (fun i => (bm L i:ℤ))
  calc
    _ = (∑ p : Pair L,(bm L p.1:ℤ)*(bw L p.2:ℤ))+
        (∑ p : Pair L,(bw L p.1:ℤ)*(bm L p.2:ℤ))+
        (∑ p : Pair L,if p.1=p.2 then (bm L p.1:ℤ) else 0) := by
      unfold baseCharge
      simp only [Finset.sum_add_distrib]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      exact mul_comm _ _
    _ = _ := by rw [h1,h2,h3,hw,hm]; ring

theorem sum_deficitZ (L : Layout) :
    (∑ z,deficitZ L z)=
      3*(width L:ℤ)^2-(marks L:ℤ)*(2*(width L:ℤ)+1) := by
  classical
  unfold deficitZ
  rw [sum_push]
  simp only [deficitCharge,Finset.sum_sub_distrib,sum_baseCharge]
  have H := sum_rowZ L
  unfold rowZ at H
  rw [sum_push] at H
  rw [H]

/-- Convert grouped signed charges only after their local
nonnegativity has been established. -/
noncomputable def rows (L : Layout) (s : Sector L) : ℕ := (rowZ L s).toNat
noncomputable def deficits (L : Layout) (s : Sector L) : ℕ := (deficitZ L s).toNat

theorem row_nonneg (L : Layout) (s : Sector L) : 0 ≤ rowZ L s := by
  classical
  unfold rowZ push
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · unfold rowCharge
    positivity
  · exact le_rfl

theorem sum_rows (L : Layout) : (∑ s,rows L s)=3*(width L)^2 := by
  have H : (∑ s : Sector L,(rows L s:ℤ))=3*(width L:ℤ)^2 := by
    have he (s : Sector L) : (rows L s:ℤ)=rowZ L s :=
      Int.toNat_of_nonneg (row_nonneg L s)
    simp_rw [he]
    exact sum_rowZ L
  exact_mod_cast H

theorem sum_deficits (L : Layout) (hn : ∀ s,0 ≤ deficitZ L s) :
    (∑ s,deficits L s)+marks L*(2*width L+1)=3*(width L)^2 := by
  have H : (∑ s : Sector L,(deficits L s:ℤ))=
      3*(width L:ℤ)^2-(marks L:ℤ)*(2*(width L:ℤ)+1) := by
    have he (s : Sector L) : (deficits L s:ℤ)=deficitZ L s :=
      Int.toNat_of_nonneg (hn s)
    simp_rw [he]
    exact sum_deficitZ L
  have H' : (∑ s : Sector L,(deficits L s:ℤ))+
      (marks L:ℤ)*(2*(width L:ℤ)+1)=3*(width L:ℤ)^2 := by linarith
  exact_mod_cast H'

section Prefix

/-- Capacity of each genuinely ordered sector, with zero capacity
outside the original index type. The ceiling is needed only on the
last joint sector. -/
noncomputable def cap {n : ℕ} (D : Fin (n+1) → ℕ) (i : ℕ) : ℕ :=
  if hi : i < n+1 then (D ⟨i,hi⟩+2)/3 else 0

theorem cap_at {n : ℕ} (D : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    cap D i.val=(D i+2)/3 := by
  simp [cap,i.isLt]

theorem cap_earlier {n : ℕ} (D : Fin (n+1) → ℕ)
    (hdiv : ∀ i : Fin n,D i.castSucc%3=0) (i : Fin n) :
    3*cap D i.val=D i.castSucc := by
  rw [← show i.castSucc.val=i.val from rfl,cap_at]
  have H := hdiv i
  omega

noncomputable def gain {n : ℕ} (D : Fin (n+1) → ℕ) (E : ℕ)
    (i : Fin (n+1)) : ℕ :=
  min (3*SatelliteProbeAllocation.count (cap D) E i.val) (D i)

theorem sum_deficit_cap {n : ℕ} (D : Fin (n+1) → ℕ)
    (hdiv : ∀ i : Fin n,D i.castSucc%3=0) :
    (∑ i,D i)=3*SatelliteProbeAllocation.cumulativeCount (cap D) n+D (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  have H : (∑ i : Fin n,D i.castSucc)=
      3*SatelliteProbeAllocation.cumulativeCount (cap D) n := by
    simp_rw [← cap_earlier D hdiv]
    rw [← Finset.mul_sum]
    congr 1
    unfold SatelliteProbeAllocation.cumulativeCount
    exact Fin.sum_univ_eq_sum_range (cap D) n
  rw [H]

theorem sum_gain {n : ℕ} (D : Fin (n+1) → ℕ)
    (E : ℕ) (hdiv : ∀ i : Fin n,D i.castSucc%3=0) :
    (∑ i,gain D E i)=min (3*E) (∑ i,D i) := by
  rw [Fin.sum_univ_castSucc]
  have H (i : Fin n) : gain D E i.castSucc=
      3*SatelliteProbeAllocation.count (cap D) E i.val := by
    have hc := SatelliteProbeAllocation.count_le (cap D) E i.val
    have hd := cap_earlier D hdiv i
    unfold gain
    change min (3*SatelliteProbeAllocation.count (cap D) E i.val) (D i.castSucc)=_
    omega
  simp_rw [H]
  rw [← Finset.mul_sum]
  have he : (∑ i : Fin n,SatelliteProbeAllocation.count (cap D) E i.val)=
      ∑ i ∈ Finset.range n,SatelliteProbeAllocation.count (cap D) E i :=
    Fin.sum_univ_eq_sum_range (SatelliteProbeAllocation.count (cap D) E) n
  rw [he]
  change 3*(∑ i ∈ Finset.range n,SatelliteProbeAllocation.count (cap D) E i)+
    min (3*SatelliteProbeAllocation.count (cap D) E n) (D (Fin.last n))=_
  rw [sum_deficit_cap D hdiv]
  exact SatelliteProbeAllocation.allocated_gain (cap D) E n (D (Fin.last n))
    (cap_at D (Fin.last n))

noncomputable def need {n : ℕ} (R D : Fin (n+1) → ℕ)
    (E : ℕ) (i : Fin (n+1)) : ℕ := R i-D i+gain D E i

/-- Global sum of local rank targets, with no loss from the last
one or two external directions. -/
theorem sum_need {n : ℕ} (R D : Fin (n+1) → ℕ) (E : ℕ)
    (hfit : ∀ i,D i ≤ R i) (hdiv : ∀ i : Fin n,D i.castSucc%3=0) :
    (∑ i,need R D E i)=
      min (∑ i,R i) ((∑ i,R i)-(∑ i,D i)+3*E) := by
  have hd : (∑ i,D i) ≤∑ i,R i := Finset.sum_le_sum (fun i _ => hfit i)
  have H (i : Fin (n+1)) : need R D E i+D i=R i+gain D E i := by
    unfold need
    have h := hfit i
    omega
  have hs := congrArg (fun f : Fin (n+1) → ℕ => ∑ i,f i) (funext H)
  simp only [Finset.sum_add_distrib,sum_gain D E hdiv] at hs
  omega

end Prefix


end ResearchVerification.Friedland.SquareH2.SatelliteSectorAccounting

end

-- ResearchVerification.Friedland.SatelliteCrossCertificates
section


/-! Exact ordinary cross templates of the uniform-satellite-overmark
proof (2026-12-08, certify.py, blob
2da4a9dbb647daa587ffff2d8624bb25261f9e9e).
All columns are the actual left, right, or first-only tangent arms.
Every template is square at saturation, so full column independence
also certifies each earlier prefix. -/

namespace ResearchVerification.Friedland.SatelliteCrossCertificates

open GroupedCollisionGlue
open scoped BigOperators

abbrev Row (b c : ℕ) := Fin 3 × Fin b × Fin c
abbrev Col (b c r s e : ℕ) :=
  (Fin r × Fin c) ⊕ ((Fin s × Fin b) ⊕ (Fin e × Fin 3))

structure Data (b c r s e : ℕ) where
  rx : Array ℤ
  ry : Array ℤ
  sx : Array ℤ
  sz : Array ℤ
  py : Array ℤ
  pz : Array ℤ

def entry (v : Array ℤ) (w t j : ℕ) : ℤ :=
  v[t*w+j]?.getD 0

def matrix {b c r s e : ℕ} (d : Data b c r s e) :
    Matrix (Row b c) (Col b c r s e) ℤ :=
  fun q v => match v with
  | .inl (t,l) =>
    if l=q.2.2 then entry d.rx 3 t.val q.1.val*entry d.ry b t.val q.2.1.val else 0
  | .inr (.inl (t,l)) =>
    if l=q.2.1 then entry d.sx 3 t.val q.1.val*entry d.sz c t.val q.2.2.val else 0
  | .inr (.inr (t,l)) =>
    if l=q.1 then entry d.py b t.val q.2.1.val*entry d.pz c t.val q.2.2.val else 0

/-- Explicit finite row equivalence used to split exact literal
matrix-inverse checks into independent row propositions. -/
def rowCode (b c : ℕ) : Row b c ≃ Fin (3*(b*c)) :=
  ((Equiv.refl (Fin 3)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def rowIndex {b c : ℕ} (q : Row b c) : ℕ :=
  q.1.val*b*c+q.2.1.val*c+q.2.2.val

def colIndex {b c r s e : ℕ} : Col b c r s e → ℕ
  | .inl (t,l) => t.val*c+l.val
  | .inr (.inl (t,l)) => r*c+t.val*b+l.val
  | .inr (.inr (t,l)) => r*c+s*b+3*t.val+l.val

def inverse {b c r s e : ℕ} (v : Array ℤ) :
    Matrix (Col b c r s e) (Row b c) ℤ :=
  fun i j => entry v (3*b*c) (colIndex i) (rowIndex j)

/-- Explicit column enumeration, including empty marked families. -/
def colCode (b c r s e : ℕ) :
    Col b c r s e ≃ Fin (r*c+(s*b+e*3)) :=
  let tail : (Fin s × Fin b) ⊕ (Fin e × Fin 3) ≃ Fin (s*b+e*3) :=
    (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv
  (finProdFinEquiv.sumCongr tail).trans finSumFinEquiv

/-- Direct finite recursion for exact integer sums. This avoids
reducing a large dependent Fintype enumeration in a literal proof. -/
def sumFin : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0,_ => 0
  | n+1,f => f 0+sumFin n (fun i => f i.succ)

theorem sumFin_eq (n : ℕ) (f : Fin n → ℤ) :
    sumFin n f=∑ i,f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin,Fin.sum_univ_succ,ih]

def productFin {b c r s e : ℕ} (d : Data b c r s e) (v : Array ℤ)
    (i j : Fin (3*(b*c))) : ℤ :=
  sumFin (r*c+(s*b+e*3)) (fun k =>
    matrix d ((rowCode b c).symm i) ((colCode b c r s e).symm k)*
      inverse (b:=b) (c:=c) (r:=r) (s:=s) (e:=e) v
        ((colCode b c r s e).symm k) ((rowCode b c).symm j))

/-- The recursive computation is exactly the original matrix product. -/
theorem productFin_eq {b c r s e : ℕ} (d : Data b c r s e) (v : Array ℤ)
    (i j : Row b c) :
    productFin d v (rowCode b c i) (rowCode b c j)=
      (matrix d*inverse (b:=b) (c:=c) (r:=r) (s:=s) (e:=e) v) i j := by
  rw [productFin,sumFin_eq,Matrix.mul_apply]
  simp only [Equiv.symm_apply_apply]
  exact (colCode b c r s e).symm.sum_comp (fun k =>
    matrix d i k*inverse (b:=b) (c:=c) (r:=r) (s:=s) (e:=e) v k j)

def supports (kind t j : ℕ) : Bool :=
  if kind=0 then j==t else if kind=1 then j/2==t/3 else true

/-- The saved own marks have exactly the original permitted support:
singleton (0), width-two satellite (1), or general/unmarked (2). -/
def respects {b c r s e : ℕ} (kr ks : ℕ) (d : Data b c r s e) : Prop :=
  (∀ (t : Fin r) (j : Fin b), supports kr t.val j.val=false →
    entry d.ry b t.val j.val=0) ∧
  (∀ (t : Fin s) (j : Fin c), supports ks t.val j.val=false →
    entry d.sz c t.val j.val=0)

def FullBasis {b c r s e : ℕ} (d : Data b c r s e) : Prop :=
  Function.Surjective ((matrix d).map (Int.castRingHom ℂ)).mulVec ∧
    LinearIndependent ℂ ((matrix d).map (Int.castRingHom ℂ)).col

/-- The actual integer columns have a right inverse modulo 101.
Since the template is square, they are a basis over C.
No untrusted computation is an assumption of a closed certificate. -/
theorem checked {b c r s e : ℕ} (d : Data b c r s e) (v : Array ℤ)
    (hcard : r*c+s*b+3*e=3*b*c)
    (h : ∀ i j : Row b c,
      (((matrix d * inverse (b:=b) (c:=c) (r:=r) (s:=s) (e:=e) v : Matrix (Row b c) (Row b c) ℤ) i j : ℤ) : ZMod 101)=
        if i=j then 1 else 0) :
    FullBasis d := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hmod : (matrix d).map (Int.castRingHom (ZMod 101)) *
      (inverse (b:=b) (c:=c) (r:=r) (s:=s) (e:=e) v).map
        (Int.castRingHom (ZMod 101))=1 := by
    rw [← Matrix.map_mul]
    ext i j
    simpa [Matrix.map_apply,Matrix.one_apply] using h i j
  let M := (matrix d).map (Int.castRingHom ℂ)
  have hs : Function.Surjective M.mulVec :=
    modular_right_inverse_lift 101 (matrix d) (inverse v) hmod
  have hd : Module.finrank ℂ (Col b c r s e → ℂ)=
      Module.finrank ℂ (Row b c → ℂ) := by
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin]
    calc
      _ = r*c+s*b+3*e := by ring
      _ = 3*b*c := hcard
      _ = _ := by ring
  have hi : Function.Injective M.mulVec :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f:=M.mulVecLin)).mpr hs
  exact ⟨hs,Matrix.mulVec_injective_iff.mp hi⟩

/-- Retaining a prefix of the external marks retains the actual columns,
not an independently chosen rank-one family. -/
def prefixEmbedding (b c r s e l : ℕ) (hle : l ≤ e) :
    Col b c r s l ↪ Col b c r s e where
  toFun
    | .inl x => .inl x
    | .inr (.inl x) => .inr (.inl x)
    | .inr (.inr (t,i)) => .inr (.inr (Fin.castLE hle t,i))
  inj' := by
    intro x y h
    rcases x with x|x|⟨t,i⟩ <;> rcases y with y|y|⟨u,j⟩ <;> simp_all

def prefixData {b c r s e : ℕ} (d : Data b c r s e) (l : ℕ) :
    Data b c r s l :=
  ⟨d.rx,d.ry,d.sx,d.sz,d.py,d.pz⟩

theorem prefix_eq {b c r s e l : ℕ} (d : Data b c r s e) (hle : l ≤ e) :
    matrix (prefixData d l) =
      (matrix d).submatrix id (prefixEmbedding b c r s e l hle) := by
  ext q j
  rcases j with ⟨t,j⟩|⟨t,j⟩|⟨t,j⟩ <;> rfl

/-- Every earlier prefix has all of its actual columns independent.
At saturation the entire row space is spanned. -/
theorem prefix_independent {b c r s e l : ℕ} (d : Data b c r s e)
    (h : FullBasis d) (hle : l ≤ e) :
    LinearIndependent ℂ ((matrix (prefixData d l)).map (Int.castRingHom ℂ)).col := by
  have H := h.2.comp (prefixEmbedding b c r s e l hle)
    (prefixEmbedding b c r s e l hle).injective
  convert H using 1
  funext j q
  rw [prefix_eq d hle]
  rfl

theorem prefix_rank {b c r s e l : ℕ} (d : Data b c r s e)
    (h : FullBasis d) (hle : l ≤ e) :
    ((matrix (prefixData d l)).map (Int.castRingHom ℂ)).rank=r*c+s*b+3*l := by
  have H := prefix_independent d h hle
  let A := (matrix (prefixData d l)).map (Int.castRingHom ℂ)
  have H' : LinearIndependent ℂ A.transpose.row := H
  have hr := H'.rank_matrix
  rw [Matrix.rank_transpose] at hr
  change A.rank=_
  rw [hr]
  simp only [Col,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring




end ResearchVerification.Friedland.SatelliteCrossCertificates

end

-- ResearchVerification.Friedland.SquareH2.SatelliteCrossProfiles
section


namespace ResearchVerification.Friedland.SquareH2.SatelliteCrossLibrary

structure Profile where
  b : ℕ
  c : ℕ
  r : ℕ
  s : ℕ
  e : ℕ
  kr : ℕ
  ks : ℕ

def profile (i : Fin 22) : Profile :=
  (![
    (⟨2,2,3,3,0,1,1⟩ : Profile),
    (⟨2,3,3,3,1,1,0⟩ : Profile),
    (⟨4,3,6,3,2,1,0⟩ : Profile),
    (⟨6,3,9,3,3,1,0⟩ : Profile),
    (⟨3,3,3,3,3,0,0⟩ : Profile),
    (⟨4,3,4,3,4,0,0⟩ : Profile),
    (⟨5,3,5,3,5,0,0⟩ : Profile),
    (⟨3,1,3,0,2,0,2⟩ : Profile),
    (⟨3,2,3,0,4,0,2⟩ : Profile),
    (⟨3,3,3,0,6,0,2⟩ : Profile),
    (⟨4,3,4,0,8,0,2⟩ : Profile),
    (⟨5,3,5,0,10,0,2⟩ : Profile),
    (⟨2,1,3,0,1,1,2⟩ : Profile),
    (⟨2,2,3,0,2,1,2⟩ : Profile),
    (⟨2,3,3,0,3,1,2⟩ : Profile),
    (⟨4,1,6,0,2,1,2⟩ : Profile),
    (⟨4,2,6,0,4,1,2⟩ : Profile),
    (⟨4,3,6,0,6,1,2⟩ : Profile),
    (⟨6,1,9,0,3,1,2⟩ : Profile),
    (⟨6,2,9,0,6,1,2⟩ : Profile),
    (⟨6,3,9,0,9,1,2⟩ : Profile),
    (⟨6,3,8,0,10,2,2⟩ : Profile)
  ] : Fin 22 → Profile) i

theorem profile_card (i : Fin 22) :
    (profile i).r*(profile i).c+(profile i).s*(profile i).b+3*(profile i).e=
      3*(profile i).b*(profile i).c := by
  fin_cases i <;> decide



end ResearchVerification.Friedland.SquareH2.SatelliteCrossLibrary

end

-- ResearchVerification.Friedland.SquareH2.SatelliteTileCases
section



/-! Numerical tile types and exact profile counts. Kept independent
of the heavy finite rank certificates so the general arithmetic
classification can be checked without evaluating those certificates. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSectorDispatch

open SatelliteSquareLayout SatelliteSquareSupport SatelliteSectorAccounting
open SatelliteJetTemplates (n)
open SatelliteJetPrefixApplication (prefixCount)
open SatelliteJetLibrary (crossProfile jointProfile crossDeficit jointDeficit)
open scoped BigOperators Nat Classical

namespace Profiles

def crossRows (a : Fin 4) : ℕ :=
  n (SatelliteJetLibrary.anchorWidth a) 3 0-3*(SatelliteJetLibrary.anchorWidth a)^2

def jointRows (a : Fin 4) (j : Fin 3) : ℕ :=
  n (SatelliteJetLibrary.anchorWidth a) j.val 0

theorem cross_cap (a : Fin 4) : (crossProfile a).p=(crossDeficit a+2)/3 := by
  fin_cases a <;> rfl

theorem joint_cap (a : Fin 4) (j : Fin 3) :
    (jointProfile a j 0).p=(jointDeficit a j 0+2)/3 := by
  fin_cases a <;> fin_cases j <;> rfl

theorem cross_count (a : Fin 4) (l : ℕ) :
    prefixCount (SatelliteJetLibrary.anchorWidth a) 3 0 l
      (crossProfile a).baseRank (crossProfile a).fillRank-
        3*(SatelliteJetLibrary.anchorWidth a)*(SatelliteJetLibrary.anchorWidth a)=
      crossRows a-crossDeficit a+min (3*l) (crossDeficit a) := by
  fin_cases a <;> norm_num [crossRows,crossDeficit,crossProfile,
    SatelliteJetLibrary.anchorWidth,SatelliteJetLibrary.anchorMarks,
    SatelliteJetLibrary.anchorExcess,SatelliteJetLibrary.anchorCorank,
    prefixCount,SatelliteJetTemplates.n,SatelliteJetTemplates.b,SatelliteJetTemplates.c] <;> omega

theorem joint_count (a : Fin 4) (j : Fin 3) (l : ℕ) :
    prefixCount (SatelliteJetLibrary.anchorWidth a) j.val 0 l
      (jointProfile a j 0).baseRank 0=
      jointRows a j-jointDeficit a j 0+min (3*l) (jointDeficit a j 0) := by
  fin_cases a <;> fin_cases j <;> norm_num [jointRows,jointDeficit,jointProfile,
    SatelliteJetLibrary.anchorWidth,SatelliteJetLibrary.anchorMarks,
    SatelliteJetLibrary.anchorExcess,SatelliteJetLibrary.anchorCorank,
    prefixCount,SatelliteJetTemplates.n,SatelliteJetTemplates.b,SatelliteJetTemplates.c] <;> omega

end Profiles

open SatelliteCrossLibrary (profile)

/-- All local cases in the square specialization of the retained
paper. The indices are the actual global home, the two probe-source
blocks, row dimension and grouped expected deficit. Empty numerical
sector indices carry no demand and no probe. -/
inductive TileCase (L : Layout) :
    Sector L → Block L → Block L → ℕ → ℕ → Prop
  | empty (s : Sector L) (i j : Block L) : TileCase L s i j 0 0
  | ordinary (q : Fin L.ordinary) :
      TileCase L (sector L (ordinaryBlock L q) (ordinaryBlock L q))
        (ordinaryBlock L q) (ordinaryBlock L q) 27 6
  | forward (i j : Block L) (hne : i≠j) (k : Fin 22)
      (hb : (profile k).b=bw L i) (hc : (profile k).c=bw L j)
      (hr : (profile k).r=bm L i) (hs : (profile k).s=bm L j) :
      TileCase L (sector L i j) i j (3*((profile k).b*(profile k).c)) (3*(profile k).e)
  | reverse (i j : Block L) (hne : i≠j) (k : Fin 22)
      (hb : (profile k).c=bw L i) (hc : (profile k).b=bw L j)
      (hr : (profile k).s=bm L i) (hs : (profile k).r=bm L j) :
      TileCase L (sector L i j) i j (3*((profile k).b*(profile k).c)) (3*(profile k).e)
  | micro (i j : Block L) (hne : i≠j) (u v : ℕ)
      (hwi : bw L i=2*u) (hwj : bw L j=2*v)
      (hmi : bm L i=3*u) (hmj : bm L j=3*v) :
      TileCase L (sector L i j) i j (12*u*v) 0
  | full (q : Fin L.full) :
      TileCase L (sector L (fullBlock L q) (fullBlock L q))
        (fullBlock L q) (fullBlock L q)
        (Profiles.crossRows L.anchor) (crossDeficit L.anchor)
  | joint :
      TileCase L (sector L (residualBlock L) (residualBlock L))
        (residualBlock L) (residualBlock L)
        (Profiles.jointRows L.anchor L.residual) (jointDeficit L.anchor L.residual 0)

/-- The sole remaining layout obligation is an arithmetic certificate
on the explicitly defined integer charges. It contains no rank,
matrix invertibility, genericity, factor existence or geometry. -/
structure BudgetPlan (L : Layout) where
  left : Sector L → Block L
  right : Sector L → Block L
  nonnegative : ∀ s,0 ≤ deficitZ L s
  fit : ∀ s,deficits L s ≤ rows L s
  divisible : ∀ s : Sector L,s.val+1 < sectorCount L → deficits L s%3=0
  classify : ∀ s,TileCase L s (left s) (right s) (rows L s) (deficits L s)


end ResearchVerification.Friedland.SquareH2.SatelliteSectorDispatch

end

-- ResearchVerification.Friedland.SquareH2.SatelliteRestrictedProviders
section




/-! The exact finite witness interfaces needed for the restricted
square satellite construction. They are ordinary propositions supplied
as arguments, NOT axioms. No old finite witness data imports. -/
namespace ResearchVerification.Friedland.SquareH2.SatelliteRestrictedProviders

open Matrix SatelliteSquareLayout
open SatelliteJetTemplates SatelliteJetPrefixApplication

def CrossProof (k : Fin 22) : Prop :=
  let P := SatelliteCrossLibrary.profile k
  ∃ d : SatelliteCrossCertificates.Data P.b P.c P.r P.s P.e,
    SatelliteCrossCertificates.respects P.kr P.ks d ∧
      SatelliteCrossCertificates.FullBasis d

def CrossProvider : Prop := ∀ k : Fin 22,k.val < 7 → CrossProof k

def JetProof (P : SatelliteJetLibrary.Profile) : Prop :=
  ∃ d : Data P.h P.t P.j P.e P.f P.p,
    Respects d ∧ ∃ eps : ℂ,eps ≠ 0 ∧ ∀ l ≤ P.p,
      prefixCount P.h P.j P.e l P.baseRank P.fillRank ≤ (prefixMatrix d l eps).rank

def JointProvider : Prop :=
  ∀ a : Fin 4,a.val < 3 → ∀ j : Fin 3,
    JetProof (SatelliteJetLibrary.jointProfile a j 0)

def JetCrossProvider : Prop :=
  ∀ a : Fin 4,a.val < 3 → JetProof (SatelliteJetLibrary.crossProfile a)

/-- There are no unmarked nonempty macro blocks in a square layout. -/
theorem width_zero_of_marks_zero (L : Layout) (i : Block L)
    (hm : bm L i = 0) : bw L i = 0 := by
  by_cases h0 : i.val = 0
  · have ht : t L = 0 := by simpa only [bm,if_pos h0] using hm
    rcases anchor_shape L with H|H|H|H <;> omega
  · by_cases ho : isOrdinary L i
    · have H : (3 : ℕ)=0 := by simpa only [bm,if_neg h0,if_pos ho] using hm
      omega
    · by_cases hr : i=residualBlock L
      · have H : 3*L.residual.val=0 := by
          simpa only [bm,if_neg h0,if_neg ho,if_pos hr] using hm
        simp only [bw,if_neg h0,if_neg ho,if_pos hr]
        omega
      · have H : (9 : ℕ)=0 := by
          simpa only [bm,if_neg h0,if_neg ho,if_neg hr] using hm
        omega

/-- Every ordinary cross profile beyond the first seven has a
nonempty but unmarked right block. It cannot be selected in a
square layout. This works even without restricting the anchor. -/
theorem excluded_profile (k : Fin 22) (hk : 7 ≤ k.val) :
    (SatelliteCrossLibrary.profile k).s=0 ∧
      0 < (SatelliteCrossLibrary.profile k).c := by
  fin_cases k <;> norm_num at hk <;> decide +kernel

theorem profile_lt_seven (L : Layout) (i : Block L) (k : Fin 22)
    (hc : (SatelliteCrossLibrary.profile k).c=bw L i)
    (hs : (SatelliteCrossLibrary.profile k).s=bm L i) : k.val < 7 := by
  by_contra! hk
  obtain ⟨hz,hp⟩ := excluded_profile k hk
  have hm : bm L i=0 := hs.symm.trans hz
  have hw := width_zero_of_marks_zero L i hm
  rw [hc,hw] at hp
  omega

/-- No exceptional six-width anchor is necessary when the singleton
count is at least three. -/
theorem exists_singleton (m d : ℕ) (hd : 2*(m+d)+3 ≤ 3*m) :
    ∃ L : Layout,L.anchor.val < 3 ∧ width L=m ∧ marks L=m+d := by
  let v := m-2*d
  have hv : 3 ≤ v := by dsimp [v]; omega
  have hsum : v+2*d=m := by dsimp [v]; omega
  let a : Fin 4 := ⟨(v-3)%3,by omega⟩
  let k := (v-3)/3
  let l := d/3
  let j : Fin 3 := ⟨d%3,by omega⟩
  have ha : a.val < 3 := by dsimp [a]; omega
  let L : Layout := ⟨a,k,l,j,fun H => (by omega : False).elim⟩
  have hV : 3+a.val+3*k=v := by dsimp [a,k]; omega
  have hU : 3*l+j.val=d := by dsimp [l,j]; omega
  refine ⟨L,ha,?_,?_⟩
  · change 3+a.val+3*k+2*(3*l+j.val)=m
    omega
  · change (if a.val=3 then 8 else 3+a.val)+3*k+3*(3*l+j.val)=m+d
    rw [if_neg (by omega : a.val≠3)]
    omega

end ResearchVerification.Friedland.SquareH2.SatelliteRestrictedProviders

end

-- ResearchVerification.Friedland.SquareH2.SatelliteTileProjection
section



/-! Project the already certified jet tiles to the literal sectors
of the full square matrix. The artificial anchor filler columns
are removed, not counted as additional tangent directions.
The only loss from deleting anchor rows is their exact dimension. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteTileProjection

open SatelliteRestrictedProviders

open Matrix SatelliteJetTemplates SatelliteJetPrefixApplication
open scoped BigOperators Classical

section Projection

variable {I U : Type} [Fintype I] [Fintype U]

noncomputable def restrict (p : I → Prop) :
    (I → ℂ) →ₗ[ℂ] ({i : I // p i} → ℂ) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Deleting rows loses no more than the number of deleted rows.
Use rank-nullity on the actual image and inject its projection
kernel into the omitted coordinate space. -/
theorem rank_delete_rows (M : Matrix I U ℂ) (p : I → Prop)
    [DecidablePred p] :
    M.rank ≤ (M.submatrix (fun i : {i : I // p i} => i.val) id).rank+
      Fintype.card {i : I // ¬p i} := by
  classical
  let W := LinearMap.range M.mulVecLin
  let N := M.submatrix (fun i : {i : I // p i} => i.val) id
  let f : W →ₗ[ℂ] ({i : I // p i} → ℂ) := (restrict p).comp W.subtype
  have hf : LinearMap.range f=LinearMap.range N.mulVecLin := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨v,hv⟩ := w.property
      refine ⟨v,?_⟩
      funext i
      change N.mulVec v i=w.val i.val
      have H := congrFun hv i.val
      simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,N,
        Matrix.submatrix_apply,id_eq] using H
    · rintro ⟨v,rfl⟩
      refine ⟨⟨M.mulVecLin v,⟨v,rfl⟩⟩,?_⟩
      funext i
      rfl
  let K := LinearMap.ker f
  let g : K →ₗ[ℂ] ({i : I // ¬p i} → ℂ) :=
    ((restrict (fun i => ¬p i)).comp W.subtype).comp K.subtype
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : p i
    · have hx := congrFun (LinearMap.mem_ker.mp x.property) ⟨i,hi⟩
      have hy := congrFun (LinearMap.mem_ker.mp y.property) ⟨i,hi⟩
      change x.val.val i=0 at hx
      change y.val.val i=0 at hy
      exact hx.trans hy.symm
    · exact congrFun h ⟨i,hi⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_fintype_fun_eq_card] at hd
  have H := f.finrank_range_add_finrank_ker
  rw [hf] at H
  change N.rank+Module.finrank ℂ K=M.rank at H
  exact H.symm.le.trans (Nat.add_le_add_left hd _)

/-- Zero columns do not contribute any dimension to the actual
column span, regardless of the size of their index set. -/
theorem rank_delete_zero_columns (M : Matrix I U ℂ) (p : U → Prop)
    [DecidablePred p] (hz : ∀ u,¬p u → ∀ i,M i u=0) :
    (M.submatrix id (fun u : {u : U // p u} => u.val)).rank=M.rank := by
  classical
  apply le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro w ⟨u,rfl⟩
  by_cases hu : p u
  · exact Submodule.subset_span ⟨⟨u,hu⟩,rfl⟩
  · have h : M.col u=0 := by
      funext i
      exact hz u hu i
    rw [h]
    exact Submodule.zero_mem _

end Projection

variable {h t j e f p : ℕ}

def AnchorRow (q : Row h j e) : Prop :=
  q.2.1.val < h ∧ q.2.2.val < h

instance : DecidablePred (AnchorRow (h:=h) (j:=j) (e:=e)) := by
  intro q
  unfold AnchorRow
  infer_instance

def anchorEquiv (h j e : ℕ) :
    (Fin 3 × Fin h × Fin h) ≃ {q : Row h j e // AnchorRow q} where
  toFun q := ⟨(q.1,Fin.castLE (by dsimp [b]; omega : h ≤ b h j) q.2.1,
    Fin.castLE (by dsimp [b,c]; omega : h ≤ c h j e) q.2.2),q.2.1.isLt,q.2.2.isLt⟩
  invFun q := (q.val.1,⟨q.val.2.1.val,q.property.1⟩,
    ⟨q.val.2.2.val,q.property.2⟩)
  left_inv := by rintro ⟨l,i,k⟩; rfl
  right_inv := by rintro ⟨⟨l,i,k⟩,hq⟩; apply Subtype.ext; rfl

theorem anchor_card (h j e : ℕ) :
    Fintype.card {q : Row h j e // AnchorRow q}=3*h*h := by
  rw [← Fintype.card_congr (anchorEquiv h j e)]
  simp only [Fintype.card_prod,Fintype.card_fin]
  ring

/-- Only actual own directions assigned to a cross sector and the
actual first-only prefix are retained. In particular ALL filler
columns and ALL anchor-internal own columns are omitted. -/
def CrossCol (l : ℕ) : Orig h t j e f p → Prop
  | .inl (s,.inl _) => t ≤ s.val
  | .inl (s,.inr (.inl k)) => t ≤ s.val ∨ h ≤ k.val
  | .inl (s,.inr (.inr k)) => t ≤ s.val ∨ h ≤ k.val
  | .inr (.inl _) => False
  | .inr (.inr (s,_)) => s.val < l

noncomputable instance (l : ℕ) : DecidablePred (CrossCol (h:=h) (t:=t) (j:=j) (e:=e) (f:=f) (p:=p) l) := by
  intro q
  rcases q with ⟨s,i|k|k⟩|k|⟨s,i⟩ <;> unfold CrossCol <;> infer_instance

noncomputable def crossProjection (d : Data h t j e f p) (l : ℕ) (eps : ℂ) :
    Matrix {q : Row h j e // ¬AnchorRow q}
      {u : Orig h t j e f p // CrossCol l u} ℂ :=
  (prefixMatrix d l eps).submatrix Subtype.val Subtype.val

theorem anchor_y_zero (d : Data h t j e f p) (hs : Respects d)
    (ht : h ≠ 6 → t ≤ h) (s : Fin (r t j)) (i : Fin (b h j))
    (hmark : s.val < t) (hi : h ≤ i.val) (eps : ℂ) :
    (Y d s i:ℂ)+eps*(dY d s i:ℂ)=0 := by
  have hbad : ¬markAllowed h t s.val i.val := by
    unfold markAllowed
    rw [if_pos hmark]
    split_ifs with H
    · omega
    · have h := ht H
      omega
  rw [hs.1 s i hbad,hs.2.2.1 s i (Or.inl hmark)]
  simp

theorem anchor_z_zero (d : Data h t j e f p) (hs : Respects d)
    (ht : h ≠ 6 → t ≤ h) (s : Fin (r t j)) (i : Fin (c h j e))
    (hmark : s.val < t) (hi : h ≤ i.val) (eps : ℂ) :
    (Z d s i:ℂ)+eps*(dZ d s i:ℂ)=0 := by
  have hbad : ¬markAllowed h t s.val i.val := by
    unfold markAllowed
    rw [if_pos hmark]
    split_ifs with H
    · omega
    · have h := ht H
      omega
  rw [hs.2.1 s i hbad,hs.2.2.2.1 s i (Or.inl hmark)]
  simp

/-- Omitted columns are actually zero on the off-anchor rows.
For an anchor own mark the perturbation is zero and its support
lies in the anchor. Filler columns have no off-anchor entries. -/
theorem omitted_zero (d : Data h t j e f p) (hs : Respects d)
    (ht : h ≠ 6 → t ≤ h) (l : ℕ) (eps : ℂ)
    (q : Row h j e) (hq : ¬AnchorRow q) (u : Orig h t j e f p)
    (hu : ¬CrossCol l u) : prefixMatrix d l eps q u=0 := by
  classical
  have houtside : h ≤ q.2.1.val ∨ h ≤ q.2.2.val := by
    unfold AnchorRow at hq
    omega
  rcases u with ⟨s,i|k|k⟩|k|⟨s,i⟩
  · have hmark : s.val < t := by simpa [CrossCol] using hu
    rw [own_column]
    rcases houtside with hy|hz
    · simp [GroupedCollisionGlue.tangent,anchor_y_zero d hs ht s q.2.1 hmark hy eps]
    · simp [GroupedCollisionGlue.tangent,anchor_z_zero d hs ht s q.2.2 hmark hz eps]
  · have hh : s.val < t ∧ k.val < h := by
      simp only [CrossCol,not_or,not_le] at hu
      exact hu
    rw [own_column]
    by_cases hk : k=q.2.1
    · have hz : h ≤ q.2.2.val := by
        have H := hh.2
        rw [hk] at H
        omega
      simp [GroupedCollisionGlue.tangent,hk,
        anchor_z_zero d hs ht s q.2.2 hh.1 hz eps]
    · simp [GroupedCollisionGlue.tangent,hk]
  · have hh : s.val < t ∧ k.val < h := by
      simp only [CrossCol,not_or,not_le] at hu
      exact hu
    rw [own_column]
    by_cases hk : k=q.2.2
    · have hy : h ≤ q.2.1.val := by
        have H := hh.2
        rw [hk] at H
        omega
      simp [GroupedCollisionGlue.tangent,hk,
        anchor_y_zero d hs ht s q.2.1 hh.1 hy eps]
    · simp [GroupedCollisionGlue.tangent,hk]
  · rw [filler_column]
    have H : ¬(q.2.1.val < h ∧ q.2.2.val < h ∧
        k.val=q.1.val*h*h+q.2.1.val*h+q.2.2.val) :=
      fun h => hq ⟨h.1,h.2.1⟩
    rw [if_neg H]
  · have hnot : ¬s.val < l := hu
    rw [radial_column]
    simp [hnot]

/-- Actual cross-sector rank extracted from the finite prefix
matrix. Deleting the anchor rows and artificial filler can cost
at most 3h²; all further omitted columns are already zero. -/
theorem cross_projection_rank (d : Data h t j e f p) (hs : Respects d)
    (ht : h ≠ 6 → t ≤ h) (l : ℕ) (eps : ℂ) :
    (prefixMatrix d l eps).rank-3*h*h ≤ (crossProjection d l eps).rank := by
  classical
  let N := (prefixMatrix d l eps).submatrix
    (fun q : {q : Row h j e // ¬AnchorRow q} => q.val) id
  have H := rank_delete_rows (prefixMatrix d l eps) (fun q => ¬AnchorRow q)
  let equiv : {q : Row h j e // ¬¬AnchorRow q} ≃
      {q : Row h j e // AnchorRow q} :=
    { toFun := fun q => ⟨q.val,by simpa only [not_not] using q.property⟩
      invFun := fun q => ⟨q.val,by simpa only [not_not] using q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr equiv,anchor_card] at H
  have he := rank_delete_zero_columns N (CrossCol l) (by
    intro c hc q
    exact omitted_zero d hs ht l eps q.val q.property c hc)
  change (crossProjection d l eps).rank=N.rank at he
  change (prefixMatrix d l eps).rank ≤ N.rank+3*h*h at H
  omega

open SatelliteJetLibrary in
/-- All four full three-satellite cross profiles yield the required
rank on precisely the actual cross rows/columns, with no fictitious
anchor filler directions. Every prefix uses the original witness. -/
theorem cross_library (hJet : JetCrossProvider) (a : Fin 4) (ha : a.val < 3) :
    let P := crossProfile a
    ∃ d : Data P.h P.t P.j P.e P.f P.p,
      Respects d ∧ ∃ eps : ℂ,eps ≠ 0 ∧ ∀ l ≤ P.p,
        prefixCount P.h P.j P.e l P.baseRank P.fillRank-3*P.h*P.h ≤ (crossProjection d l eps).rank := by
  dsimp only
  let P := crossProfile a
  obtain ⟨d,hs,eps,he,hprefix⟩ := hJet a ha
  have ht : P.h ≠ 6 → P.t ≤ P.h := by
    fin_cases a <;> decide
  refine ⟨d,hs,eps,he,?_⟩
  intro l hl
  have H := cross_projection_rank d hs ht l eps
  exact (Nat.sub_le_sub_right (hprefix l hl) _).trans H


end ResearchVerification.Friedland.SquareH2.SatelliteTileProjection

end

-- ResearchVerification.Friedland.SquareH2.SatelliteJetEmbedding
section



/-! Embed the actual perturbed finite jet factors into the common
square satellite family. No derivative or filler column is ever
mapped to a new global mark. Only the genuine tangent columns and
the actual radial prefix are accepted by the embedding. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteJetEmbedding

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily
open SatelliteJetTemplates SatelliteJetPrefixApplication
open scoped BigOperators Classical

variable {h t j f p l E : ℕ}

def rowMap (L : Layout) (ec : Fin (b h j) ↪ Coord L) (q : Row h j 0) : Rows L :=
  (q.1,ec q.2.1,ec q.2.2)

/-- Only genuine own columns and the used radial prefix. -/
def Kept (l : ℕ) : Orig h t j 0 f p → Prop
  | .inl _ => True
  | .inr (.inl _) => False
  | .inr (.inr (s,_)) => s.val<l

instance (l : ℕ) : DecidablePred (Kept (h:=h) (t:=t) (j:=j) (f:=f) (p:=p) l) := by
  intro q
  rcases q with q|q|⟨s,k⟩ <;> unfold Kept <;> infer_instance

def colMap (L : Layout) (ec : Fin (b h j) ↪ Coord L)
    (em : Fin (r t j) ↪ Mark L) (ep : Fin l ↪ Fin E)
    (q : Orig h t j 0 f p) (hq : Kept l q) : Col L E := by
  rcases q with ⟨s,k|k|k⟩|k|⟨s,k⟩
  · exact .inl (em s,.inl k)
  · exact .inl (em s,.inr (.inl (ec k)))
  · exact .inl (em s,.inr (.inr (ec k)))
  · exact False.elim hq
  · exact .inr (ep ⟨s.val,hq⟩,k)

theorem cross_kept (l : ℕ) (q : Orig h t j 0 f p)
    (hq : SatelliteTileProjection.CrossCol l q) : Kept l q := by
  rcases q with ⟨s,k|k|k⟩|k|⟨s,k⟩ <;>
    simp_all [Kept,SatelliteTileProjection.CrossCol]

set_option maxHeartbeats 2000000 in
/-- A retained submatrix of a literal finite jet witness is a
submatrix of the corresponding actual global sector. The inputs
hRows and hCols concern only coordinate/label placement, and hLong
and hProbe concern only the support. No new geometric rank premise. -/
theorem embed (L : Layout) (a b' : Fin E → Block L)
    (i : Fin (sectorCount L))
    (ec : Fin (b h j) ↪ Coord L) (em : Fin (r t j) ↪ Mark L)
    (ep : Fin l ↪ Fin E)
    (D : Data h t j 0 f p) (hs : Respects D) (eps : ℂ)
    (hLong : ∀ s : Fin (r t j),∀ k : Fin (b h j),
      ¬Move L (blockOfMark L (em s)) (blockOfCoord L (ec k)) →
        ¬markAllowed h t s.val k.val ∧ (s.val<t ∨ h≤k.val))
    (hProbe : ∀ s : Fin l,∀ k : Fin (b h j),
      Move L (a (ep s)) (blockOfCoord L (ec k)) ∧
        Move L (b' (ep s)) (blockOfCoord L (ec k)))
    {Q U : Type} [Fintype Q] [Fintype U]
    (qr : Q → Row h j 0) (qc : U → Orig h t j 0 f p)
    (hc : ∀ q,Kept l (qc q))
    (hRows : ∀ q,rowHome L (rowMap L ec (qr q))=i)
    (hCols : ∀ q,colHome L E a b' (colMap L ec em ep (qc q) (hc q))=i) :
    ∃ w : Param L E → ℂ,
      ((prefixMatrix D l eps).submatrix qr qc).rank≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b') i).map (eval w)).rank := by
  classical
  let x₀ (s : Fin (r t j)) (k : Fin 3) : ℂ := SatelliteJetTemplates.X D s k
  let y₀ (s : Fin (r t j)) (k : Fin (b h j)) : ℂ :=
    (Y D s k:ℂ)+eps*(dY D s k:ℂ)
  let z₀ (s : Fin (r t j)) (k : Fin (b h j)) : ℂ :=
    (Z D s k:ℂ)+eps*(dZ D s k:ℂ)
  let u₀ (s : Fin l) (k : Fin (b h j)) : ℂ := get D.py (b h j) s.val k.val
  let v₀ (s : Fin l) (k : Fin (b h j)) : ℂ := get D.pz (b h j) s.val k.val
  let x := extend em x₀
  let y := extend2 em ec y₀
  let z := extend2 em ec z₀
  let u := extend2 ep ec u₀
  let v := extend2 ep ec v₀
  have hy : Supported L y := by
    intro s k hn
    apply extend2_zero
    intro s' k' hS hK
    have H := hLong s' k' (by simpa only [hS,hK] using hn)
    simp [y₀,hs.1 s' k' H.1,hs.2.2.1 s' k' H.2]
  have hz : Supported L z := by
    intro s k hn
    apply extend2_zero
    intro s' k' hS hK
    have H := hLong s' k' (by simpa only [hS,hK] using hn)
    simp [z₀,hs.2.1 s' k' H.1,hs.2.2.2.1 s' k' H.2]
  have hu : ∀ s,ProbeAllowed L (a s) (u s) := by
    intro s k hn
    apply extend2_zero
    intro s' k' hS hK
    exact (hn (by simpa only [hS,hK] using (hProbe s' k').1)).elim
  have hv : ∀ s,ProbeAllowed L (b' s) (v s) := by
    intro s k hn
    apply extend2_zero
    intro s' k' hS hK
    exact (hn (by simpa only [hS,hK] using (hProbe s' k').2)).elim
  let w := pack L E x y z u v
  refine ⟨w,?_⟩
  apply tile_rank_of_entries L E a b' i
    (fun q => rowMap L ec (qr q)) (fun q => colMap L ec em ep (qc q) (hc q)) hRows hCols w
  intro q col
  rw [show w=pack L E x y z u v from rfl,eval_pack L E a b' x y z u v hy hz hu hv]
  change actual L E x y z u v (rowMap L ec (qr q)) (colMap L ec em ep (qc col) (hc col))=
    prefixMatrix D l eps (qr q) (qc col)
  generalize hQ : qr q=Q₀
  let col₀ : {u : Orig h t j 0 f p // Kept l u} := ⟨qc col,hc col⟩
  change actual L E x y z u v (rowMap L ec Q₀)
      (colMap L ec em ep col₀.val col₀.property)=
    prefixMatrix D l eps Q₀ col₀.val
  generalize hC : col₀=C₀
  rcases C₀ with ⟨C₀,Hkeep⟩
  rcases C₀ with ⟨s,k|k|k⟩|k|⟨s,k⟩
  · rw [own_column]
    by_cases H : k=Q₀.1 <;>
      simp [rowMap,colMap,actual,ownEntry,H,y,z,extend2_apply,y₀,z₀,GroupedCollisionGlue.tangent]
  · rw [own_column]
    by_cases H : k=Q₀.2.1
    · simp [rowMap,colMap,actual,ownEntry,H,x,z,extend_apply,extend2_apply,
        x₀,z₀,GroupedCollisionGlue.tangent]
    · have H' : ec k≠ec Q₀.2.1 := fun H' => H (ec.injective H')
      simp [rowMap,colMap,actual,ownEntry,H,H',GroupedCollisionGlue.tangent]
  · rw [own_column]
    by_cases H : k=Q₀.2.2
    · simp [rowMap,colMap,actual,ownEntry,H,x,y,extend_apply,extend2_apply,
        x₀,y₀,GroupedCollisionGlue.tangent]
    · have H' : ec k≠ec Q₀.2.2 := fun H' => H (ec.injective H')
      simp [rowMap,colMap,actual,ownEntry,H,H',GroupedCollisionGlue.tangent]
  · exact False.elim Hkeep
  · have hs' : s.val<l := Hkeep
    rw [radial_column]
    by_cases H : k=Q₀.1 <;>
      simp [rowMap,colMap,actual,H,hs',u,v,extend2_apply,u₀,v₀]

/-- For a joint tile there are no anchor-filler columns. The unused
radial suffix is actually zero, so its deletion loses no rank. -/
theorem joint_project (D : Data h t j 0 0 p) (l : ℕ) (eps : ℂ) :
    ((prefixMatrix D l eps).submatrix id
      (fun q : {q : Orig h t j 0 0 p // Kept l q} => q.val)).rank=
      (prefixMatrix D l eps).rank := by
  classical
  apply SatelliteTileProjection.rank_delete_zero_columns
  intro q hq row
  rcases q with q|q|⟨s,k⟩
  · exact (hq trivial).elim
  · exact Fin.elim0 q
  · have H : ¬s.val<l := hq
    rw [radial_column]
    simp [H]

/-- The full three-satellite cross profiles from the existing
library. The retained rows exclude the anchor diagonal; all
retained columns are genuine original arms. -/
theorem full_cross (hJet : JetCrossProvider) (L : Layout) (a b' : Fin E → Block L) (A : Fin 4) (ha : A.val < 3)
    (i : Fin (sectorCount L)) (l : ℕ)
    (hl : l≤(SatelliteJetLibrary.crossProfile A).p)
    (ec : Fin (b (SatelliteJetLibrary.crossProfile A).h 3) ↪ Coord L)
    (em : Fin (r (SatelliteJetLibrary.crossProfile A).t 3) ↪ Mark L)
    (ep : Fin l ↪ Fin E)
    (hLong : ∀ s : Fin (r (SatelliteJetLibrary.crossProfile A).t 3),
      ∀ k : Fin (b (SatelliteJetLibrary.crossProfile A).h 3),
      ¬Move L (blockOfMark L (em s)) (blockOfCoord L (ec k)) →
      ¬markAllowed (SatelliteJetLibrary.crossProfile A).h
        (SatelliteJetLibrary.crossProfile A).t s.val k.val ∧
        (s.val<(SatelliteJetLibrary.crossProfile A).t ∨
          (SatelliteJetLibrary.crossProfile A).h≤k.val))
    (hProbe : ∀ s : Fin l,∀ k : Fin (b (SatelliteJetLibrary.crossProfile A).h 3),
      Move L (a (ep s)) (blockOfCoord L (ec k)) ∧
        Move L (b' (ep s)) (blockOfCoord L (ec k)))
    (hRows : ∀ q : {q : Row (SatelliteJetLibrary.crossProfile A).h 3 0 //
        ¬SatelliteTileProjection.AnchorRow q},rowHome L (rowMap L ec q.val)=i)
    (hCols : ∀ q : {q : Orig (SatelliteJetLibrary.crossProfile A).h
        (SatelliteJetLibrary.crossProfile A).t 3 0
        (SatelliteJetLibrary.crossProfile A).f (SatelliteJetLibrary.crossProfile A).p //
        SatelliteTileProjection.CrossCol l q},
      colHome L E a b' (colMap L ec em ep q.val (cross_kept l q.val q.property))=i) :
    ∃ w : Param L E → ℂ,
      prefixCount (SatelliteJetLibrary.crossProfile A).h 3 0 l
        (SatelliteJetLibrary.crossProfile A).baseRank
        (SatelliteJetLibrary.crossProfile A).fillRank-
        3*(SatelliteJetLibrary.crossProfile A).h*(SatelliteJetLibrary.crossProfile A).h≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b') i).map (eval w)).rank := by
  classical
  obtain ⟨D,hs,eps,_,hprefix⟩ := SatelliteTileProjection.cross_library hJet A ha
  obtain ⟨w,hw⟩ := embed L a b' i ec em ep D hs eps hLong hProbe
    Subtype.val Subtype.val (fun q => cross_kept l q.val q.property) hRows hCols
  exact ⟨w,(hprefix l hl).trans hw⟩

/-- All square joint profiles, including a three-singleton diagonal
and the final anchor plus zero, one or two residual satellites. -/
theorem joint (hJoint : JointProvider) (L : Layout) (a b' : Fin E → Block L) (A : Fin 4) (ha : A.val < 3) (j₀ : Fin 3)
    (i : Fin (sectorCount L)) (l : ℕ)
    (hl : l≤(SatelliteJetLibrary.jointProfile A j₀ 0).p)
    (ec : Fin (b (SatelliteJetLibrary.jointProfile A j₀ 0).h j₀.val) ↪ Coord L)
    (em : Fin (r (SatelliteJetLibrary.jointProfile A j₀ 0).t j₀.val) ↪ Mark L)
    (ep : Fin l ↪ Fin E)
    (hLong : ∀ s : Fin (r (SatelliteJetLibrary.jointProfile A j₀ 0).t j₀.val),
      ∀ k : Fin (b (SatelliteJetLibrary.jointProfile A j₀ 0).h j₀.val),
      ¬Move L (blockOfMark L (em s)) (blockOfCoord L (ec k)) →
      ¬markAllowed (SatelliteJetLibrary.jointProfile A j₀ 0).h
        (SatelliteJetLibrary.jointProfile A j₀ 0).t s.val k.val ∧
        (s.val<(SatelliteJetLibrary.jointProfile A j₀ 0).t ∨
          (SatelliteJetLibrary.jointProfile A j₀ 0).h≤k.val))
    (hProbe : ∀ s : Fin l,∀ k : Fin (b (SatelliteJetLibrary.jointProfile A j₀ 0).h j₀.val),
      Move L (a (ep s)) (blockOfCoord L (ec k)) ∧
        Move L (b' (ep s)) (blockOfCoord L (ec k)))
    (hRows : ∀ q : Row (SatelliteJetLibrary.jointProfile A j₀ 0).h j₀.val 0,
      rowHome L (rowMap L ec q)=i)
    (hCols : ∀ q : {q : Orig (SatelliteJetLibrary.jointProfile A j₀ 0).h
        (SatelliteJetLibrary.jointProfile A j₀ 0).t j₀.val 0 0
        (SatelliteJetLibrary.jointProfile A j₀ 0).p // Kept l q},
      colHome L E a b' (colMap L ec em ep q.val q.property)=i) :
    ∃ w : Param L E → ℂ,
      prefixCount (SatelliteJetLibrary.jointProfile A j₀ 0).h j₀.val 0 l
        (SatelliteJetLibrary.jointProfile A j₀ 0).baseRank 0≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b') i).map (eval w)).rank := by
  classical
  obtain ⟨D,hD,eps,_,hprefix⟩ := hJoint A ha j₀
  obtain ⟨w,hw⟩ := embed L a b' i ec em ep D hD eps hLong hProbe
    id Subtype.val (fun q => q.property) hRows hCols
  exact ⟨w,(hprefix l hl).trans ((joint_project D l eps).symm.le.trans hw)⟩


end ResearchVerification.Friedland.SquareH2.SatelliteJetEmbedding

end

-- ResearchVerification.Friedland.SquareH2.SatelliteCrossEmbedding
section



/-! Embed the original ordinary cross certificates into the actual
shared polynomial matrix, with arbitrary original mark and coordinate
embeddings. The two mark sets must be in different macro blocks.
The local certificate has no separate or extra global factor labels. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteCrossEmbedding

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily
open scoped BigOperators Classical


variable {b c r s e l E : ℕ}

def rowMap (L : Layout) (ey : Fin b ↪ Coord L) (ez : Fin c ↪ Coord L) :
    SatelliteCrossCertificates.Row b c → Rows L := fun q => (q.1,ey q.2.1,ez q.2.2)

def colMap (L : Layout) (ey : Fin b ↪ Coord L) (ez : Fin c ↪ Coord L)
    (er : Fin r ↪ Mark L) (es : Fin s ↪ Mark L) (ep : Fin l ↪ Fin E) :
    SatelliteCrossCertificates.Col b c r s l → Col L E
  | .inl (p,k) => .inl (er p,.inr (.inr (ez k)))
  | .inr (.inl (p,k)) => .inl (es p,.inr (.inl (ey k)))
  | .inr (.inr (p,k)) => .inr (ep p,k)

set_option maxHeartbeats 1500000 in
/-- Literal finite cross rank on one diagonal tile of the global
matrix. Unused factors at this specialization are zero. Generic
nonvanishing later combines this witness with all other tile witnesses. -/
theorem embed (L : Layout) (a b' : Fin E → Block L) (i j : Block L)
    (hij : i≠j)
    (ey : Fin b ↪ Coord L) (ez : Fin c ↪ Coord L)
    (er : Fin r ↪ Mark L) (es : Fin s ↪ Mark L) (ep : Fin l ↪ Fin E)
    (hY : ∀ k,blockOfCoord L (ey k)=i)
    (hZ : ∀ k,blockOfCoord L (ez k)=j)
    (hR : ∀ p,blockOfMark L (er p)=i)
    (hS : ∀ p,blockOfMark L (es p)=j)
    (hp : ∀ p,a (ep p)=i ∧ b' (ep p)=j)
    (D : SatelliteCrossCertificates.Data b c r s e) :
    ∃ w : Param L E → ℂ,
      ((SatelliteCrossCertificates.matrix (SatelliteCrossCertificates.prefixData D l)).map (Int.castRingHom ℂ)).rank≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b')
        (sector L i j)).map (eval w)).rank := by
  classical
  let rx (p : Fin r) (k : Fin 3) : ℂ := SatelliteCrossCertificates.entry D.rx 3 p.val k.val
  let sx (p : Fin s) (k : Fin 3) : ℂ := SatelliteCrossCertificates.entry D.sx 3 p.val k.val
  let ry (p : Fin r) (k : Fin b) : ℂ := SatelliteCrossCertificates.entry D.ry b p.val k.val
  let sz (p : Fin s) (k : Fin c) : ℂ := SatelliteCrossCertificates.entry D.sz c p.val k.val
  let py (p : Fin l) (k : Fin b) : ℂ := SatelliteCrossCertificates.entry D.py b p.val k.val
  let pz (p : Fin l) (k : Fin c) : ℂ := SatelliteCrossCertificates.entry D.pz c p.val k.val
  let x (p : Mark L) : Fin 3 → ℂ := extend er rx p+extend es sx p
  let y := extend2 er ey ry
  let z := extend2 es ez sz
  let u := extend2 ep ey py
  let v := extend2 ep ez pz
  have hdisj (p : Fin r) (q : Fin s) : er p≠es q := by
    intro H
    exact hij ((hR p).symm.trans ((congrArg (blockOfMark L) H).trans (hS q)))
  have hxR (p : Fin r) : x (er p)=rx p := by
    have H : extend es sx (er p)=0 :=
      extend_zero es sx (er p) (fun q h => (hdisj p q h.symm).elim)
    simp [x,extend_apply,H]
  have hxS (p : Fin s) : x (es p)=sx p := by
    have H : extend er rx (es p)=0 :=
      extend_zero er rx (es p) (fun q h => (hdisj q p h).elim)
    simp [x,extend_apply,H]
  have hy : Supported L y := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exfalso
    apply h
    rw [← hp',← hk',hR,hY]
    exact Or.inl rfl
  have hz : Supported L z := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exfalso
    apply h
    rw [← hp',← hk',hS,hZ]
    exact Or.inl rfl
  have hu : ∀ p,ProbeAllowed L (a p) (u p) := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exfalso
    apply h
    rw [← hp',← hk',(hp p').1,hY]
    exact Or.inl rfl
  have hv : ∀ p,ProbeAllowed L (b' p) (v p) := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exfalso
    apply h
    rw [← hp',← hk',(hp p').2,hZ]
    exact Or.inl rfl
  let w := pack L E x y z u v
  refine ⟨w,?_⟩
  apply tile_rank_of_entries L E a b' (sector L i j)
    (rowMap L ey ez) (colMap L ey ez er es ep)
  · intro q
    simp [rowMap,rowHome,hY,hZ]
  · intro q
    rcases q with ⟨p,k⟩|⟨p,k⟩|⟨p,k⟩
    · simp [colMap,colHome,ownHome,hR,hZ]
    · simp [colMap,colHome,ownHome,hS,hY]
    · simp [colMap,colHome,(hp p).1,(hp p).2]
  · intro q col
    rw [show w=pack L E x y z u v from rfl,eval_pack L E a b' x y z u v hy hz hu hv]
    rcases col with ⟨p,k⟩|⟨p,k⟩|⟨p,k⟩
    · by_cases H : k=q.2.2
      · simp [rowMap,colMap,actual,ownEntry,H,hxR,y,extend2_apply,
          SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply,rx,ry,Int.cast_mul]
      · have hn : ez k≠ez q.2.2 := fun h => H (ez.injective h)
        simp [rowMap,colMap,actual,ownEntry,H,hn,SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply]
    · by_cases H : k=q.2.1
      · simp [rowMap,colMap,actual,ownEntry,H,hxS,z,extend2_apply,
          SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply,sx,sz,Int.cast_mul]
      · have hn : ey k≠ey q.2.1 := fun h => H (ey.injective h)
        simp [rowMap,colMap,actual,ownEntry,H,hn,SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply]
    · by_cases H : k=q.1
      · simp [rowMap,colMap,actual,H,u,v,extend2_apply,
          SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply,py,pz,Int.cast_mul]
      · simp [rowMap,colMap,actual,H,SatelliteCrossCertificates.matrix,SatelliteCrossCertificates.prefixData,Matrix.map_apply]

open SatelliteCrossLibrary in
/-- All 22 original cross profiles, with actual embeddings and a
prefix of the original external pairs. This uses the literal
certificate rank, not a rank oracle. -/
theorem from_library (hCross : CrossProvider) (L : Layout) (a b' : Fin E → Block L) (i j : Block L)
    (hij : i≠j) (k : Fin 22) (hk : k.val < 7) (l : ℕ) (hl : l≤(profile k).e)
    (ey : Fin (profile k).b ↪ Coord L) (ez : Fin (profile k).c ↪ Coord L)
    (er : Fin (profile k).r ↪ Mark L) (es : Fin (profile k).s ↪ Mark L)
    (ep : Fin l ↪ Fin E)
    (hY : ∀ x,blockOfCoord L (ey x)=i)
    (hZ : ∀ x,blockOfCoord L (ez x)=j)
    (hR : ∀ x,blockOfMark L (er x)=i)
    (hS : ∀ x,blockOfMark L (es x)=j)
    (hp : ∀ p,a (ep p)=i ∧ b' (ep p)=j) :
    ∃ w : Param L E → ℂ,
      (profile k).r*(profile k).c+(profile k).s*(profile k).b+3*l≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b')
        (sector L i j)).map (eval w)).rank := by
  obtain ⟨D,_,hD⟩ := hCross k hk
  obtain ⟨w,hw⟩ := embed L a b' i j hij ey ez er es ep hY hZ hR hS hp D
  rw [SatelliteCrossCertificates.prefix_rank D hD hl] at hw
  exact ⟨w,hw⟩


end ResearchVerification.Friedland.SquareH2.SatelliteCrossEmbedding

end

-- ResearchVerification.Friedland.SquareH2.SatelliteCrossOrientation
section


/-! The reversal of a rectangular cross tile is just the interchange
of its two long axes, including both actual variation families and
both probe factors. No new finite witness is necessary. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteCrossOrientation

open Matrix SatelliteCrossCertificates

variable {b c r s e l : ℕ}

def reverse (D : Data b c r s e) : Data c b s r e :=
  ⟨D.sx,D.sz,D.rx,D.ry,D.pz,D.py⟩

def rowSwap (b c : ℕ) : Row c b ≃ Row b c :=
  (Equiv.refl (Fin 3)).prodCongr (Equiv.prodComm (Fin c) (Fin b))

def colSwap (b c r s e : ℕ) : Col c b s r e ≃ Col b c r s e where
  toFun
    | .inl u => .inr (.inl u)
    | .inr (.inl u) => .inl u
    | .inr (.inr u) => .inr (.inr u)
  invFun
    | .inl u => .inr (.inl u)
    | .inr (.inl u) => .inl u
    | .inr (.inr u) => .inr (.inr u)
  left_inv := by rintro (u|u|u) <;> rfl
  right_inv := by rintro (u|u|u) <;> rfl

theorem matrix_reverse (D : Data b c r s e) :
    matrix (reverse D)=(matrix D).submatrix (rowSwap b c) (colSwap b c r s e) := by
  ext q u
  rcases q with ⟨i,j,k⟩
  rcases u with ⟨p,l⟩|⟨p,l⟩|⟨p,l⟩
  · rfl
  · rfl
  · change (if l=i then entry D.pz c p.val j.val*entry D.py b p.val k.val else 0)=
      (if l=i then entry D.py b p.val k.val*entry D.pz c p.val j.val else 0)
    split_ifs <;> ring

theorem prefix_reverse (D : Data b c r s e) (l : ℕ) :
    prefixData (reverse D) l=reverse (prefixData D l) := rfl

theorem rank_reverse (D : Data b c r s e) (l : ℕ) :
    ((matrix (prefixData (reverse D) l)).map (Int.castRingHom ℂ)).rank=
      ((matrix (prefixData D l)).map (Int.castRingHom ℂ)).rank := by
  rw [prefix_reverse,matrix_reverse]
  change (((matrix (prefixData D l)).map (Int.castRingHom ℂ)).submatrix
    (rowSwap b c) (colSwap b c r s l)).rank=_
  exact Matrix.rank_submatrix _ _ _


end ResearchVerification.Friedland.SquareH2.SatelliteCrossOrientation

end

-- ResearchVerification.Friedland.SquareH2.SatelliteCrossBlocks
section




/-! Concrete macro-block instantiation of the ordinary cross
certificate transport. Exact block widths and own counts select the
finite profile; the probe interval is the actual disjoint allocation. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteCrossBlocks

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily SatelliteCrossLibrary
open scoped BigOperators Classical

def castEmbed (a b : ℕ) (h : a=b) : Fin a ↪ Fin b :=
  (finCongr h).toEmbedding

theorem from_blocks (hCross : CrossProvider) (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (i j : Block L) (hij : i≠j) (k : Fin 22) (l : ℕ)
    (hl : l≤(profile k).e)
    (hb : (profile k).b=bw L i) (hc : (profile k).c=bw L j)
    (hr : (profile k).r=bm L i) (hs : (profile k).s=bm L j)
    (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=i ∧ b (ep p)=j) :
    ∃ w : Param L E → ℂ,
      (bm L i)*(bw L j)+(bm L j)*(bw L i)+3*l≤
      ((tile (matrix L E a b) (rowHome L) (colHome L E a b)
        (sector L i j)).map (eval w)).rank := by
  let ey := (castEmbed _ _ hb).trans (coordEmbed L i)
  let ez := (castEmbed _ _ hc).trans (coordEmbed L j)
  let er := (castEmbed _ _ hr).trans (markEmbed L i)
  let es := (castEmbed _ _ hs).trans (markEmbed L j)
  obtain ⟨w,hw⟩ := SatelliteCrossEmbedding.from_library hCross L a b i j hij k (profile_lt_seven L j k hc hs) l hl
    ey ez er es ep
    (fun p => coord_owner L i (castEmbed _ _ hb p))
    (fun p => coord_owner L j (castEmbed _ _ hc p))
    (fun p => mark_owner L i (castEmbed _ _ hr p))
    (fun p => mark_owner L j (castEmbed _ _ hs p)) hp
  exact ⟨w,by simpa only [hb,hc,hr,hs] using hw⟩

/-- Connect a selected ordinary cross profile to its interval of the
actual probe allocation, with no additional choice of global labels. -/
theorem allocated_cross (hCross : CrossProvider) (L : Layout) (E n : ℕ) (cap : ℕ → ℕ)
    (left right : Fin n → Block L) (z : Fin n)
    (hne : left z≠right z) (k : Fin 22)
    (hcap : cap z.val≤(profile k).e)
    (hb : (profile k).b=bw L (left z))
    (hc : (profile k).c=bw L (right z))
    (hr : (profile k).r=bm L (left z))
    (hs : (profile k).s=bm L (right z)) :
    let a := SatelliteProbeAllocation.source L cap E n left
    let b := SatelliteProbeAllocation.source L cap E n right
    ∃ w : Param L E → ℂ,
      bm L (left z)*bw L (right z)+bm L (right z)*bw L (left z)+
        3*SatelliteProbeAllocation.count cap E z.val≤
      ((tile (matrix L E a b) (rowHome L) (colHome L E a b)
        (sector L (left z) (right z))).map (eval w)).rank := by
  dsimp only
  exact from_blocks hCross L E _ _ (left z) (right z) hne k _
    ((SatelliteProbeAllocation.count_le cap E z.val).trans hcap)
    hb hc hr hs (SatelliteProbeAllocation.embed cap E z.val)
    (fun p => ⟨SatelliteProbeAllocation.source_embed L cap E n left z p,
      SatelliteProbeAllocation.source_embed L cap E n right z p⟩)

/-- The reverse orientation of an existing cross profile uses
exactly the same finite witness after exchanging its long factors. -/
theorem reverse_blocks (hCross : CrossProvider) (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (i j : Block L) (hij : i≠j) (k : Fin 22) (l : ℕ)
    (hl : l≤(profile k).e)
    (hb : (profile k).c=bw L i) (hc : (profile k).b=bw L j)
    (hr : (profile k).s=bm L i) (hs : (profile k).r=bm L j)
    (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=i ∧ b (ep p)=j) :
    ∃ w : Param L E → ℂ,
      bm L i*bw L j+bm L j*bw L i+3*l≤
      ((tile (matrix L E a b) (rowHome L) (colHome L E a b)
        (sector L i j)).map (eval w)).rank := by
  obtain ⟨D,_,hD⟩ := hCross k (profile_lt_seven L i k hb hr)
  let ey := (castEmbed _ _ hb).trans (coordEmbed L i)
  let ez := (castEmbed _ _ hc).trans (coordEmbed L j)
  let er := (castEmbed _ _ hr).trans (markEmbed L i)
  let es := (castEmbed _ _ hs).trans (markEmbed L j)
  obtain ⟨w,hw⟩ := SatelliteCrossEmbedding.embed L a b i j hij
    ey ez er es ep
    (fun p => coord_owner L i (castEmbed _ _ hb p))
    (fun p => coord_owner L j (castEmbed _ _ hc p))
    (fun p => mark_owner L i (castEmbed _ _ hr p))
    (fun p => mark_owner L j (castEmbed _ _ hs p)) hp
    (SatelliteCrossOrientation.reverse D)
  rw [SatelliteCrossOrientation.rank_reverse,
    SatelliteCrossCertificates.prefix_rank D hD hl] at hw
  refine ⟨w,?_⟩
  simpa only [hb,hc,hr,hs,add_comm (bm L j*bw L i) (bm L i*bw L j)] using hw

/-- Both orientations use the same disjoint external-label interval. -/
theorem allocated_reverse (hCross : CrossProvider) (L : Layout) (E n : ℕ) (cap : ℕ → ℕ)
    (left right : Fin n → Block L) (z : Fin n)
    (hne : left z≠right z) (k : Fin 22)
    (hcap : cap z.val≤(profile k).e)
    (hb : (profile k).c=bw L (left z))
    (hc : (profile k).b=bw L (right z))
    (hr : (profile k).s=bm L (left z))
    (hs : (profile k).r=bm L (right z)) :
    let a := SatelliteProbeAllocation.source L cap E n left
    let b := SatelliteProbeAllocation.source L cap E n right
    ∃ w : Param L E → ℂ,
      bm L (left z)*bw L (right z)+bm L (right z)*bw L (left z)+
        3*SatelliteProbeAllocation.count cap E z.val≤
      ((tile (matrix L E a b) (rowHome L) (colHome L E a b)
        (sector L (left z) (right z))).map (eval w)).rank := by
  dsimp only
  exact reverse_blocks hCross L E _ _ (left z) (right z) hne k _
    ((SatelliteProbeAllocation.count_le cap E z.val).trans hcap)
    hb hc hr hs (SatelliteProbeAllocation.embed cap E z.val)
    (fun p => ⟨SatelliteProbeAllocation.source_embed L cap E n left z p,
      SatelliteProbeAllocation.source_embed L cap E n right z p⟩)



end ResearchVerification.Friedland.SquareH2.SatelliteCrossBlocks

end

-- ResearchVerification.Friedland.SquareH2.SatelliteJetBlocks
section



/-! Actual macro placement of the jet witnesses. The only geometry
used is the previously certified local jet rank, embedded in the
union of the original anchor and the actual satellite group. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteJetBlocks

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily SatelliteJetTemplates SatelliteJetPrefixApplication
open SatelliteJetLibrary
open scoped BigOperators Classical


def joinEmbed {A B C : Type} (e : A ↪ C) (f : B ↪ C)
    (hd : ∀ a b,e a≠f b) : (A ⊕ B) ↪ C where
  toFun := Sum.elim e f
  inj' := by
    intro a b H
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (e.injective H)
    · exact (hd a b H).elim
    · exact (hd b a H.symm).elim
    · exact congrArg Sum.inr (f.injective H)

/-- Concatenate the two actual, disjoint blocks without padding. -/
def coordUnion (L : Layout) (i j : Block L) (hne : i≠j) :
    Fin (bw L i+bw L j) ↪ Coord L :=
  (finSumFinEquiv.symm.toEmbedding).trans
    (joinEmbed (coordEmbed L i) (coordEmbed L j) (fun a b H =>
      hne (by simpa only [coord_owner] using congrArg (blockOfCoord L) H)))

def markUnion (L : Layout) (i j : Block L) (hne : i≠j) :
    Fin (bm L i+bm L j) ↪ Mark L :=
  (finSumFinEquiv.symm.toEmbedding).trans
    (joinEmbed (markEmbed L i) (markEmbed L j) (fun a b H =>
      hne (by simpa only [mark_owner] using congrArg (blockOfMark L) H)))

theorem coord_union_owner (L : Layout) (i j : Block L) (hne : i≠j)
    (q : Fin (bw L i+bw L j)) :
    blockOfCoord L (coordUnion L i j hne q)=if q.val<bw L i then i else j := by
  obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective q
  rcases p with p|p
  · have hp : ((finSumFinEquiv : Fin (bw L i) ⊕ Fin (bw L j) ≃
        Fin (bw L i+bw L j)) (Sum.inl p)).val < bw L i := by simp
    rw [if_pos hp]
    unfold coordUnion
    rw [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    change blockOfCoord L (coordEmbed L i p)=i
    exact coord_owner L i p
  · have hp : ¬((finSumFinEquiv : Fin (bw L i) ⊕ Fin (bw L j) ≃
        Fin (bw L i+bw L j)) (Sum.inr p)).val < bw L i := by simp
    rw [if_neg hp]
    unfold coordUnion
    rw [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    change blockOfCoord L (coordEmbed L j p)=j
    exact coord_owner L j p

theorem mark_union_owner (L : Layout) (i j : Block L) (hne : i≠j)
    (q : Fin (bm L i+bm L j)) :
    blockOfMark L (markUnion L i j hne q)=if q.val<bm L i then i else j := by
  obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective q
  rcases p with p|p
  · have hp : ((finSumFinEquiv : Fin (bm L i) ⊕ Fin (bm L j) ≃
        Fin (bm L i+bm L j)) (Sum.inl p)).val < bm L i := by simp
    rw [if_pos hp]
    unfold markUnion
    rw [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    change blockOfMark L (markEmbed L i p)=i
    exact mark_owner L i p
  · have hp : ¬((finSumFinEquiv : Fin (bm L i) ⊕ Fin (bm L j) ≃
        Fin (bm L i+bm L j)) (Sum.inr p)).val < bm L i := by simp
    rw [if_neg hp]
    unfold markUnion
    rw [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    change blockOfMark L (markEmbed L j p)=j
    exact mark_owner L j p

theorem anchor_bw (L : Layout) : bw L (anchorBlock L)=h L := by
  rfl
theorem anchor_bm (L : Layout) : bm L (anchorBlock L)=t L := by
  rfl

theorem anchor_count (L : Layout) : h L≠6 → t L≤h L := by
  intro H
  rcases anchor_shape L with H₀|H₀|H₀|H₀ <;> omega

theorem satellite_ne_anchor (L : Layout) (S : Block L) (hs : isSatellite L S) :
    anchorBlock L≠S := by
  intro H
  have hS : L.ordinary<S.val := hs
  have he : S.val=0 := (congrArg Fin.val H).symm
  omega

def coords (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hw : bw L S=2*j) : Fin (b (h L) j) ↪ Coord L :=
  (SatelliteCrossBlocks.castEmbed _ _ (by simp [SatelliteJetTemplates.b,anchor_bw,hw])).trans
    (coordUnion L (anchorBlock L) S (satellite_ne_anchor L S hs))

def marks (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hm : bm L S=3*j) : Fin (r (t L) j) ↪ Mark L :=
  (SatelliteCrossBlocks.castEmbed _ _ (by simp [SatelliteJetTemplates.r,anchor_bm,hm])).trans
    (markUnion L (anchorBlock L) S (satellite_ne_anchor L S hs))

theorem coords_owner (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hw : bw L S=2*j) (q : Fin (b (h L) j)) :
    blockOfCoord L (coords L S hs j hw q)=
      if q.val < h L then anchorBlock L else S := by
  unfold coords
  rw [Function.Embedding.trans_apply,coord_union_owner]
  have hv : ((SatelliteCrossBlocks.castEmbed (b (h L) j) (bw L (anchorBlock L)+bw L S)
      (by simp [SatelliteJetTemplates.b,anchor_bw,hw])) q).val = q.val := rfl
  rw [hv,anchor_bw]

theorem marks_owner (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hm : bm L S=3*j) (q : Fin (r (t L) j)) :
    blockOfMark L (marks L S hs j hm q)=
      if q.val < t L then anchorBlock L else S := by
  unfold marks
  rw [Function.Embedding.trans_apply,mark_union_owner]
  have hv : ((SatelliteCrossBlocks.castEmbed (r (t L) j) (bm L (anchorBlock L)+bm L S)
      (by simp [SatelliteJetTemplates.r,anchor_bm,hm])) q).val = q.val := rfl
  rw [hv,anchor_bm]

theorem own_support (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hw : bw L S=2*j) (hm : bm L S=3*j)
    (p : Fin (r (t L) j)) (q : Fin (b (h L) j))
    (hn : ¬Move L (blockOfMark L (marks L S hs j hm p))
      (blockOfCoord L (coords L S hs j hw q))) :
    ¬markAllowed (h L) (t L) p.val q.val ∧
      (p.val<t L ∨ h L≤q.val) := by
  rw [coords_owner,marks_owner] at hn
  by_cases hp : p.val<t L
  · by_cases hq : q.val < h L
    · simp only [if_pos hp,if_pos hq] at hn
      exact (hn (Or.inl rfl)).elim
    · refine ⟨?_,Or.inl hp⟩
      unfold markAllowed
      rw [if_pos hp]
      split_ifs with h6
      · exact hq
      · have ht := anchor_count L h6
        omega
  · by_cases hq : q.val < h L
    · simp only [if_neg hp,if_pos hq] at hn
      exact (hn (Or.inr ⟨hs,rfl⟩)).elim
    · simp only [if_neg hp,if_neg hq] at hn
      exact (hn (Or.inl rfl)).elim

theorem probe_support (L : Layout) (S : Block L) (hs : isSatellite L S) (j : ℕ)
    (hw : bw L S=2*j) (q : Fin (b (h L) j)) :
    Move L S (blockOfCoord L (coords L S hs j hw q)) := by
  rw [coords_owner]
  split
  · exact Or.inr ⟨hs,rfl⟩
  · exact Or.inl rfl

theorem cross_left (L : Layout) (S : Block L) (hs : isSatellite L S) :
    sector L (anchorBlock L) S=sector L S S := by
  have hS : L.ordinary<S.val := hs
  have hn : S.val≠0 := by omega
  apply Fin.ext
  simp [sector,home,anchorBlock,hn,hS]

theorem cross_right (L : Layout) (S : Block L) (hs : isSatellite L S) :
    sector L S (anchorBlock L)=sector L S S := by
  have hS : L.ordinary<S.val := hs
  have hn : S.val≠0 := by omega
  apply Fin.ext
  simp [sector,home,anchorBlock,hn,hS]

theorem residual_sat (L : Layout) : isSatellite L (residualBlock L) := by
  simp [isSatellite,residualBlock]

theorem anchor_final (L : Layout) :
    sector L (anchorBlock L) (anchorBlock L)=
      sector L (residualBlock L) (residualBlock L) := by
  have H : L.ordinary<(residualBlock L).val := residual_sat L
  have hn : (residualBlock L).val≠0 := by omega
  apply Fin.ext
  simp [sector,home,anchorBlock,residualBlock,blocks,jet]

/-- Any two blocks from the union have the same cross home unless
both are the anchor. This is precisely the off-anchor projection. -/
theorem home_cross (L : Layout) (S : Block L) (hs : isSatellite L S)
    (u v : Bool) (hn : ¬(u=true ∧ v=true)) :
    sector L (if u then anchorBlock L else S) (if v then anchorBlock L else S)
      =sector L S S := by
  cases u <;> cases v <;> simp_all [cross_left L S hs,cross_right L S hs]

theorem home_joint (L : Layout) (u v : Bool) :
    sector L (if u then anchorBlock L else residualBlock L)
      (if v then anchorBlock L else residualBlock L)=
      sector L (residualBlock L) (residualBlock L) := by
  cases u <;> cases v <;>
    simp [cross_left L _ (residual_sat L),cross_right L _ (residual_sat L),anchor_final]

theorem full_width (L : Layout) (q : Fin L.full) :
    bw L (fullBlock L q)=6 ∧ bm L (fullBlock L q)=9 := by
  have hq := q.isLt
  have hn : (fullBlock L q).val≠0 := by simp [fullBlock]
  have ho : ¬isOrdinary L (fullBlock L q) := by
    simp [isOrdinary,fullBlock]
    omega
  have hr : fullBlock L q≠residualBlock L := by
    intro he
    have H := congrArg Fin.val he
    simp [fullBlock,residualBlock] at H
    omega
  simp [bw,bm,hn,ho,hr]

theorem residual_width (L : Layout) :
    bw L (residualBlock L)=2*L.residual.val ∧
      bm L (residualBlock L)=3*L.residual.val := by
  have hn : (residualBlock L).val≠0 := by simp [residualBlock]
  have ho : ¬isOrdinary L (residualBlock L) := by
    simp [isOrdinary,residualBlock]
  simp [bw,bm,hn,ho]

/-- The row and column placement of each full satellite jet is
proved from its actual coordinate threshold. -/
theorem full_rows (L : Layout) (S : Block L) (hs : isSatellite L S)
    (hw : bw L S=6)
    (q : {q : Row (h L) 3 0 // ¬SatelliteTileProjection.AnchorRow q}) :
    rowHome L (SatelliteJetEmbedding.rowMap L (coords L S hs 3 hw) q.val)=
      sector L S S := by
  have hq := q.property
  unfold SatelliteTileProjection.AnchorRow at hq
  change sector L (blockOfCoord L (coords L S hs 3 hw q.val.2.1))
    (blockOfCoord L (coords L S hs 3 hw q.val.2.2))=_
  rw [coords_owner,coords_owner]
  by_cases H : q.val.2.1.val<h L <;> by_cases K : q.val.2.2.val<h L
  · exact (hq ⟨H,K⟩).elim
  · simp [H,K,cross_left L S hs]
  · simp [H,K,cross_right L S hs]
  · simp [H,K]

theorem full_cols (L : Layout) (S : Block L) (hs : isSatellite L S)
    (hw : bw L S=6) (hm : bm L S=9) {f p l E : ℕ}
    (a b' : Fin E → Block L) (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=S ∧ b' (ep p)=S)
    (q : {q : Orig (h L) (t L) 3 0 f p // SatelliteTileProjection.CrossCol l q}) :
    colHome L E a b' (SatelliteJetEmbedding.colMap L
      (coords L S hs 3 hw) (marks L S hs 3 hm) ep q.val
      (SatelliteJetEmbedding.cross_kept l q.val q.property))=sector L S S := by
  obtain ⟨q,hq⟩ := q
  rcases q with ⟨s,k|k|k⟩|k|⟨s,k⟩
  · have h : ¬s.val < t L := by
      change t L ≤ s.val at hq
      omega
    simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,h]
  · change t L ≤ s.val ∨ h L ≤ k.val at hq
    by_cases H : s.val < t L <;> by_cases K : k.val < h L
    · omega
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,
        H,K,cross_right L S hs]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,
        H,K,cross_left L S hs]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,H,K]
  · change t L ≤ s.val ∨ h L ≤ k.val at hq
    by_cases H : s.val < t L <;> by_cases K : k.val < h L
    · omega
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,
        H,K,cross_left L S hs]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,
        H,K,cross_right L S hs]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner,H,K]
  · exact False.elim hq
  · change s.val < l at hq
    simp [SatelliteJetEmbedding.colMap,colHome,(hp ⟨s.val,hq⟩).1,
      (hp ⟨s.val,hq⟩).2]

/-- Every full group uses one of the four original cross jet profiles,
with its exact allotted external-pair prefix. -/
theorem full_tile (hJet : JetCrossProvider) (L : Layout) (ha : L.anchor.val < 3) (q : Fin L.full) (E l : ℕ)
    (a b' : Fin E → Block L) (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=fullBlock L q ∧ b' (ep p)=fullBlock L q)
    (hl : l≤(crossProfile L.anchor).p) :
    ∃ w : Param L E → ℂ,
      prefixCount (h L) 3 0 l (crossProfile L.anchor).baseRank
        (crossProfile L.anchor).fillRank-3*h L*h L≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b')
        (sector L (fullBlock L q) (fullBlock L q))).map (eval w)).rank := by
  let S := fullBlock L q
  have hs : isSatellite L S := by
    simp [S,isSatellite,fullBlock]
    omega
  obtain ⟨hw,hm⟩ := full_width L q
  exact SatelliteJetEmbedding.full_cross hJet L a b' L.anchor ha (sector L S S) l hl
    (coords L S hs 3 hw) (marks L S hs 3 hm) ep
    (own_support L S hs 3 hw hm)
    (fun p k => by rw [(hp p).1,(hp p).2]; exact ⟨probe_support L S hs 3 hw k,probe_support L S hs 3 hw k⟩)
    (full_rows L S hs hw) (full_cols L S hs hw hm a b' ep hp)

/-- The final joint sector includes the actual anchor diagonal and
the actual residual group. All row and retained-column homes are
the final sector; zero residual satellites are included. -/
theorem joint_tile (hJoint : JointProvider) (L : Layout) (ha : L.anchor.val < 3) (E l : ℕ) (a b' : Fin E → Block L)
    (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=residualBlock L ∧ b' (ep p)=residualBlock L)
    (hl : l≤(jointProfile L.anchor L.residual 0).p) :
    ∃ w : Param L E → ℂ,
      prefixCount (h L) L.residual.val 0 l
        (jointProfile L.anchor L.residual 0).baseRank 0≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b')
        (sector L (residualBlock L) (residualBlock L))).map (eval w)).rank := by
  let S := residualBlock L
  let j := L.residual.val
  have hs : isSatellite L S := residual_sat L
  obtain ⟨hw,hm⟩ := residual_width L
  apply SatelliteJetEmbedding.joint hJoint L a b' L.anchor ha L.residual
    (sector L S S) l hl (coords L S hs j hw) (marks L S hs j hm) ep
    (own_support L S hs j hw hm)
  · intro p k
    rw [(hp p).1,(hp p).2]
    exact ⟨probe_support L S hs j hw k,probe_support L S hs j hw k⟩
  · intro q
    change sector L (blockOfCoord L (coords L S hs j hw q.2.1))
      (blockOfCoord L (coords L S hs j hw q.2.2))=_
    rw [coords_owner,coords_owner]
    by_cases H : q.2.1.val<h L <;> by_cases K : q.2.2.val<h L <;>
      simp [H,K,S,cross_left L _ hs,cross_right L _ hs,anchor_final]
  · rintro ⟨q,hq⟩
    rcases q with ⟨s,k|k|k⟩|k|⟨s,k⟩
    · simp only [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner]
      split <;> simp [S,anchor_final]
    · simp only [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner]
      by_cases H : s.val < t L <;> by_cases K : k.val < h L <;>
        simp [H,K,S,cross_left L _ hs,cross_right L _ hs,anchor_final]
    · simp only [SatelliteJetEmbedding.colMap,colHome,ownHome,marks_owner,coords_owner]
      by_cases H : s.val < t L <;> by_cases K : k.val < h L <;>
        simp [H,K,S,cross_left L _ hs,cross_right L _ hs,anchor_final]
    · exact Fin.elim0 k
    · change s.val < l at hq
      simp [SatelliteJetEmbedding.colMap,colHome,(hp ⟨s.val,hq⟩).1,
        (hp ⟨s.val,hq⟩).2,S]

/-- The ordinary triple diagonal uses the same (h=3,j=0) joint
profile as the original paper. All its coordinates are in ONE
actual ordinary block. -/
theorem ordinary_tile (hJoint : JointProvider) (L : Layout) (q : Fin L.ordinary) (E l : ℕ)
    (a b' : Fin E → Block L) (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=ordinaryBlock L q ∧ b' (ep p)=ordinaryBlock L q)
    (hl : l≤2) :
    ∃ w : Param L E → ℂ,
      min 27 (21+3*l)≤
      ((tile (matrix L E a b') (rowHome L) (colHome L E a b')
        (sector L (ordinaryBlock L q) (ordinaryBlock L q))).map (eval w)).rank := by
  let S := ordinaryBlock L q
  have ho : isOrdinary L S := by
    have H := q.isLt
    simp [S,isOrdinary,ordinaryBlock]
  have hn : S.val≠0 := Nat.ne_of_gt ho.1
  have hw : 3=bw L S := by simp [bw,hn,ho]
  have hm : 3=bm L S := by simp [bm,hn,ho]
  let ec : Fin 3 ↪ Coord L := (SatelliteCrossBlocks.castEmbed _ _ hw).trans (coordEmbed L S)
  let em : Fin 3 ↪ Mark L := (SatelliteCrossBlocks.castEmbed _ _ hm).trans (markEmbed L S)
  have hc (x : Fin 3) : blockOfCoord L (ec x)=S := coord_owner L S _
  have hM (x : Fin 3) : blockOfMark L (em x)=S := mark_owner L S _
  change ∃ w : Param L E → ℂ,prefixCount 3 0 0 l 21 0≤_
  apply SatelliteJetEmbedding.joint hJoint L a b' 0 (by decide) 0 (sector L S S) l hl ec em ep
  · intro s k H
    exact (H (by rw [hc,hM]; exact Or.inl rfl)).elim
  · intro p k
    rw [(hp p).1,(hp p).2,hc]
    exact ⟨Or.inl rfl,Or.inl rfl⟩
  · intro q
    simp [rowHome,SatelliteJetEmbedding.rowMap,hc]
  · rintro ⟨q,hq⟩
    rcases q with ⟨s,k|k|k⟩|k|⟨s,k⟩
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,hM]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,hM,hc]
    · simp [SatelliteJetEmbedding.colMap,colHome,ownHome,hM,hc]
    · exact Fin.elim0 k
    · change s.val < l at hq
      simp [SatelliteJetEmbedding.colMap,colHome,(hp ⟨s.val,hq⟩).1,
        (hp ⟨s.val,hq⟩).2,S]


end ResearchVerification.Friedland.SquareH2.SatelliteJetBlocks

end

-- ResearchVerification.Friedland.SquareH2.SatelliteMicroCross
section


/-! Different satellite groups require only the original 2-by-2
cross tile (three marks on each side, no probe). Replicate its
two factor tables on the distinct micro-satellite labels. The
selected original variation columns are then block diagonal after
reindexing by the pair of micro-satellite indices. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteMicroCross

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily SatelliteCrossBlocks
open SatelliteCrossCertificates (Data Row FullBasis entry)
open scoped BigOperators Classical

variable {u v : ℕ}

abbrev B (n : ℕ) := Fin n × Fin 2
abbrev M (n : ℕ) := Fin n × Fin 3
abbrev Pair (u v : ℕ) := Fin u × Fin v

def coordEquiv (n : ℕ) : B n ≃ Fin (2*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

def markEquiv (n : ℕ) : M n ≃ Fin (3*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 3))

/-- Every row in the macro cross belongs to one micro pair. -/
abbrev rows (u v : ℕ) := Σ _ : Pair u v,Row 2 2

abbrev cols (u v : ℕ) := Σ _ : Pair u v,SatelliteCrossCertificates.Col 2 2 3 3 0

/-- The actual literal cross matrix of repeated copies of the
small original witness. No matrix entry outside these factor
products is freely chosen. -/
noncomputable def microMatrix (D : Data 2 2 3 3 0) (u v : ℕ) :
    Matrix (rows u v) (cols u v) ℂ :=
  fun q c => if q.1=c.1 then (SatelliteCrossCertificates.matrix D q.2 c.2:ℂ) else 0

theorem micro_rank (D : Data 2 2 3 3 0) (hD : FullBasis D) (u v : ℕ) :
    (microMatrix D u v).rank=12*u*v := by
  classical
  have hcols : LinearIndependent ℂ (microMatrix D u v).col := by
    rw [Fintype.linearIndependent_iff]
    intro f hf c
    have hlocal : (∑ k : SatelliteCrossCertificates.Col 2 2 3 3 0,
        f ⟨c.1,k⟩ • ((SatelliteCrossCertificates.matrix D).map (Int.castRingHom ℂ)).col k)=0 := by
      funext i
      have H : (∑ q : cols u v, f q * microMatrix D u v ⟨c.1,i⟩ q)=0 := by
        simpa [Matrix.col] using congrFun hf (⟨c.1,i⟩ : rows u v)
      rw [Fintype.sum_sigma,Finset.sum_eq_single c.1] at H
      · simpa [microMatrix,Matrix.col,Matrix.map_apply] using H
      · intro d _ hd
        apply Finset.sum_eq_zero
        intro k _
        simp [microMatrix,Ne.symm hd]
      · intro h
        exact (h (Finset.mem_univ c.1)).elim
    exact Fintype.linearIndependent_iff.mp hD.2 (fun k => f ⟨c.1,k⟩) hlocal c.2
  rw [SatellitePrefixRank.rank_of_injective _ (Matrix.mulVec_injective_iff.mpr hcols),
    Fintype.card_sigma]
  simp [Pair,SatelliteCrossCertificates.Col,Fintype.card_prod,
    Finset.sum_const,mul_comm,mul_left_comm,mul_assoc]

set_option maxHeartbeats 2000000 in
/-- Place each repeated copy on the same actual mark and long-axis
coordinates of the corresponding macro block. The two different
macro blocks have disjoint labels. -/
theorem assembled_cross (hCross : CrossProvider) (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (i j : Block L) (hij : i≠j) (u v : ℕ)
    (hwi : bw L i=2*u) (hwj : bw L j=2*v)
    (hmi : bm L i=3*u) (hmj : bm L j=3*v) :
    ∃ w : Param L E → ℂ,12*u*v≤
      ((tile (SatelliteGlobalFamily.matrix L E a b) (rowHome L) (colHome L E a b)
        (sector L i j)).map (eval w)).rank := by
  classical
  obtain ⟨D,_,hD⟩ := hCross (0 : Fin 22) (by decide)
  change Data 2 2 3 3 0 at D
  let ey : B u ↪ Coord L := ((coordEquiv u).toEmbedding.trans
    (castEmbed _ _ hwi.symm)).trans (coordEmbed L i)
  let ez : B v ↪ Coord L := ((coordEquiv v).toEmbedding.trans
    (castEmbed _ _ hwj.symm)).trans (coordEmbed L j)
  let er : M u ↪ Mark L := ((markEquiv u).toEmbedding.trans
    (castEmbed _ _ hmi.symm)).trans (markEmbed L i)
  let es : M v ↪ Mark L := ((markEquiv v).toEmbedding.trans
    (castEmbed _ _ hmj.symm)).trans (markEmbed L j)
  have hY (q : B u) : blockOfCoord L (ey q)=i := coord_owner L i _
  have hZ (q : B v) : blockOfCoord L (ez q)=j := coord_owner L j _
  have hR (q : M u) : blockOfMark L (er q)=i := mark_owner L i _
  have hS (q : M v) : blockOfMark L (es q)=j := mark_owner L j _
  let rx (p : M u) (l : Fin 3) : ℂ := entry D.rx 3 p.2.val l.val
  let sx (p : M v) (l : Fin 3) : ℂ := entry D.sx 3 p.2.val l.val
  let ry (p : M u) (k : B u) : ℂ :=
    if p.1=k.1 then (entry D.ry 2 p.2.val k.2.val:ℂ) else 0
  let sz (p : M v) (k : B v) : ℂ :=
    if p.1=k.1 then (entry D.sz 2 p.2.val k.2.val:ℂ) else 0
  let x (p : Mark L) : Fin 3 → ℂ := extend er rx p+extend es sx p
  let y := extend2 er ey ry
  let z := extend2 es ez sz
  let rad : Fin E → Coord L → ℂ := fun _ _ => 0
  have hdisj (p : M u) (q : M v) : er p≠es q := by
    intro H
    exact hij ((hR p).symm.trans ((congrArg (blockOfMark L) H).trans (hS q)))
  have hxR (p : M u) : x (er p)=rx p := by
    have H : extend es sx (er p)=0 :=
      extend_zero es sx (er p) (fun q h => (hdisj p q h.symm).elim)
    simp [x,extend_apply,H]
  have hxS (p : M v) : x (es p)=sx p := by
    have H : extend er rx (es p)=0 :=
      extend_zero er rx (es p) (fun q h => (hdisj q p h).elim)
    simp [x,extend_apply,H]
  have hy : Supported L y := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exact (h (by rw [← hp',← hk',hR,hY]; exact Or.inl rfl)).elim
  have hz : Supported L z := by
    intro p k h
    apply extend2_zero
    intro p' k' hp' hk'
    exact (h (by rw [← hp',← hk',hS,hZ]; exact Or.inl rfl)).elim
  let row (q : rows u v) : Rows L :=
    (q.2.1,ey (q.1.1,q.2.2.1),ez (q.1.2,q.2.2.2))
  let col (c : cols u v) : SatelliteSquareSupport.Col L E :=
    match c.2 with
    | .inl (p,k) => .inl (er (c.1.1,p),.inr (.inr (ez (c.1.2,k))))
    | .inr (.inl (p,k)) => .inl (es (c.1.2,p),.inr (.inl (ey (c.1.1,k))))
    | .inr (.inr (p,_)) => Fin.elim0 p
  let w := pack L E x y z rad rad
  refine ⟨w,?_⟩
  suffices H : (microMatrix D u v).rank≤((tile (SatelliteGlobalFamily.matrix L E a b) (rowHome L) (colHome L E a b) (sector L i j)).map (eval w)).rank by
    rwa [micro_rank D hD] at H
  apply tile_rank_of_entries L E a b (sector L i j) row col
    (by intro q; simp [row,rowHome,hY,hZ])
    (by
      rintro ⟨⟨p,q⟩,⟨s,k⟩|⟨s,k⟩|⟨s,k⟩⟩
      · simp [col,colHome,ownHome,hR,hZ]
      · simp [col,colHome,ownHome,hS,hY]
      · exact Fin.elim0 s)
    w (microMatrix D u v)
  intro q c
  rw [show w=pack L E x y z rad rad from rfl,
    eval_pack L E a b x y z rad rad hy hz (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  rcases q with ⟨⟨p,q⟩,l,k,n⟩
  rcases c with ⟨⟨p',q'⟩,⟨s,j'⟩|⟨s,j'⟩|⟨s,j'⟩⟩
  · change (if ez (q',j')=ez (q,n) then x (er (p',s)) l*y (er (p',s)) (ey (p,k)) else 0)=
      if (p,q)=(p',q') then (SatelliteCrossCertificates.matrix D (l,k,n) (.inl (s,j')):ℂ) else 0
    have hE : ez (q',j')=ez (q,n) ↔ q'=q ∧ j'=n := by
      constructor
      · intro H
        exact Prod.mk.inj (ez.injective H)
      · rintro ⟨rfl,rfl⟩
        rfl
    have hx : x (er (p',s)) l=rx (p',s) l := congrFun (hxR (p',s)) l
    have hY' : y (er (p',s)) (ey (p,k))=ry (p',s) (p,k) :=
      extend2_apply er ey ry (p',s) (p,k)
    rw [hx,hY']
    by_cases hp : p'=p
    · subst p'
      by_cases hq : q'=q
      · subst q'
        by_cases hj : j'=n
        · subst j'
          simp [ry,rx,SatelliteCrossCertificates.matrix,Int.cast_mul]
        · have hn : ez (q,j')≠ez (q,n) := fun H => hj (hE.mp H).2
          simp [hn,hj,SatelliteCrossCertificates.matrix]
      · have hn : ez (q',j')≠ez (q,n) := fun H => hq (hE.mp H).1
        have hpair : (p,q)≠(p,q') := fun H => hq (congrArg Prod.snd H).symm
        simp [hn,hpair]
    · have hpair : (p,q)≠(p',q') := fun H => hp (congrArg Prod.fst H).symm
      simp [ry,hp,hpair]
  · change (if ey (p',j')=ey (p,k) then x (es (q',s)) l*z (es (q',s)) (ez (q,n)) else 0)=
      if (p,q)=(p',q') then (SatelliteCrossCertificates.matrix D (l,k,n) (.inr (.inl (s,j'))):ℂ) else 0
    have hE : ey (p',j')=ey (p,k) ↔ p'=p ∧ j'=k := by
      constructor
      · intro H
        exact Prod.mk.inj (ey.injective H)
      · rintro ⟨rfl,rfl⟩
        rfl
    have hx : x (es (q',s)) l=sx (q',s) l := congrFun (hxS (q',s)) l
    have hZ' : z (es (q',s)) (ez (q,n))=sz (q',s) (q,n) :=
      extend2_apply es ez sz (q',s) (q,n)
    rw [hx,hZ']
    by_cases hq : q'=q
    · subst q'
      by_cases hp : p'=p
      · subst p'
        by_cases hj : j'=k
        · subst j'
          simp [sz,sx,SatelliteCrossCertificates.matrix,Int.cast_mul]
        · have hn : ey (p,j')≠ey (p,k) := fun H => hj (hE.mp H).2
          simp [hn,hj,SatelliteCrossCertificates.matrix]
      · have hn : ey (p',j')≠ey (p,k) := fun H => hp (hE.mp H).1
        have hpair : (p,q)≠(p',q) := fun H => hp (congrArg Prod.fst H).symm
        simp [hn,hpair]
    · have hpair : (p,q)≠(p',q') := fun H => hq (congrArg Prod.snd H).symm
      simp [sz,hq,hpair]
  · exact Fin.elim0 s


end ResearchVerification.Friedland.SquareH2.SatelliteMicroCross

end

-- ResearchVerification.Friedland.SquareH2.SatelliteSectorDispatch
section




/-! Exhaustive list of allowed numerical tile types and the exact
local-rank consequence of each. The final missing enumeration is
purely arithmetic: prove that every sector of the explicit layout
has one of these types and the signed charges match its dimensions.
No local geometric rank premise is included in the certificate. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSectorDispatch

open SatelliteRestrictedProviders

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily SatelliteSectorAccounting
open SatelliteJetTemplates (n)
open SatelliteJetPrefixApplication (prefixCount)
open SatelliteJetLibrary (crossProfile jointProfile crossDeficit jointDeficit)
open scoped BigOperators Nat Classical

open SatelliteCrossLibrary (profile)

/-- Every listed tile type has the required genuine local rank.
The input is only its actual numerical placement and allocated
probe prefix. No new geometric assumption. -/
theorem local_rank (hCross : CrossProvider) (hJet : JetCrossProvider)
    (hJoint : JointProvider) (L : Layout) (ha : L.anchor.val < 3) (E : ℕ) (a b : Fin E → Block L)
    {s : Sector L} {i j : Block L} {R D : ℕ} (hc : TileCase L s i j R D)
    (l : ℕ) (hl : l ≤(D+2)/3) (ep : Fin l ↪ Fin E)
    (hp : ∀ p,a (ep p)=i ∧ b (ep p)=j) :
    ∃ w : Param L E → ℂ,R-D+min (3*l) D ≤
      ((tile (matrix L E a b) (rowHome L) (colHome L E a b) s).map (eval w)).rank := by
  classical
  cases hc with
  | empty s i j => exact ⟨fun _ => 0,by simp⟩
  | ordinary q =>
    obtain ⟨w,hw⟩ := SatelliteJetBlocks.ordinary_tile hJoint L q E l a b ep hp (by omega)
    exact ⟨w,by omega⟩
  | forward i j hne k hb hc hr hs =>
    have hl' : l ≤(profile k).e := by omega
    obtain ⟨w,hw⟩ := SatelliteCrossBlocks.from_blocks hCross L E a b i j hne k l hl'
      hb hc hr hs ep hp
    have H := SatelliteCrossLibrary.profile_card k
    rw [Nat.mul_assoc 3 (profile k).b (profile k).c] at H
    rw [← hb,← hc,← hr,← hs] at hw
    exact ⟨w,by omega⟩
  | reverse i j hne k hb hc hr hs =>
    have hl' : l ≤(profile k).e := by omega
    obtain ⟨w,hw⟩ := SatelliteCrossBlocks.reverse_blocks hCross L E a b i j hne k l hl'
      hb hc hr hs ep hp
    have H := SatelliteCrossLibrary.profile_card k
    rw [Nat.mul_assoc 3 (profile k).b (profile k).c] at H
    rw [← hb,← hc,← hr,← hs] at hw
    exact ⟨w,by omega⟩
  | micro i j hne u v hwi hwj hmi hmj =>
    obtain ⟨w,hw⟩ := SatelliteMicroCross.assembled_cross hCross L E a b i j hne u v hwi hwj hmi hmj
    exact ⟨w,by simpa using hw⟩
  | full q =>
    have hl' : l ≤(crossProfile L.anchor).p := by rwa [Profiles.cross_cap]
    obtain ⟨w,hw⟩ := SatelliteJetBlocks.full_tile hJet L ha q E l a b ep hp hl'
    change prefixCount (SatelliteJetLibrary.anchorWidth L.anchor) 3 0 l
      (crossProfile L.anchor).baseRank (crossProfile L.anchor).fillRank-
        3*(SatelliteJetLibrary.anchorWidth L.anchor)*(SatelliteJetLibrary.anchorWidth L.anchor) ≤_ at hw
    rw [Profiles.cross_count] at hw
    exact ⟨w,hw⟩
  | joint =>
    have hl' : l ≤(jointProfile L.anchor L.residual 0).p := by rwa [Profiles.joint_cap]
    obtain ⟨w,hw⟩ := SatelliteJetBlocks.joint_tile hJoint L ha E l a b ep hp hl'
    change prefixCount (SatelliteJetLibrary.anchorWidth L.anchor) L.residual.val 0 l
      (jointProfile L.anchor L.residual 0).baseRank 0 ≤_ at hw
    rw [Profiles.joint_count] at hw
    exact ⟨w,hw⟩

set_option maxHeartbeats 1500000 in
/-- Once the exact arithmetic classification is established, every
width and every external prefix has the original expected mixed rank.
The local ranks are supplied by the actual finite witnesses above. -/
theorem rank_of_plan (hCross : CrossProvider) (hJet : JetCrossProvider)
    (hJoint : JointProvider) (L : Layout) (ha : L.anchor.val < 3) (P : BudgetPlan L) (E : ℕ) :
    ∃ (a b : Fin E → Block L) (w : Param L E → ℂ),
      min (3*(width L)^2) (marks L*(2*width L+1)+3*E) ≤
        ((matrix L E a b).map (eval w)).rank := by
  classical
  let last := jet (blocks L) (blocks L-1)
  let R : Fin (last+1) → ℕ := rows L
  let D : Fin (last+1) → ℕ := deficits L
  let c := cap D
  let a := SatelliteProbeAllocation.source L c E (sectorCount L) P.left
  let b := SatelliteProbeAllocation.source L c E (sectorCount L) P.right
  have hdiv (i : Fin last) : D i.castSucc%3=0 := by
    apply P.divisible i.castSucc
    have hi := i.isLt
    change i.val+1 < last+1
    omega
  have hlocal (s : Sector L) : ∃ w : Param L E → ℂ,
      need R D E s ≤((tile (matrix L E a b) (rowHome L)
        (colHome L E a b) s).map (eval w)).rank := by
    let l := SatelliteProbeAllocation.count c E s.val
    have hl : l ≤(deficits L s+2)/3 := by
      have H := SatelliteProbeAllocation.count_le c E s.val
      change l ≤ cap D s.val at H
      exact H.trans_eq (cap_at D s)
    obtain ⟨w,hw⟩ := local_rank hCross hJet hJoint L ha E a b (P.classify s) l hl
      (SatelliteProbeAllocation.embed c E s.val)
      (fun p => ⟨SatelliteProbeAllocation.source_embed L c E (sectorCount L) P.left s p,
        SatelliteProbeAllocation.source_embed L c E (sectorCount L) P.right s p⟩)
    exact ⟨w,hw⟩
  obtain ⟨w,hw⟩ := global_rank L E a b (need R D E) hlocal
  change (∑ i : Fin (last+1), need R D E i) ≤ ((matrix L E a b).map (eval w)).rank at hw
  rw [sum_need R D E P.fit hdiv] at hw
  have hr : (∑ i,R i)=3*(width L)^2 := sum_rows L
  have hd : (∑ i,D i)+marks L*(2*width L+1)=3*(width L)^2 :=
    sum_deficits L P.nonnegative
  have hbase : (∑ i,R i)-(∑ i,D i)=marks L*(2*width L+1) := by omega
  rw [hbase,hr] at hw
  exact ⟨a,b,w,hw⟩


end ResearchVerification.Friedland.SquareH2.SatelliteSectorDispatch

end

-- ResearchVerification.Friedland.SquareH2.SatelliteSectorFibers
section


/-! Symbolic classification of every finite fiber of the actual
sector map. The numerical sector IDs have gaps; those gaps are
empty sectors, not extra point labels. A pure sector has one ordered
macro pair, a full jet has three, and the final jet has four. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSectorFibers

open SatelliteSquareLayout SatelliteSquareSupport SatelliteSectorAccounting
open scoped BigOperators Nat Classical

abbrev Key (L : Layout) := Pair L ⊕ Block L

def key (L : Layout) (p : Pair L) : Key L :=
  if p.1=anchorBlock L then
    if p.2=anchorBlock L then .inr (residualBlock L)
    else if isSatellite L p.2 then .inr p.2 else .inl p
  else if p.2=anchorBlock L then
    if isSatellite L p.1 then .inr p.1 else .inl p
  else if p.1=p.2 ∧ isSatellite L p.1 then .inr p.1 else .inl p

def encode (L : Layout) : Key L → ℕ
  | .inl p =>
    if p.1=anchorBlock L ∨ p.2=anchorBlock L then
      late (blocks L) p.1.val p.2.val
    else early (blocks L) p.1.val p.2.val
  | .inr b => jet (blocks L) b.val

theorem anchor_iff (L : Layout) (b : Block L) :
    b=anchorBlock L ↔ b.val=0 := by
  constructor
  · intro H
    rw [H]
    rfl
  · intro H
    apply Fin.ext
    exact H

theorem residual_val (L : Layout) :
    (residualBlock L).val=blocks L-1 := by
  change L.ordinary+L.full+1 = L.ordinary+L.full+2-1
  omega

theorem residual_isSatellite (L : Layout) : isSatellite L (residualBlock L) := by
  change L.ordinary < L.ordinary+L.full+1
  omega

theorem sat_ne_anchor (L : Layout) (b : Block L) (hb : isSatellite L b) :
    b≠anchorBlock L := by
  intro H
  rw [H] at hb
  change L.ordinary < 0 at hb
  omega

/-- Early encodings are injective on the actual bounded pairs. -/
theorem early_injective (L : Layout) :
    Function.Injective (fun p : Pair L => early (blocks L) p.1.val p.2.val) := by
  intro p q H
  change p.1.val*blocks L+p.2.val=q.1.val*blocks L+q.2.val at H
  have h₁ := p.2.isLt
  have h₂ := q.2.isLt
  have hfst : p.1=q.1 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hp|hq
    · have hlt : p.1.val+1 ≤ q.1.val := by
        change p.1.val < q.1.val at hp
        omega
      have hm := Nat.mul_le_mul_right (blocks L) hlt
      rw [Nat.add_mul,one_mul] at hm
      omega
    · have hlt : q.1.val+1 ≤ p.1.val := by
        change q.1.val < p.1.val at hq
        omega
      have hm := Nat.mul_le_mul_right (blocks L) hlt
      rw [Nat.add_mul,one_mul] at hm
      omega
  have hsnd : p.2=q.2 := by
    apply Fin.ext
    rw [hfst] at H
    omega
  exact Prod.ext hfst hsnd

theorem encode_pure_lt (L : Layout) (p : Pair L) :
    encode L (.inl p) < jet (blocks L) 0 := by
  change (if p.1=anchorBlock L ∨ p.2=anchorBlock L then
    late (blocks L) p.1.val p.2.val
    else early (blocks L) p.1.val p.2.val) < jet (blocks L) 0
  split_ifs
  · exact late_lt _ _ _ p.1.isLt p.2.isLt
  · have H := late_lt (blocks L) p.1.val p.2.val p.1.isLt p.2.isLt
    unfold late at H
    omega

theorem encode_injective (L : Layout) : Function.Injective (encode L) := by
  intro p q H
  rcases p with p|p <;> rcases q with q|q
  · apply congrArg Sum.inl
    change (if p.1=anchorBlock L ∨ p.2=anchorBlock L then late (blocks L) p.1.val p.2.val
      else early (blocks L) p.1.val p.2.val)=
      (if q.1=anchorBlock L ∨ q.2=anchorBlock L then late (blocks L) q.1.val q.2.val
      else early (blocks L) q.1.val q.2.val) at H
    split_ifs at H
    · apply early_injective L
      change early (blocks L) p.1.val p.2.val =
        early (blocks L) q.1.val q.2.val
      unfold late at H
      omega
    · have h := early_lt (blocks L) q.1.val q.2.val q.1.isLt q.2.isLt
      unfold late at H
      omega
    · have h := early_lt (blocks L) p.1.val p.2.val p.1.isLt p.2.isLt
      unfold late at H
      omega
    · exact early_injective L H
  · have hp := encode_pure_lt L p
    change encode L (.inl p)=jet (blocks L) q.val at H
    rw [H] at hp
    unfold jet at hp
    omega
  · have hq := encode_pure_lt L q
    change jet (blocks L) p.val=encode L (.inl q) at H
    rw [← H] at hq
    unfold jet at hq
    omega
  · apply congrArg Sum.inr
    apply Fin.ext
    change jet (blocks L) p.val=jet (blocks L) q.val at H
    unfold jet at H
    omega

theorem home_encode (L : Layout) (p : Pair L) :
    (homePair L p).val=encode L (key L p) := by
  rcases p with ⟨i,j⟩
  change home (blocks L) L.ordinary i.val j.val=_
  have hA : (anchorBlock L).val=0 := rfl
  by_cases hi : i=anchorBlock L
  · subst i
    by_cases hj : j=anchorBlock L
    · subst j
      change jet (blocks L) (blocks L-1)=jet (blocks L) (residualBlock L).val
      rw [residual_val]
    · have hj0 : j.val≠0 := fun H => hj ((anchor_iff L j).mpr H)
      by_cases hs : isSatellite L j
      · have H : L.ordinary < j.val := hs
        rw [show key L (anchorBlock L,j)=.inr j from by simp [key,hj,hs]]
        change home (blocks L) L.ordinary (anchorBlock L).val j.val=jet (blocks L) j.val
        simp [home,hA,hj0,H]
      · have H : ¬L.ordinary < j.val := hs
        rw [show key L (anchorBlock L,j)=.inl (anchorBlock L,j) from by simp [key,hj,hs]]
        change home (blocks L) L.ordinary (anchorBlock L).val j.val=
          (if anchorBlock L=anchorBlock L ∨ j=anchorBlock L then
            late (blocks L) (anchorBlock L).val j.val
          else early (blocks L) (anchorBlock L).val j.val)
        simp [home,hA,hj0,H]
  · have hi0 : i.val≠0 := fun H => hi ((anchor_iff L i).mpr H)
    by_cases hj : j=anchorBlock L
    · subst j
      by_cases hs : isSatellite L i
      · have H : L.ordinary < i.val := hs
        rw [show key L (i,anchorBlock L)=.inr i from by simp [key,hi,hs]]
        change home (blocks L) L.ordinary i.val (anchorBlock L).val=jet (blocks L) i.val
        simp [home,hA,hi0,H]
      · have H : ¬L.ordinary < i.val := hs
        rw [show key L (i,anchorBlock L)=.inl (i,anchorBlock L) from by simp [key,hi,hs]]
        change home (blocks L) L.ordinary i.val (anchorBlock L).val=
          (if i=anchorBlock L ∨ anchorBlock L=anchorBlock L then
            late (blocks L) i.val (anchorBlock L).val
          else early (blocks L) i.val (anchorBlock L).val)
        simp [home,hA,hi0,H]
    · have hj0 : j.val≠0 := fun H => hj ((anchor_iff L j).mpr H)
      have he : i.val=j.val ↔ i=j := ⟨Fin.ext,congrArg Fin.val⟩
      by_cases hjet : i=j ∧ isSatellite L i
      · obtain ⟨rfl,hs⟩ := hjet
        have H : L.ordinary < i.val := hs
        rw [show key L (i,i)=.inr i from by simp [key,hi,hs]]
        change home (blocks L) L.ordinary i.val i.val=jet (blocks L) i.val
        simp [home,hi0,H]
      · have H : ¬(i.val=j.val ∧ L.ordinary < i.val) :=
          fun H => hjet ⟨he.mp H.1,H.2⟩
        rw [show key L (i,j)=.inl (i,j) from by simp [key,hi,hj,hjet]]
        change home (blocks L) L.ordinary i.val j.val=
          (if i=anchorBlock L ∨ j=anchorBlock L then
            late (blocks L) i.val j.val else early (blocks L) i.val j.val)
        simp [home,hi0,hj0,H,hi,hj]

theorem home_eq_iff (L : Layout) (p q : Pair L) :
    homePair L p=homePair L q ↔ key L p=key L q := by
  constructor
  · intro H
    apply encode_injective L
    rw [← home_encode,← home_encode,H]
  · intro H
    apply Fin.ext
    rw [home_encode,home_encode,H]

theorem pure_key (L : Layout) (p q : Pair L) (H : key L p=.inl q) :
    p=q := by
  unfold key at H
  split_ifs at H <;> simp_all

theorem pure_fiber (L : Layout) (p q : Pair L) (H : key L p=.inl p) :
    homePair L q=homePair L p ↔ q=p := by
  rw [home_eq_iff,H]
  constructor
  · exact pure_key L q p
  · rintro rfl
    exact H

theorem pure_not_anchor_diag (L : Layout) (p : Pair L) (H : key L p=.inl p) :
    ¬(p.1=anchorBlock L ∧ p.2=anchorBlock L) := by
  rintro ⟨hi,hj⟩
  simp [key,hi,hj] at H

theorem pure_not_anchor_sat (L : Layout) (p : Pair L) (H : key L p=.inl p) :
    ¬(p.1=anchorBlock L ∧ isSatellite L p.2) ∧
      ¬(p.2=anchorBlock L ∧ isSatellite L p.1) := by
  constructor
  · rintro ⟨hi,hs⟩
    have hn := sat_ne_anchor L p.2 hs
    simp [key,hi,hn,hs] at H
  · rintro ⟨hj,hs⟩
    have hn := sat_ne_anchor L p.1 hs
    simp [key,hj,hn,hs] at H

theorem pure_diag_ordinary (L : Layout) (i : Block L)
    (H : key L (i,i)=.inl (i,i)) : isOrdinary L i := by
  have hn : i≠anchorBlock L := by
    intro hi
    simp [key,hi] at H
  have h0 : i.val≠0 := fun H => hn ((anchor_iff L i).mpr H)
  have hs : ¬isSatellite L i := by
    intro hs
    simp [key,hn,hs] at H
  change ¬L.ordinary < i.val at hs
  exact ⟨by omega,by omega⟩

theorem pure_earlier (L : Layout) (p : Pair L) (H : key L p=.inl p) :
    (homePair L p).val+1 < sectorCount L := by
  rw [home_encode,H]
  have h := encode_pure_lt L p
  have hN : 2 ≤ blocks L := by unfold blocks; omega
  unfold sectorCount jet at *
  omega

theorem jet_key_satellite (L : Layout) (p : Pair L) (S : Block L)
    (H : key L p=.inr S) : isSatellite L S := by
  unfold key at H
  split_ifs at H <;> simp_all
  all_goals first
    | exact residual_isSatellite L
    | rw [← H]; exact residual_isSatellite L
    | aesop

/-- The exact fiber of a jet sector. Only the residual jet also
contains the anchor diagonal. -/
theorem jet_key_iff (L : Layout) (S : Block L) (hs : isSatellite L S)
    (p : Pair L) :
    key L p=.inr S ↔
      p=(S,S) ∨ p=(anchorBlock L,S) ∨ p=(S,anchorBlock L) ∨
        (S=residualBlock L ∧ p=(anchorBlock L,anchorBlock L)) := by
  rcases p with ⟨i,j⟩
  have hSa := sat_ne_anchor L S hs
  have hAS : anchorBlock L ≠ S := Ne.symm hSa
  by_cases hi : i=anchorBlock L
  · subst i
    by_cases hj : j=anchorBlock L
    · subst j
      simp_all [key]; aesop
    · by_cases hjs : isSatellite L j
      · simp_all [key]
      · have hjS : j≠S := fun H => hjs (H.symm ▸ hs)
        simp_all [key]
  · by_cases hj : j=anchorBlock L
    · subst j
      by_cases his : isSatellite L i
      · simp_all [key]
      · have hiS : i≠S := fun H => his (H.symm ▸ hs)
        simp_all [key]
    · by_cases hij : i=j
      · subst j
        by_cases his : isSatellite L i
        · simp_all [key]
        · have hiS : i≠S := fun H => his (H.symm ▸ hs)
          simp_all [key]
      · have h : ¬(i=j ∧ isSatellite L i) := fun H => hij H.1
        simp_all [key]; aesop

theorem jet_self (L : Layout) (S : Block L) (hs : isSatellite L S) :
    key L (S,S)=.inr S :=
  (jet_key_iff L S hs (S,S)).mpr (Or.inl rfl)

theorem jet_fiber (L : Layout) (S : Block L) (hs : isSatellite L S)
    (p : Pair L) :
    homePair L p=sector L S S ↔
      p=(S,S) ∨ p=(anchorBlock L,S) ∨ p=(S,anchorBlock L) ∨
        (S=residualBlock L ∧ p=(anchorBlock L,anchorBlock L)) := by
  change homePair L p=homePair L (S,S) ↔ _
  rw [home_eq_iff,jet_self L S hs,jet_key_iff L S hs]

theorem full_earlier (L : Layout) (q : Fin L.full) :
    (sector L (fullBlock L q) (fullBlock L q)).val+1 < sectorCount L := by
  have hs : isSatellite L (fullBlock L q) := by
    change L.ordinary < L.ordinary+1+q.val
    omega
  change (homePair L (fullBlock L q,fullBlock L q)).val+1 <_
  rw [home_encode,jet_self L _ hs]
  change jet (blocks L) (L.ordinary+1+q.val)+1 <_
  unfold sectorCount jet blocks
  have hq := q.isLt
  omega

theorem final_value (L : Layout) :
    (sector L (residualBlock L) (residualBlock L)).val+1=sectorCount L := by
  change (homePair L (residualBlock L,residualBlock L)).val+1=_
  rw [home_encode,jet_self L _ (residual_isSatellite L)]
  change jet (blocks L) (residualBlock L).val+1=_
  rw [residual_val]
  rfl

/-- The exact push-sum on an empty fiber. -/
theorem push_empty (L : Layout) (s : Sector L) (g : Pair L → ℤ)
    (H : ∀ p,homePair L p≠s) :
    push (homePair L) g s=0 := by
  unfold push
  simp [H]

theorem push_pure (L : Layout) (p : Pair L) (g : Pair L → ℤ)
    (H : key L p=.inl p) :
    push (homePair L) g (homePair L p)=g p := by
  classical
  unfold push
  simp_rw [pure_fiber L p _ H]
  simp

/-- The four indicators are disjoint; this is why the signed charge
of a satellite diagonal may be added before truncating. -/
theorem push_jet (L : Layout) (S : Block L) (hs : isSatellite L S)
    (g : Pair L → ℤ) :
    push (homePair L) g (sector L S S)=
      g (S,S)+g (anchorBlock L,S)+g (S,anchorBlock L)+
        (if S=residualBlock L then g (anchorBlock L,anchorBlock L) else 0) := by
  classical
  let A := anchorBlock L
  have hn : S≠A := sat_ne_anchor L S hs
  have H (p : Pair L) :
      (if homePair L p=sector L S S then g p else 0)=
        (if p=(S,S) then g p else 0)+
        (if p=(A,S) then g p else 0)+
        (if p=(S,A) then g p else 0)+
        (if S=residualBlock L ∧ p=(A,A) then g p else 0) := by
    simp only [jet_fiber L S hs]
    change (if p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
      (S=residualBlock L ∧ p=(A,A)) then g p else 0)=_
    by_cases h₁ : p=(S,S)
    · have h₂ : p≠(A,S) := fun h => hn (congrArg Prod.fst (h₁.symm.trans h))
      have h₃ : p≠(S,A) := fun h => hn (congrArg Prod.snd (h₁.symm.trans h))
      have h₄ : ¬(S=residualBlock L ∧ p=(A,A)) :=
        fun h => hn (congrArg Prod.fst (h₁.symm.trans h.2))
      have hp : p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
          (S=residualBlock L ∧ p=(A,A)) := Or.inl h₁
      simp only [if_pos hp,if_pos h₁,if_neg h₂,if_neg h₃,if_neg h₄,add_zero]
    · by_cases h₂ : p=(A,S)
      · have h₃ : p≠(S,A) := fun h => hn (congrArg Prod.snd (h₂.symm.trans h))
        have h₄ : ¬(S=residualBlock L ∧ p=(A,A)) :=
          fun h => hn (congrArg Prod.snd (h₂.symm.trans h.2))
        have hp : p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
            (S=residualBlock L ∧ p=(A,A)) := Or.inr (Or.inl h₂)
        simp only [if_pos hp,if_neg h₁,if_pos h₂,if_neg h₃,if_neg h₄,zero_add,add_zero]
      · by_cases h₃ : p=(S,A)
        · have h₄ : ¬(S=residualBlock L ∧ p=(A,A)) :=
            fun h => hn (congrArg Prod.fst (h₃.symm.trans h.2))
          have hp : p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
              (S=residualBlock L ∧ p=(A,A)) := Or.inr (Or.inr (Or.inl h₃))
          simp only [if_pos hp,if_neg h₁,if_neg h₂,if_pos h₃,if_neg h₄,zero_add,add_zero]
        · by_cases h₄ : S=residualBlock L ∧ p=(A,A)
          · have hp : p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
                (S=residualBlock L ∧ p=(A,A)) := Or.inr (Or.inr (Or.inr h₄))
            simp only [if_pos hp,if_neg h₁,if_neg h₂,if_neg h₃,if_pos h₄,zero_add]
          · have hp : ¬(p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
                (S=residualBlock L ∧ p=(A,A))) := by
              rintro (h|h|h|h)
              · exact h₁ h
              · exact h₂ h
              · exact h₃ h
              · exact h₄ h
            simp only [if_neg hp,if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₄,zero_add]
  unfold push
  simp_rw [H]
  simp only [Finset.sum_add_distrib]
  have Hlast :
      (∑ p : Pair L,if S=residualBlock L ∧ p=(A,A) then g p else 0)=
        if S=residualBlock L then g (A,A) else 0 := by
    split <;> rename_i H'
    · simp [H']
    · simp [H']
  rw [Hlast]
  simp [A]


end ResearchVerification.Friedland.SquareH2.SatelliteSectorFibers

end

-- ResearchVerification.Friedland.SquareH2.SatelliteBudgetPlan
section



/-! Exact symbolic BudgetPlan for every square layout. Only bounded
anchor/residual types are enumerated. The number of ordinary and
full satellite blocks remains arbitrary. No geometric rank witness
is an assumption of this arithmetic module. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteBudgetPlan

open SatelliteSquareLayout SatelliteSquareSupport SatelliteSectorAccounting
open SatelliteSectorFibers SatelliteSectorDispatch
open SatelliteCrossLibrary (profile profile_card)
open SatelliteJetLibrary (crossDeficit jointDeficit)
open scoped BigOperators Nat Classical

theorem ordinary_index (L : Layout) (i : Block L) (hi : isOrdinary L i) :
    ∃ q : Fin L.ordinary,i=ordinaryBlock L q := by
  have h₀ := hi.1
  have h₁ := hi.2
  refine ⟨⟨i.val-1,by omega⟩,?_⟩
  apply Fin.ext
  change i.val=i.val-1+1
  omega

theorem full_index (L : Layout) (i : Block L)
    (hi : isSatellite L i) (hr : i≠residualBlock L) :
    ∃ q : Fin L.full,i=fullBlock L q := by
  have h₀ : L.ordinary < i.val := hi
  have h₁ := i.isLt
  change i.val < L.ordinary+L.full+2 at h₁
  have hn : i.val≠L.ordinary+L.full+1 := fun H => hr (Fin.ext H)
  refine ⟨⟨i.val-L.ordinary-1,by omega⟩,?_⟩
  apply Fin.ext
  change i.val=L.ordinary+1+(i.val-L.ordinary-1)
  omega

theorem ordinary_positive (L : Layout) (i : Block L) (hi : isOrdinary L i) :
    0 < L.ordinary := by
  have h₀ := hi.1
  have h₁ := hi.2
  omega

theorem ordinary_dims (L : Layout) (i : Block L) (hi : isOrdinary L i) :
    bw L i=3 ∧ bm L i=3 := by
  obtain ⟨q,rfl⟩ := ordinary_index L i hi
  exact ordinary_shape L q

theorem satellite_dims (L : Layout) (i : Block L) (hi : isSatellite L i) :
    ∃ u : ℕ,bw L i=2*u ∧ bm L i=3*u := by
  by_cases hr : i=residualBlock L
  · subst i
    exact ⟨L.residual.val,(residual_shape L).1,(residual_shape L).2⟩
  · obtain ⟨q,rfl⟩ := full_index L i hi hr
    exact ⟨3,(full_shape L q).1,(full_shape L q).2⟩

theorem neither_ordinary_nor_anchor (L : Layout) (i : Block L)
    (ho : ¬isOrdinary L i) (ha : i≠anchorBlock L) : isSatellite L i := by
  have h₀ : i.val≠0 := fun H => ha ((anchor_iff L i).mpr H)
  unfold isOrdinary at ho
  unfold isSatellite
  omega

/-- Exact finite profile lookup when the other block is a genuine
ordinary triple. Width zero is handled separately, and the
width-six/eight-mark anchor cannot coexist with an ordinary block. -/
theorem against_ordinary (L : Layout) (i : Block L) (hO : 0 < L.ordinary) :
    (bw L i=0 ∧ bm L i=0) ∨
    ∃ k : Fin 22,(profile k).b=bw L i ∧ (profile k).c=3 ∧
      (profile k).r=bm L i ∧ (profile k).s=3 := by
  rcases block_cases L i with hi|ho|hf|hr
  · subst i
    right
    have hbw : bw L (anchorBlock L)=h L := rfl
    have hbm : bm L (anchorBlock L)=t L := rfl
    have h6 : h L≠6 := by
      intro H
      have ha : L.anchor.val=3 := by
        change 3+L.anchor.val=6 at H
        omega
      have h := L.six_only ha
      omega
    rcases anchor_shape L with H|H|H|H
    · exact ⟨4,by rw [hbw,H.1]; rfl,rfl,by rw [hbm,H.2]; rfl,rfl⟩
    · exact ⟨5,by rw [hbw,H.1]; rfl,rfl,by rw [hbm,H.2]; rfl,rfl⟩
    · exact ⟨6,by rw [hbw,H.1]; rfl,rfl,by rw [hbm,H.2]; rfl,rfl⟩
    · exact (h6 H.1).elim
  · right
    obtain ⟨hw,hm⟩ := ordinary_dims L i ho
    exact ⟨4,by rw [hw]; rfl,rfl,by rw [hm]; rfl,rfl⟩
  · right
    have hs : isSatellite L i := hf.1
    have hne : i≠residualBlock L := by
      intro H
      have H' : i.val=L.ordinary+L.full+1 := congrArg Fin.val H
      have hF := hf.2
      omega
    obtain ⟨q,rfl⟩ := full_index L i hs hne
    obtain ⟨hw,hm⟩ := full_shape L q
    exact ⟨3,by rw [hw]; rfl,rfl,by rw [hm]; rfl,rfl⟩
  · subst i
    obtain ⟨hw,hm⟩ := residual_shape L
    have hj := L.residual.isLt
    have h : L.residual.val=0 ∨ L.residual.val=1 ∨ L.residual.val=2 := by omega
    rcases h with h|h|h
    · left
      rw [hw,hm,h]
      decide
    · right
      exact ⟨1,by rw [hw,h]; rfl,rfl,by rw [hm,h]; rfl,rfl⟩
    · right
      exact ⟨2,by rw [hw,h]; rfl,rfl,by rw [hm,h]; rfl,rfl⟩

/-- Every field below is an explicit arithmetic assertion about
one actual sector. This packages the same equalities before the
conversion of signed charges to natural numbers. -/
structure Located (L : Layout) (s : Sector L) where
  i : Block L
  j : Block L
  R : ℕ
  D : ℕ
  shape : TileCase L s i j R D
  row_eq : rowZ L s=(R:ℤ)
  deficit_eq : deficitZ L s=(D:ℤ)
  fit : D ≤ R
  divisible : s.val+1 < sectorCount L → D%3=0

theorem row_pure (L : Layout) (p : Pair L) (H : key L p=.inl p) :
    rowZ L (homePair L p)=rowCharge L p :=
  push_pure L p (rowCharge L) H

theorem deficit_pure (L : Layout) (p : Pair L) (H : key L p=.inl p) :
    deficitZ L (homePair L p)=deficitCharge L p :=
  push_pure L p (deficitCharge L) H

/-- A pure pair with zero width has zero row and deficit charge,
provided its marked count is also zero. -/
theorem empty_left (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j))
    (hw : bw L i=0) (hm : bm L i=0) (hne : i≠j) :
    Nonempty (Located L (sector L i j)) := by
  refine ⟨⟨i,j,0,0,TileCase.empty _ _ _,?_,?_,by decide,fun _ => rfl⟩⟩
  · change rowZ L (homePair L (i,j))=_
    rw [row_pure L (i,j) H]
    simp [rowCharge,hw]
  · change deficitZ L (homePair L (i,j))=_
    rw [deficit_pure L (i,j) H]
    simp [deficitCharge,rowCharge,baseCharge,hw,hm,hne]

theorem empty_right (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j))
    (hw : bw L j=0) (hm : bm L j=0) (hne : i≠j) :
    Nonempty (Located L (sector L i j)) := by
  refine ⟨⟨i,j,0,0,TileCase.empty _ _ _,?_,?_,by decide,fun _ => rfl⟩⟩
  · change rowZ L (homePair L (i,j))=_
    rw [row_pure L (i,j) H]
    simp [rowCharge,hw]
  · change deficitZ L (homePair L (i,j))=_
    rw [deficit_pure L (i,j) H]
    simp [deficitCharge,rowCharge,baseCharge,hw,hm,hne]

theorem forward (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j))
    (hne : i≠j) (k : Fin 22)
    (hb : (profile k).b=bw L i) (hc : (profile k).c=bw L j)
    (hr : (profile k).r=bm L i) (hs : (profile k).s=bm L j) :
    Nonempty (Located L (sector L i j)) := by
  have hc' := profile_card k
  have hR : 3*(profile k).e ≤ 3*((profile k).b*(profile k).c) := by
    have hN := hc'
    simp only [Nat.mul_assoc] at hN
    omega
  refine ⟨⟨i,j,_,_,TileCase.forward i j hne k hb hc hr hs,?_,?_,hR,?_⟩⟩
  · change rowZ L (homePair L (i,j))=_
    rw [row_pure L (i,j) H]
    simp [rowCharge,← hb,← hc,Nat.cast_mul,mul_assoc]
  · change deficitZ L (homePair L (i,j))=_
    rw [deficit_pure L (i,j) H]
    have hcI : ((profile k).r:ℤ)*(profile k).c+((profile k).s:ℤ)*(profile k).b+
        3*(profile k).e=3*(profile k).b*(profile k).c := by exact_mod_cast hc'
    simp only [deficitCharge,rowCharge,baseCharge,hne,if_false,add_zero,
      ← hb,← hc,← hr,← hs,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hcI]
  · intro _
    omega

theorem reverse (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j))
    (hne : i≠j) (k : Fin 22)
    (hb : (profile k).c=bw L i) (hc : (profile k).b=bw L j)
    (hr : (profile k).s=bm L i) (hs : (profile k).r=bm L j) :
    Nonempty (Located L (sector L i j)) := by
  have hc' := profile_card k
  have hR : 3*(profile k).e ≤ 3*((profile k).b*(profile k).c) := by
    have hN := hc'
    simp only [Nat.mul_assoc] at hN
    omega
  refine ⟨⟨i,j,_,_,TileCase.reverse i j hne k hb hc hr hs,?_,?_,hR,?_⟩⟩
  · change rowZ L (homePair L (i,j))=_
    rw [row_pure L (i,j) H]
    simp only [rowCharge,← hb,← hc,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · change deficitZ L (homePair L (i,j))=_
    rw [deficit_pure L (i,j) H]
    have hcI : ((profile k).r:ℤ)*(profile k).c+((profile k).s:ℤ)*(profile k).b+
        3*(profile k).e=3*(profile k).b*(profile k).c := by exact_mod_cast hc'
    simp only [deficitCharge,rowCharge,baseCharge,hne,if_false,add_zero,
      ← hb,← hc,← hr,← hs,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [hcI]
  · intro _
    omega

theorem micro (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j))
    (hne : i≠j) (hi : isSatellite L i) (hj : isSatellite L j) :
    Nonempty (Located L (sector L i j)) := by
  obtain ⟨u,hwi,hmi⟩ := satellite_dims L i hi
  obtain ⟨v,hwj,hmj⟩ := satellite_dims L j hj
  refine ⟨⟨i,j,12*u*v,0,TileCase.micro i j hne u v hwi hwj hmi hmj,?_,?_,
    Nat.zero_le _,fun _ => rfl⟩⟩
  · change rowZ L (homePair L (i,j))=_
    rw [row_pure L (i,j) H]
    simp only [rowCharge,hwi,hwj,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · change deficitZ L (homePair L (i,j))=_
    rw [deficit_pure L (i,j) H]
    simp only [deficitCharge,rowCharge,baseCharge,hwi,hwj,hmi,hmj,
      hne,if_false,add_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero]
    ring

theorem ordinary (L : Layout) (q : Fin L.ordinary)
    (H : key L (ordinaryBlock L q,ordinaryBlock L q)=.inl (ordinaryBlock L q,ordinaryBlock L q)) :
    Nonempty (Located L (sector L (ordinaryBlock L q) (ordinaryBlock L q))) := by
  let i := ordinaryBlock L q
  obtain ⟨hw,hm⟩ := ordinary_shape L q
  refine ⟨⟨i,i,27,6,TileCase.ordinary q,?_,?_,by decide,fun _ => rfl⟩⟩
  · change rowZ L (homePair L (i,i))=_
    rw [row_pure L (i,i) H]
    norm_num [rowCharge,i,hw]
  · change deficitZ L (homePair L (i,i))=_
    rw [deficit_pure L (i,i) H]
    norm_num [deficitCharge,rowCharge,baseCharge,i,hw,hm]

/-- Every pure fiber, including an empty residual cross, is one
of the original ordinary profiles or the repeated micro case. -/
theorem pure (L : Layout) (i j : Block L) (H : key L (i,j)=.inl (i,j)) :
    Nonempty (Located L (sector L i j)) := by
  by_cases hij : i=j
  · subst j
    obtain ⟨q,rfl⟩ := ordinary_index L i (pure_diag_ordinary L i H)
    exact ordinary L q H
  · by_cases hj : isOrdinary L j
    · obtain ⟨hw,hm⟩ := ordinary_dims L j hj
      rcases against_ordinary L i (ordinary_positive L j hj) with ⟨h0,h1⟩|⟨k,hb,hc,hr,hs⟩
      · exact empty_left L i j H h0 h1 hij
      · exact forward L i j H hij k hb (hc.trans hw.symm) hr (hs.trans hm.symm)
    · by_cases hi : isOrdinary L i
      · obtain ⟨hw,hm⟩ := ordinary_dims L i hi
        rcases against_ordinary L j (ordinary_positive L i hi) with ⟨h0,h1⟩|⟨k,hb,hc,hr,hs⟩
        · exact empty_right L i j H h0 h1 hij
        · exact reverse L i j H hij k (hc.trans hw.symm) hb (hs.trans hm.symm) hr
      · have hia : i≠anchorBlock L := by
          intro Ha
          have hja : j≠anchorBlock L := fun Hb => hij (Ha.trans Hb.symm)
          have hjs := neither_ordinary_nor_anchor L j hj hja
          exact (pure_not_anchor_sat L (i,j) H).1 ⟨Ha,hjs⟩
        have hja : j≠anchorBlock L := by
          intro Hb
          have his := neither_ordinary_nor_anchor L i hi hia
          exact (pure_not_anchor_sat L (i,j) H).2 ⟨Hb,his⟩
        exact micro L i j H hij (neither_ordinary_nor_anchor L i hi hia)
          (neither_ordinary_nor_anchor L j hj hja)

private theorem diag_charge (L : Layout) (i : Block L) :
    deficitCharge L (i,i)=
      3*(bw L i:ℤ)*(bw L i:ℤ)-
      ((bm L i:ℤ)*(bw L i:ℤ)+(bm L i:ℤ)*(bw L i:ℤ)+(bm L i:ℤ)) := by
  change 3*(bw L i:ℤ)*(bw L i:ℤ)-
    ((bm L i:ℤ)*(bw L i:ℤ)+(bm L i:ℤ)*(bw L i:ℤ)+
      (if i=i then (bm L i:ℤ) else 0))=_
  rw [if_pos rfl]

private theorem cross_charge (L : Layout) (i j : Block L) (hne : i≠j) :
    deficitCharge L (i,j)=
      3*(bw L i:ℤ)*(bw L j:ℤ)-
      ((bm L i:ℤ)*(bw L j:ℤ)+(bm L j:ℤ)*(bw L i:ℤ)) := by
  change 3*(bw L i:ℤ)*(bw L j:ℤ)-
    ((bm L i:ℤ)*(bw L j:ℤ)+(bm L j:ℤ)*(bw L i:ℤ)+
      (if i=j then (bm L i:ℤ) else 0))=_
  rw [if_neg hne,add_zero]

private theorem full_arithmetic (a : Fin 4) :
    let h : ℤ := SatelliteJetLibrary.anchorWidth a
    let t : ℤ := SatelliteJetLibrary.anchorMarks a
    3*6*6+3*h*6+3*6*h=(Profiles.crossRows a:ℤ) ∧
      (3*6*6-(9*6+9*6+9))+
      (3*h*6-(t*6+9*h))+(3*6*h-(9*h+t*6))=(crossDeficit a:ℤ) := by
  fin_cases a <;> norm_num [Profiles.crossRows,crossDeficit,
    SatelliteJetLibrary.anchorWidth,SatelliteJetLibrary.anchorMarks,
    SatelliteJetLibrary.anchorExcess,SatelliteJetTemplates.n,
    SatelliteJetTemplates.b,SatelliteJetTemplates.c]

private theorem joint_arithmetic (a : Fin 4) (j : Fin 3) :
    let h : ℤ := SatelliteJetLibrary.anchorWidth a
    let t : ℤ := SatelliteJetLibrary.anchorMarks a
    let u : ℤ := (2*j.val : ℕ)
    let v : ℤ := (3*j.val : ℕ)
    3*u*u+3*h*u+3*u*h+3*h*h=(Profiles.jointRows a j:ℤ) ∧
      (3*u*u-(v*u+v*u+v))+
      (3*h*u-(t*u+v*h))+(3*u*h-(v*h+t*u))+
      (3*h*h-(t*h+t*h+t))=(jointDeficit a j 0:ℤ) := by
  fin_cases a <;> fin_cases j <;> norm_num [Profiles.jointRows,jointDeficit,
    SatelliteJetLibrary.anchorWidth,SatelliteJetLibrary.anchorMarks,
    SatelliteJetLibrary.anchorExcess,SatelliteJetLibrary.anchorCorank,
    SatelliteJetTemplates.n,SatelliteJetTemplates.b,SatelliteJetTemplates.c]

/-- Sum the three actual macro pairs before truncating the signed deficit. -/
theorem full_charge (L : Layout) (q : Fin L.full) :
    let S := fullBlock L q
    rowZ L (sector L S S)=(Profiles.crossRows L.anchor:ℤ) ∧
      deficitZ L (sector L S S)=(crossDeficit L.anchor:ℤ) := by
  let S := fullBlock L q
  change rowZ L (sector L S S)=_ ∧ deficitZ L (sector L S S)=_
  have hS : isSatellite L S := by
    change L.ordinary < L.ordinary+1+q.val
    omega
  have hne : S≠anchorBlock L := sat_ne_anchor L S hS
  have hr : S≠residualBlock L := by
    intro H
    have HH : L.ordinary+1+q.val=L.ordinary+L.full+1 := congrArg Fin.val H
    have hq := q.isLt
    omega
  obtain ⟨hw,hm⟩ := full_shape L q
  change bw L S=6 at hw
  change bm L S=9 at hm
  have ha : bw L (anchorBlock L)=h L := rfl
  have ht : bm L (anchorBlock L)=t L := rfl
  constructor
  · unfold rowZ
    rw [push_jet L S hS,if_neg hr,add_zero]
    change 3*(bw L S:ℤ)*(bw L S:ℤ)+
      3*(bw L (anchorBlock L):ℤ)*(bw L S:ℤ)+
      3*(bw L S:ℤ)*(bw L (anchorBlock L):ℤ)=_
    rw [hw,ha]
    exact (full_arithmetic L.anchor).1
  · unfold deficitZ
    rw [push_jet L S hS,if_neg hr,add_zero,
      diag_charge L S,cross_charge L (anchorBlock L) S (Ne.symm hne),
      cross_charge L S (anchorBlock L) hne]
    rw [hw,hm,ha,ht]
    exact (full_arithmetic L.anchor).2

theorem joint_charge (L : Layout) :
    let S := residualBlock L
    rowZ L (sector L S S)=(Profiles.jointRows L.anchor L.residual:ℤ) ∧
      deficitZ L (sector L S S)=(jointDeficit L.anchor L.residual 0:ℤ) := by
  let S := residualBlock L
  change rowZ L (sector L S S)=_ ∧ deficitZ L (sector L S S)=_
  have hS : isSatellite L S := residual_isSatellite L
  have hne : S≠anchorBlock L := sat_ne_anchor L S hS
  obtain ⟨hw,hm⟩ := residual_shape L
  change bw L S=2*L.residual.val at hw
  change bm L S=3*L.residual.val at hm
  have ha : bw L (anchorBlock L)=h L := rfl
  have ht : bm L (anchorBlock L)=t L := rfl
  have hr : S=residualBlock L := rfl
  constructor
  · unfold rowZ
    rw [push_jet L S hS,if_pos hr]
    change 3*(bw L S:ℤ)*(bw L S:ℤ)+
      3*(bw L (anchorBlock L):ℤ)*(bw L S:ℤ)+
      3*(bw L S:ℤ)*(bw L (anchorBlock L):ℤ)+
      3*(bw L (anchorBlock L):ℤ)*(bw L (anchorBlock L):ℤ)=_
    rw [hw,ha]
    exact (joint_arithmetic L.anchor L.residual).1
  · unfold deficitZ
    rw [push_jet L S hS,if_pos hr,
      diag_charge L S,cross_charge L (anchorBlock L) S (Ne.symm hne),
      cross_charge L S (anchorBlock L) hne,diag_charge L (anchorBlock L)]
    rw [hw,hm,ha,ht]
    exact (joint_arithmetic L.anchor L.residual).2

theorem full_bounds (a : Fin 4) :
    crossDeficit a ≤ Profiles.crossRows a ∧ crossDeficit a%3=0 := by
  fin_cases a <;> decide +revert

theorem joint_bounds (a : Fin 4) (j : Fin 3) :
    jointDeficit a j 0 ≤ Profiles.jointRows a j := by
  fin_cases a <;> fin_cases j <;> decide +revert

theorem full (L : Layout) (q : Fin L.full) :
    Nonempty (Located L (sector L (fullBlock L q) (fullBlock L q))) := by
  obtain ⟨hR,hD⟩ := full_charge L q
  exact ⟨⟨fullBlock L q,fullBlock L q,_,_,TileCase.full q,hR,hD,
    (full_bounds L.anchor).1,fun _ => (full_bounds L.anchor).2⟩⟩

theorem joint (L : Layout) :
    Nonempty (Located L (sector L (residualBlock L) (residualBlock L))) := by
  obtain ⟨hR,hD⟩ := joint_charge L
  refine ⟨⟨residualBlock L,residualBlock L,_,_,TileCase.joint,hR,hD,
    joint_bounds L.anchor L.residual,?_⟩⟩
  intro H
  have he := final_value L
  omega

theorem exists_located (L : Layout) (s : Sector L) : Nonempty (Located L s) := by
  classical
  by_cases hs : ∃ p : Pair L,homePair L p=s
  · obtain ⟨p,rfl⟩ := hs
    rcases he : key L p with q|S
    · have hp := pure_key L p q he
      subst q
      exact pure L p.1 p.2 he
    · have hS := jet_key_satellite L p S he
      have H : homePair L p=sector L S S := by
        change homePair L p=homePair L (S,S)
        rw [home_eq_iff,he,jet_self L S hS]
      rw [H]
      by_cases hr : S=residualBlock L
      · subst S
        exact joint L
      · obtain ⟨q,rfl⟩ := full_index L S hS hr
        exact full L q
  · have hn : ∀ p : Pair L,homePair L p≠s := fun p H => hs ⟨p,H⟩
    refine ⟨⟨anchorBlock L,anchorBlock L,0,0,TileCase.empty _ _ _,?_,?_,
      by decide,fun _ => rfl⟩⟩
    · exact push_empty L s (rowCharge L) hn
    · exact push_empty L s (deficitCharge L) hn

theorem located_row {L : Layout} {s : Sector L} (C : Located L s) :
    rows L s=C.R := by
  unfold rows
  rw [C.row_eq]
  simp

theorem located_deficit {L : Layout} {s : Sector L} (C : Located L s) :
    deficits L s=C.D := by
  unfold deficits
  rw [C.deficit_eq]
  simp

/-- All sector conditions, for arbitrary numbers of full and
ordinary groups, have been reduced to exact arithmetic above. -/
noncomputable def plan (L : Layout) : BudgetPlan L := by
  classical
  let C (s : Sector L) := Classical.choice (exists_located L s)
  refine ⟨fun s => (C s).i,fun s => (C s).j,?_,?_,?_,?_⟩
  · intro s
    rw [(C s).deficit_eq]
    positivity
  · intro s
    rw [located_deficit (C s),located_row (C s)]
    exact (C s).fit
  · intro s hs
    rw [located_deficit (C s)]
    exact (C s).divisible hs
  · intro s
    rw [located_row (C s),located_deficit (C s)]
    exact (C s).shape

theorem all_plans : ∀ L : Layout,Nonempty (BudgetPlan L) :=
  fun L => ⟨plan L⟩


end ResearchVerification.Friedland.SquareH2.SatelliteBudgetPlan

end

-- ResearchVerification.Friedland.SquareH2.TripleOvermarkCoordinates
section


/-! Actual coordinate normalization for the retained overmark theorem.
No maximal-rank assumption is used here. A change of the two long
bases and independent nonzero rescalings of the first vectors preserve
the rank lower bound of the literal mixed tangent. -/

namespace ResearchVerification.Friedland.SquareH2.TripleOvermarkCoordinates

open Matrix GroupedCollisionGlue TripleOwnConormal TripleMinrankOpen
open TripleKernelGroupAssembly
open scoped BigOperators Classical

variable {m d E : ℕ}

abbrev Cell (m : ℕ) := Fin 3 × Fin m × Fin m

noncomputable def mixed (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ) :
    Matrix (Cell m) (Col m d E) ℂ := by
  classical
  exact fun q c => match c with
  | .inl c => tangent X Y Z q c
  | .inr (p,l) => if l=q.1 then v (p,.inl q.2.1)*v (p,.inr q.2.2) else 0

theorem partial_eq (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    partialMapData s t u=mixed (ownX s t u) (ownY u) (ownZ u) (ext u) := rfl

noncomputable abbrev MixedKer (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ) :=
  LinearMap.ker (mixed X Y Z v).transpose.mulVecLin

theorem column_eval (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ)
    (F : Tensor (Fin m)) (c : Col m d E) :
    (∑ q,F q*mixed X Y Z v q c)=
    match c with
    | .inl (p,.inl l) => eval3 F (EvenBorderWitness.unit l) (Y p) (Z p)
    | .inl (p,.inr (.inl j)) => eval3 F (X p) (EvenBorderWitness.unit j) (Z p)
    | .inl (p,.inr (.inr j)) => eval3 F (X p) (Y p) (EvenBorderWitness.unit j)
    | .inr (p,l) => eval3 F (EvenBorderWitness.unit l)
        (fun i => v (p,.inl i)) (fun j => v (p,.inr j)) := by
  classical
  rcases c with ⟨p,l|j|k⟩|⟨p,l⟩
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l=q.1 <;>
      simp [mixed,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : j=q.2.1 <;>
      simp [mixed,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : k=q.2.2 <;>
      simp [mixed,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l=q.1 <;>
      simp [mixed,EvenBorderWitness.unit,h,eq_comm]; ring

theorem mem_iff (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ)
    (F : Tensor (Fin m)) :
    F ∈ MixedKer X Y Z v ↔ Conormal X Y Z F ∧ Radial v F := by
  classical
  constructor
  · intro h
    have hz := LinearMap.mem_ker.mp h
    have H (c : Col m d E) : (∑ q,F q*mixed X Y Z v q c)=0 := by
      have hc := congrFun hz c
      simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
        Matrix.transpose_apply,Pi.zero_apply,mul_comm] using hc
    constructor
    · apply TensorBorderDuality.conormal_of_columns
      intro c
      exact H (.inl c)
    · intro p l
      have hc := H (.inr (p,l))
      rw [column_eval] at hc
      change eval3 F (EvenBorderWitness.unit l)
        (fun i => v (p,.inl i)) (fun j => v (p,.inr j))=0 at hc
      rw [EvenBorderWitness.eval_first] at hc
      exact hc
  · rintro ⟨ho,hr⟩
    rw [LinearMap.mem_ker]
    funext c
    change (∑ q,mixed X Y Z v q c*F q)=0
    rw [show (∑ q,mixed X Y Z v q c*F q)=(∑ q,F q*mixed X Y Z v q c) by
      apply Finset.sum_congr rfl
      intro q _
      exact mul_comm _ _,column_eval]
    rcases c with ⟨p,l|j|k⟩|⟨p,l⟩
    · exact ho.1 p _
    · exact ho.2.1 p _
    · exact ho.2.2 p _
    · change eval3 F (EvenBorderWitness.unit l)
        (fun i => v (p,.inl i)) (fun j => v (p,.inr j))=0
      rw [EvenBorderWitness.eval_first]
      exact hr p l

/-- The actual dual change of the two long bases. -/
noncomputable def pull (A B : Matrix (Fin m) (Fin m) ℂ) :
    Tensor (Fin m) →ₗ[ℂ] Tensor (Fin m) where
  toFun F q := ∑ j : Fin m,∑ k : Fin m,
    A j q.2.1*B k q.2.2*F (q.1,j,k)
  map_add' F H := by
    funext q
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c F := by
    funext q
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- A sum identity for the two separate long-axis linear maps.
The original three-factor evaluation, including every variation,
is preserved by this coordinate transport. -/
theorem pull_eval (A B : Matrix (Fin m) (Fin m) ℂ)
    (F : Tensor (Fin m)) (x : Fin 3 → ℂ) (y z : Fin m → ℂ) :
    eval3 (pull A B F) x y z=eval3 F x (A.mulVec y) (B.mulVec z) := by
  classical
  simp only [eval3,Fintype.sum_prod_type,Matrix.mulVec,dotProduct,
    pull,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  -- Move both original long coordinates to the outside.
  calc
    _ = ∑ i : Fin m,∑ j : Fin m,∑ p : Fin m,∑ q : Fin m,
      F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ p : Fin m,∑ q : Fin m,∑ i : Fin m,∑ j : Fin m,
      F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := by
      calc
        _ = ∑ i : Fin m,∑ p : Fin m,∑ j : Fin m,∑ q : Fin m,
            F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = ∑ p : Fin m,∑ i : Fin m,∑ j : Fin m,∑ q : Fin m,
            F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := Finset.sum_comm
        _ = ∑ p : Fin m,∑ i : Fin m,∑ q : Fin m,∑ j : Fin m,
            F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := by
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      -- The expanded RHS enumerates the two long coordinates in reverse.
      calc
        (∑ i : Fin m,∑ j : Fin m,
            F (l,p,q)*x l*(A p i*y i)*(B q j*z j)) =
            ∑ j : Fin m,∑ i : Fin m,
              F (l,p,q)*x l*(A p i*y i)*(B q j*z j) := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          ring

/-- If both long maps are onto, their dual pullback is injective.
Test on the actual three coordinate units, not on formal variables. -/
theorem pull_injective (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : Function.Surjective A.mulVec) (hB : Function.Surjective B.mulVec) :
    Function.Injective (pull A B) := by
  intro F H h
  funext q
  obtain ⟨l,j,k⟩ := q
  obtain ⟨y,hy⟩ := hA (EvenBorderWitness.unit j)
  obtain ⟨z,hz⟩ := hB (EvenBorderWitness.unit k)
  have he := congrArg (fun T : Tensor (Fin m) =>
    eval3 T (EvenBorderWitness.unit l) y z) h
  rw [pull_eval,pull_eval,hy,hz,EvenBorderWitness.eval_basis,
    EvenBorderWitness.eval_basis] at he
  exact he

theorem eval_scale_first (F : Tensor (Fin m)) (c : ℂ)
    (x : Fin 3 → ℂ) (y z : Fin m → ℂ) :
    eval3 F (fun l => c*x l) y z=c*eval3 F x y z := by
  unfold eval3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The old conormal injects into the normalized conormal. The
independent scale c_p is nonzero for every genuine own mark. -/
theorem pull_mem (A B : Matrix (Fin m) (Fin m) ℂ)
    (X X' : Marks m d → Fin 3 → ℂ)
    (Y Z Y' Z' : Marks m d → Fin m → ℂ)
    (v v' : Points m E → ℂ) (c : Marks m d → ℂ)
    (hc : ∀ p,c p≠0) (hx : ∀ p l,X p l=c p*X' p l)
    (hy : ∀ p,A.mulVec (Y' p)=Y p)
    (hz : ∀ p,B.mulVec (Z' p)=Z p)
    (hvy : ∀ p,A.mulVec (fun j => v' (p,.inl j))=fun j => v (p,.inl j))
    (hvz : ∀ p,B.mulVec (fun j => v' (p,.inr j))=fun j => v (p,.inr j))
    (F : Tensor (Fin m)) (hF : F∈MixedKer X Y Z v) :
    pull A B F ∈ MixedKer X' Y' Z' v' := by
  obtain ⟨ho,hr⟩ := (mem_iff X Y Z v F).mp hF
  apply (mem_iff X' Y' Z' v' _).mpr
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p a
    rw [pull_eval,hy,hz]
    exact ho.1 p a
  · intro p a
    rw [pull_eval,hz]
    have h := ho.2.1 p (A.mulVec a)
    have he : X p=fun l => c p*X' p l := funext (hx p)
    rw [he,eval_scale_first] at h
    exact (mul_eq_zero.mp h).resolve_left (hc p)
  · intro p a
    rw [pull_eval,hy]
    have h := ho.2.2 p (B.mulVec a)
    have he : X p=fun l => c p*X' p l := funext (hx p)
    rw [he,eval_scale_first] at h
    exact (mul_eq_zero.mp h).resolve_left (hc p)
  · intro p l
    have he := pull_eval A B F (EvenBorderWitness.unit l)
      (fun j => v' (p,.inl j)) (fun j => v' (p,.inr j))
    rw [hvy,hvz,EvenBorderWitness.eval_first,EvenBorderWitness.eval_first] at he
    exact he.trans (hr p l)

theorem mixed_corank (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ) :
    Module.finrank ℂ (MixedKer X Y Z v)+(mixed X Y Z v).rank=3*m*m := by
  have h := ((mixed X Y Z v).transpose.mulVecLin).finrank_range_add_finrank_ker
  change (mixed X Y Z v).transpose.rank+Module.finrank ℂ (MixedKer X Y Z v)=
    Module.finrank ℂ (Cell m → ℂ) at h
  rw [Matrix.rank_transpose,Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  simpa only [Nat.add_comm,Nat.mul_assoc] using h

/-- Invertible changes of long axes do not decrease the rank of the
literal mixed tangent. This uses finite-dimensional rank-nullity. -/
theorem rank_le_of_transport (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : Function.Surjective A.mulVec) (hB : Function.Surjective B.mulVec)
    (X X' : Marks m d → Fin 3 → ℂ)
    (Y Z Y' Z' : Marks m d → Fin m → ℂ)
    (v v' : Points m E → ℂ) (c : Marks m d → ℂ)
    (hc : ∀ p,c p≠0) (hx : ∀ p l,X p l=c p*X' p l)
    (hy : ∀ p,A.mulVec (Y' p)=Y p)
    (hz : ∀ p,B.mulVec (Z' p)=Z p)
    (hvy : ∀ p,A.mulVec (fun j => v' (p,.inl j))=fun j => v (p,.inl j))
    (hvz : ∀ p,B.mulVec (fun j => v' (p,.inr j))=fun j => v (p,.inr j)) :
    (mixed X' Y' Z' v').rank≤(mixed X Y Z v).rank := by
  -- Pull sends the OLD kernel into the NEW kernel, giving the
  -- reverse rank inequality. The normalization theorem below uses
  -- the inverse direction of the same pull.
  let L : MixedKer X Y Z v →ₗ[ℂ] MixedKer X' Y' Z' v' :=
    ((pull A B).comp (MixedKer X Y Z v).subtype).codRestrict
      (MixedKer X' Y' Z' v') (fun F =>
        pull_mem A B X X' Y Z Y' Z' v v' c hc hx hy hz hvy hvz F.val F.property)
  have hinj : Function.Injective L := by
    intro F H he
    apply Subtype.ext
    apply pull_injective A B hA hB
    exact congrArg Subtype.val he
  have hdim : Module.finrank ℂ (MixedKer X Y Z v) ≤
      Module.finrank ℂ (MixedKer X' Y' Z' v') :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have h₁ := mixed_corank X Y Z v
  have h₂ := mixed_corank X' Y' Z' v'
  omega


end ResearchVerification.Friedland.SquareH2.TripleOvermarkCoordinates

end

-- ResearchVerification.Friedland.SquareH2.TripleOvermarkNormalization
section



/-! Exact normalization of a raw overmark rank witness.
The long factors of the first m marks are made coordinate units by
two inverse basis matrices, and their first vectors are rescaled.
A polynomial-open argument forces the required generic secant
conditions in the normalized family. The unnormalized uniform
satellite rank theorem is the only remaining premise here. -/

namespace ResearchVerification.Friedland.SquareH2.TripleOvermarkNormalization

open Matrix MvPolynomial GroupedCollisionGlue TripleOwnConormal
open TripleKernelGroupAssembly TripleOvermarkCoordinates
open TripleMinrankOpen
open scoped BigOperators Classical

variable {m d E : ℕ}

noncomputable def basisMatrix (Y : Marks m d → Fin m → ℂ) :
    Matrix (Fin m) (Fin m) ℂ := fun j i => Y (.inl i) j

theorem basis_unit (Y : Marks m d → Fin m → ℂ) (i : Fin m) :
    (basisMatrix Y).mulVec (EvenBorderWitness.unit i)=Y (.inl i) := by
  funext j
  simp [basisMatrix,Matrix.mulVec,dotProduct,EvenBorderWitness.unit,mul_ite]

theorem inv_surjective (A : Matrix (Fin m) (Fin m) ℂ) (h : IsUnit A.det) :
    Function.Surjective A⁻¹.mulVec := by
  intro y
  refine ⟨A.mulVec y,?_⟩
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A h,Matrix.one_mulVec]

/-- Literal normalizing valuation: no constraints are imposed on the
extra own points. Only the first m long pairs are normalized. -/
noncomputable def normalize (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ) :
    Param m d E → ℂ
  | .inl (p,.inl l) => X (.inr p) l
  | .inl (p,.inr (.inl j)) => ((basisMatrix Y)⁻¹.mulVec (Y (.inr p))) j
  | .inl (p,.inr (.inr j)) => ((basisMatrix Z)⁻¹.mulVec (Z (.inr p))) j
  | .inr (p,.inl j) => ((basisMatrix Y)⁻¹.mulVec (fun i => v (p,.inl i))) j
  | .inr (p,.inr j) => ((basisMatrix Z)⁻¹.mulVec (fun i => v (p,.inr i))) j

noncomputable def slope (X : Marks m d → Fin 3 → ℂ) (i : Fin m) : ℂ :=
  X (.inl i) 1 / X (.inl i) 0
noncomputable def height (X : Marks m d → Fin 3 → ℂ) (i : Fin m) : ℂ :=
  X (.inl i) 2 / X (.inl i) 0

theorem normalize_rank (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ)
    (hY : IsUnit (basisMatrix Y).det) (hZ : IsUnit (basisMatrix Z).det)
    (hX : ∀ i : Fin m,X (.inl i) 0≠0) :
    (mixed X Y Z v).rank≤
      (partialMapData (slope X) (height X) (normalize X Y Z v)).rank := by
  classical
  let u := normalize X Y Z v
  let A := basisMatrix Y
  let B := basisMatrix Z
  let c : Marks m d → ℂ := fun p => match p with
    | .inl i => (X (.inl i) 0)⁻¹
    | .inr _ => 1
  have hc (p : Marks m d) : c p≠0 := by
    cases p with
    | inl i => exact inv_ne_zero (hX i)
    | inr j => exact one_ne_zero
  have hx (p : Marks m d) (l : Fin 3) :
      ownX (slope X) (height X) u p l=c p*X p l := by
    cases p with
    | inl i =>
      fin_cases l <;> simp [ownX,head,slope,height,c,hX i,div_eq_mul_inv,mul_comm]
    | inr j => simp [ownX,u,normalize,c]
  have hy (p : Marks m d) : A⁻¹.mulVec (Y p)=ownY u p := by
    cases p with
    | inl i =>
      rw [← basis_unit Y i]
      change A⁻¹.mulVec (A.mulVec (EvenBorderWitness.unit i))=EvenBorderWitness.unit i
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A hY,Matrix.one_mulVec]
    | inr j => rfl
  have hz (p : Marks m d) : B⁻¹.mulVec (Z p)=ownZ u p := by
    cases p with
    | inl i =>
      rw [← basis_unit Z i]
      change B⁻¹.mulVec (B.mulVec (EvenBorderWitness.unit i))=EvenBorderWitness.unit i
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul B hZ,Matrix.one_mulVec]
    | inr j => rfl
  rw [partial_eq]
  exact rank_le_of_transport A⁻¹ B⁻¹ (inv_surjective A hY) (inv_surjective B hZ)
    (ownX (slope X) (height X) u) X (ownY u) (ownZ u) Y Z
    (ext u) v c hc hx hy hz (fun _ => rfl) (fun _ => rfl)

/-! Common polynomial-open conditions. -/

abbrev RawParam (m d E : ℕ) := (Marks m d × Arm m) ⊕ Points m E
abbrev NormalParam (m d E : ℕ) := (Fin m × Fin 2) ⊕ Param m d E

def rawX (u : RawParam m d E → ℂ) (p : Marks m d) (l : Fin 3) : ℂ :=
  u (.inl (p,.inl l))
def rawY (u : RawParam m d E → ℂ) (p : Marks m d) (j : Fin m) : ℂ :=
  u (.inl (p,.inr (.inl j)))
def rawZ (u : RawParam m d E → ℂ) (p : Marks m d) (j : Fin m) : ℂ :=
  u (.inl (p,.inr (.inr j)))
def rawV (u : RawParam m d E → ℂ) : Points m E → ℂ := u ∘ Sum.inr

noncomputable def rawMatrix (u : RawParam m d E → ℂ) : Matrix (Cell m) (Col m d E) ℂ :=
  mixed (rawX u) (rawY u) (rawZ u) (rawV u)

/-- A generic literal mixed polynomial matrix, without invoking the
field-only tangent helper on a polynomial ring. -/
noncomputable def mixedPoly {P : Type}
    (X : Marks m d → Fin 3 → MvPolynomial P ℂ)
    (Y Z : Marks m d → Fin m → MvPolynomial P ℂ)
    (v : Points m E → MvPolynomial P ℂ) :
    Matrix (Cell m) (Col m d E) (MvPolynomial P ℂ) := by
  classical
  exact fun q c => match c with
  | .inl (p,.inl l) => if l=q.1 then Y p q.2.1*Z p q.2.2 else 0
  | .inl (p,.inr (.inl j)) => if j=q.2.1 then X p q.1*Z p q.2.2 else 0
  | .inl (p,.inr (.inr k)) => if k=q.2.2 then X p q.1*Y p q.2.1 else 0
  | .inr (p,l) => if l=q.1 then v (p,.inl q.2.1)*v (p,.inr q.2.2) else 0

theorem eval_mixedPoly {P : Type}
    (X : Marks m d → Fin 3 → MvPolynomial P ℂ)
    (Y Z : Marks m d → Fin m → MvPolynomial P ℂ)
    (v : Points m E → MvPolynomial P ℂ) (u : P → ℂ) :
    (mixedPoly X Y Z v).map (eval u)=
      mixed (fun p l => eval u (X p l)) (fun p j => eval u (Y p j))
        (fun p j => eval u (Z p j)) (fun q => eval u (v q)) := by
  classical
  ext q c
  change eval u (mixedPoly X Y Z v q c)=
    mixed (fun p l => eval u (X p l)) (fun p j => eval u (Y p j))
      (fun p j => eval u (Z p j)) (fun q => eval u (v q)) q c
  rcases c with ⟨p,l|j|k⟩|⟨p,l⟩
  · by_cases h : l=q.1 <;> simp [mixedPoly,mixed,tangent,h]
  · by_cases h : j=q.2.1 <;> simp [mixedPoly,mixed,tangent,h]
  · by_cases h : k=q.2.2 <;> simp [mixedPoly,mixed,tangent,h]
  · by_cases h : l=q.1 <;> simp [mixedPoly,mixed,h]

noncomputable def rawPoly (m d E : ℕ) :
    Matrix (Cell m) (Col m d E) (MvPolynomial (RawParam m d E) ℂ) :=
  mixedPoly (fun p l => X (.inl (p,.inl l)))
    (fun p j => X (.inl (p,.inr (.inl j))))
    (fun p j => X (.inl (p,.inr (.inr j)))) (fun q => X (.inr q))

theorem eval_rawPoly (u : RawParam m d E → ℂ) :
    (rawPoly m d E).map (eval u)=rawMatrix u := by
  unfold rawPoly
  rw [eval_mixedPoly]
  simp only [eval_X,rawMatrix,rawV,Function.comp_def]
  rfl

noncomputable def basisY (m d E : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (RawParam m d E) ℂ) :=
  fun j i => X (.inl (.inl i,.inr (.inl j)))

noncomputable def basisZ (m d E : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (RawParam m d E) ℂ) :=
  fun j i => X (.inl (.inl i,.inr (.inr j)))

noncomputable def normalizePoly (m d E : ℕ) : MvPolynomial (RawParam m d E) ℂ :=
  (basisY m d E).det*(basisZ m d E).det*
    ∏ i : Fin m,X (.inl (.inl i,.inl (0:Fin 3)))

theorem eval_normalizePoly (u : RawParam m d E → ℂ) :
    eval u (normalizePoly m d E)=
      (basisMatrix (rawY u)).det*(basisMatrix (rawZ u)).det*
        ∏ i : Fin m,rawX u (.inl i) 0 := by
  simp only [normalizePoly,map_mul,map_prod,eval_X,rawX]
  have hy : eval u (basisY m d E).det=(basisMatrix (rawY u)).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp [basisY,basisMatrix,rawY,Matrix.map_apply]
  have hz : eval u (basisZ m d E).det=(basisMatrix (rawZ u)).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp [basisZ,basisMatrix,rawZ,Matrix.map_apply]
  rw [hy,hz]

theorem normalizePoly_ne (m d E : ℕ) : normalizePoly m d E≠0 := by
  classical
  let u : RawParam m d E → ℂ := fun q => match q with
    | .inl (.inl i,.inr (.inl j)) => EvenBorderWitness.unit i j
    | .inl (.inl i,.inr (.inr j)) => EvenBorderWitness.unit i j
    | _ => 1
  have hy : basisMatrix (rawY u)=1 := by
    ext i j
    simp [basisMatrix,rawY,u,EvenBorderWitness.unit,Matrix.one_apply]
  have hz : basisMatrix (rawZ u)=1 := by
    ext i j
    simp [basisMatrix,rawZ,u,EvenBorderWitness.unit,Matrix.one_apply]
  intro h
  have he := congrArg (eval u) h
  rw [eval_normalizePoly,hy,hz] at he
  simp [rawX,u] at he

/-- First obtain a normalized witness of the same target rank.
The raw witness may be singular at the first m long factors;
we perturb through one common nonzero polynomial, not by assuming
that the supplied witness is already a basis. -/
theorem normalized_rank (N : ℕ) (h : ∃ u : RawParam m d E → ℂ,N≤(rawMatrix u).rank) :
    ∃ s t : Fin m → ℂ,∃ v : Param m d E → ℂ,N≤(partialMapData s t v).rank := by
  classical
  obtain ⟨u,hu⟩ := h
  obtain ⟨P,hP,hgood⟩ := SatelliteOrderedPrefixAssembly.local_rank_open
    (rawPoly m d E) u N (by rwa [eval_rawPoly])
  have hex : ∃ w : RawParam m d E → ℂ,eval w (P*normalizePoly m d E)≠0 := by
    by_contra! H
    apply mul_ne_zero hP (normalizePoly_ne m d E)
    apply MvPolynomial.funext
    intro w
    rw [H w,map_zero]
  obtain ⟨w,hw⟩ := hex
  rw [map_mul] at hw
  have hn := right_ne_zero_of_mul hw
  rw [eval_normalizePoly] at hn
  have hY : IsUnit (basisMatrix (rawY w)).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hZ : IsUnit (basisMatrix (rawZ w)).det :=
    isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hX : ∀ i : Fin m,rawX w (.inl i) 0≠0 := by
    intro i
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) i (Finset.mem_univ i)
  have hr := hgood w (left_ne_zero_of_mul hw)
  rw [eval_rawPoly] at hr
  exact ⟨slope (rawX w),height (rawX w),normalize (rawX w) (rawY w) (rawZ w) (rawV w),
    hr.trans (normalize_rank _ _ _ _ hY hZ hX)⟩

/-! The full normalized rank family, with the heads also free. -/
def normS (u : NormalParam m d E → ℂ) (i : Fin m) : ℂ := u (.inl (i,0))
def normT (u : NormalParam m d E → ℂ) (i : Fin m) : ℂ := u (.inl (i,1))
def normU (u : NormalParam m d E → ℂ) : Param m d E → ℂ := u ∘ Sum.inr

noncomputable def normPoly (m d E : ℕ) :
    Matrix (Cell m) (Col m d E) (MvPolynomial (NormalParam m d E) ℂ) :=
  mixedPoly
    (fun p l => match p with
      | .inl i => (![1,X (.inl (i,0)),X (.inl (i,1))] : Fin 3 → _) l
      | .inr j => X (.inr (.inl (j,.inl l))))
    (fun p l => match p with
      | .inl i => C (EvenBorderWitness.unit i l : ℂ)
      | .inr j => X (.inr (.inl (j,.inr (.inl l)))))
    (fun p l => match p with
      | .inl i => C (EvenBorderWitness.unit i l : ℂ)
      | .inr j => X (.inr (.inl (j,.inr (.inr l)))))
    (fun q => X (.inr (.inr q)))

theorem eval_normPoly (u : NormalParam m d E → ℂ) :
    (normPoly m d E).map (eval u)=partialMapData (normS u) (normT u) (normU u) := by
  unfold normPoly
  rw [eval_mixedPoly,partial_eq]
  congr 1
  · funext p l
    cases p with
    | inl i => fin_cases l <;> simp [ownX,head,normS,normT]
    | inr j => simp [ownX,normU,Function.comp_apply]
  · funext p l
    cases p <;> simp [TripleKernelGroupAssembly.ownY,normU,Function.comp_apply]
  · funext p l
    cases p <;> simp [TripleKernelGroupAssembly.ownZ,normU,Function.comp_apply]
  · funext q
    rw [eval_X]
    rfl

def pack (s t : Fin m → ℂ) (u : Param m d E → ℂ) : NormalParam m d E → ℂ
  | .inl (i,l) => if l=0 then s i else t i
  | .inr p => u p

theorem pack_S (s t : Fin m → ℂ) (u : Param m d E → ℂ) : normS (pack s t u)=s := by
  funext i
  simp [pack,normS]
theorem pack_T (s t : Fin m → ℂ) (u : Param m d E → ℂ) : normT (pack s t u)=t := by
  funext i
  simp [pack,normT,show (1:Fin 2)≠0 by decide]
theorem pack_U (s t : Fin m → ℂ) (u : Param m d E → ℂ) : normU (pack s t u)=u := rfl

abbrev PairIndex (m : ℕ) := {p : Fin m × Fin m // p.1≠p.2}
abbrev TripleIndex (m : ℕ) :=
  {p : Fin m × Fin m × Fin m // p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2}

noncomputable def sP (i : Fin m) : MvPolynomial (NormalParam m d E) ℂ := X (.inl (i,0))
noncomputable def tP (i : Fin m) : MvPolynomial (NormalParam m d E) ℂ := X (.inl (i,1))

noncomputable def lineP (i j : Fin m) : Fin 3 → MvPolynomial (NormalParam m d E) ℂ :=
  ![sP i*tP j-sP j*tP i,tP i-tP j,sP j-sP i]
noncomputable def headP (i : Fin m) : Fin 3 → MvPolynomial (NormalParam m d E) ℂ :=
  ![1,sP i,tP i]

noncomputable def dotP {P : Type} (x y : Fin 3 → MvPolynomial P ℂ) : MvPolynomial P ℂ :=
  ∑ l,x l*y l
noncomputable def crossP {P : Type} (x y : Fin 3 → MvPolynomial P ℂ) :
    Fin 3 → MvPolynomial P ℂ :=
  ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]

noncomputable def diff (p : PairIndex m) : MvPolynomial (NormalParam m d E) ℂ :=
  sP p.val.2-sP p.val.1
noncomputable def triple (p : TripleIndex m) : MvPolynomial (NormalParam m d E) ℂ :=
  dotP (headP p.val.2.2) (lineP p.val.1 p.val.2.1)
noncomputable def six (p : Fin 6 ↪ Fin m) : MvPolynomial (NormalParam m d E) ℂ :=
  dotP (lineP (p 4) (p 5)) (crossP (lineP (p 0) (p 1)) (lineP (p 2) (p 3)))

theorem diff_eval (u : NormalParam m d E → ℂ) (p : PairIndex m) :
    eval u (diff p)=normS u p.val.2-normS u p.val.1 := by
  simp [diff,sP,normS]

theorem line_eval (u : NormalParam m d E → ℂ) (i j : Fin m) (l : Fin 3) :
    eval u (lineP i j l)=line (normS u) (normT u) i j l := by
  fin_cases l <;> simp [lineP,line,sP,tP,normS,normT]

theorem head_eval (u : NormalParam m d E → ℂ) (i : Fin m) (l : Fin 3) :
    eval u (headP i l)=head (normS u) (normT u) i l := by
  fin_cases l <;> simp [headP,head,sP,tP,normS,normT]

theorem triple_eval (u : NormalParam m d E → ℂ) (p : TripleIndex m) :
    eval u (triple p)=secantEval (normS u) (normT u)
      (head (normS u) (normT u) p.val.2.2) p.val.1 p.val.2.1 := by
  simp only [triple,dotP,map_sum,map_mul,head_eval,line_eval,secantEval]

theorem six_eval (u : NormalParam m d E → ℂ) (p : Fin 6 ↪ Fin m) :
    eval u (six p)=TripleDirectionCharts.dot (line (normS u) (normT u) (p 4) (p 5))
      (TripleDirectionCharts.cross (line (normS u) (normT u) (p 0) (p 1))
        (line (normS u) (normT u) (p 2) (p 3))) := by
  simp only [six,dotP,map_sum,map_mul,line_eval,TripleDirectionCharts.dot]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  fin_cases l <;> simp [crossP,TripleDirectionCharts.cross,line_eval]

/-- The good-secant condition is itself one nonempty polynomial open
in the SAME normalized parameter space as the rank minor. -/
noncomputable def goodPoly (m d E : ℕ) : MvPolynomial (NormalParam m d E) ℂ := by
  classical
  letI : Fintype (PairIndex m) := Fintype.ofFinite _
  letI : Fintype (TripleIndex m) := Fintype.ofFinite _
  letI : Fintype (Fin 6 ↪ Fin m) := Fintype.ofFinite _
  exact (∏ p : PairIndex m,diff p)*(∏ p : TripleIndex m,triple p)*
    (∏ p : Fin 6 ↪ Fin m,six p)

theorem good_iff (u : NormalParam m d E → ℂ) :
    eval u (goodPoly m d E)≠0 ↔ TripleUnmarkedCharts.Good (normS u) (normT u) := by
  classical
  let : Fintype (PairIndex m) := Fintype.ofFinite _
  let : Fintype (TripleIndex m) := Fintype.ofFinite _
  let : Fintype (Fin 6 ↪ Fin m) := Fintype.ofFinite _
  simp only [goodPoly,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
    Finset.mem_univ,true_implies,diff_eval,triple_eval,six_eval]
  constructor
  · rintro ⟨⟨hd,ht⟩,hs⟩
    refine ⟨?_,?_,hs⟩
    · intro i j he
      by_contra hn
      exact hd ⟨(i,j),hn⟩ (sub_eq_zero.mpr he.symm)
    · intro i j k hij hik hjk
      exact ht ⟨(i,j,k),hij,hik,hjk⟩
  · rintro ⟨hi,ht,hs⟩
    refine ⟨⟨?_,?_⟩,hs⟩
    · intro p
      exact sub_ne_zero.mpr (fun h => p.property (hi h).symm)
    · intro p
      exact ht p.val.1 p.val.2.1 p.val.2.2 p.property.1 p.property.2.1 p.property.2.2

theorem goodPoly_ne (m d E : ℕ) : goodPoly m d E≠0 := by
  obtain ⟨s,t,hg⟩ := TripleUnmarkedCharts.exists_good m
  let w : NormalParam m d E → ℂ := pack s t (fun _ => 0)
  have h : eval w (goodPoly m d E)≠0 := (good_iff w).mpr (by
    simpa only [w,pack_S,pack_T] using hg)
  intro hz
  exact h (by rw [hz,map_zero])

/-- The raw uniform satellite rank bound implies the exact required
normalized bound AND all good secant conditions simultaneously. -/
theorem good_normalized_rank (N : ℕ)
    (h : ∃ u : RawParam m d E → ℂ,N≤(rawMatrix u).rank) :
    ∃ s t : Fin m → ℂ,TripleUnmarkedCharts.Good s t ∧
      ∃ v : Param m d E → ℂ,N≤(partialMapData s t v).rank := by
  classical
  obtain ⟨s,t,v,hv⟩ := normalized_rank N h
  let w := pack s t v
  obtain ⟨P,hP,hgood⟩ := SatelliteOrderedPrefixAssembly.local_rank_open
    (normPoly m d E) w N (by rwa [eval_normPoly,show normS w=s from pack_S s t v,
      show normT w=t from pack_T s t v,show normU w=v from pack_U s t v])
  have hex : ∃ u : NormalParam m d E → ℂ,eval u (P*goodPoly m d E)≠0 := by
    by_contra! H
    apply mul_ne_zero hP (goodPoly_ne m d E)
    apply MvPolynomial.funext
    intro u
    rw [H u,map_zero]
  obtain ⟨u,hu⟩ := hex
  rw [map_mul] at hu
  refine ⟨normS u,normT u,(good_iff u).mp (right_ne_zero_of_mul hu),normU u,?_⟩
  have H := hgood u (left_ne_zero_of_mul hu)
  rwa [eval_normPoly] at H

/-- The unnormalized exact rank theorem (T) to be supplied by the
existing uniform satellite construction. This is a proposition, not
a new axiom or a claim that the remaining theorem has compiled. -/
def RawOvermark : Prop :=
  ∀ m d E : ℕ, 5 ≤ m → 2*(m+d) ≤ 3*m-2 →
    ∃ u : RawParam m d E → ℂ,
      min (3*m*m) ((m+d)*(2*m+1)+3*E) ≤ (rawMatrix u).rank

theorem normalized_of_raw (h : RawOvermark) :
    OddHeadScheduleIntegration.NormalizedOvermark := by
  intro m d E hm hd
  exact good_normalized_rank _ (h m d E hm hd)


end ResearchVerification.Friedland.SquareH2.TripleOvermarkNormalization

end

-- ResearchVerification.Friedland.SquareH2.SatelliteRawIntegration
section




/-! Reindex the assembled actual square satellite matrix back to
the precise raw overmark statement. Only the arithmetic BudgetPlan
existence is still a premise; no geometric witness is assumed. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteRawIntegration

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily SatelliteSectorDispatch
open scoped Nat BigOperators

variable {m d E : ℕ}

/-- The original m+d own point labels, without normalization or
additional coordinates, are equivalent to the actual layout labels. -/
def pointEquiv (L : Layout) (hk : marks L=m+d) :
    TripleKernelGroupAssembly.Marks m d ≃ Mark L :=
  finSumFinEquiv.trans (finCongr hk.symm)

def coordEquiv (L : Layout) (hm : width L=m) : Fin m ≃ Coord L :=
  finCongr hm.symm

def rowEquiv (L : Layout) (hm : width L=m) :
    TripleOvermarkCoordinates.Cell m ≃ Rows L :=
  (Equiv.refl (Fin 3)).prodCongr
    ((coordEquiv L hm).prodCongr (coordEquiv L hm))

def colEquiv (L : Layout) (hm : width L=m) (hk : marks L=m+d) :
    TripleKernelGroupAssembly.Col m d E ≃ Col L E :=
  ((pointEquiv L hk).prodCongr ((Equiv.refl (Fin 3)).sumCongr
    ((coordEquiv L hm).sumCongr (coordEquiv L hm)))).sumCongr
    (Equiv.refl (Fin E × Fin 3))

def rawPack (L : Layout) (hm : width L=m) (hk : marks L=m+d)
    (x : Mark L → Fin 3 → ℂ) (y z : Mark L → Coord L → ℂ)
    (u v : Fin E → Coord L → ℂ) :
    TripleOvermarkNormalization.RawParam m d E → ℂ
  | .inl (p,.inl i) => x (pointEquiv L hk p) i
  | .inl (p,.inr (.inl j)) => y (pointEquiv L hk p) (coordEquiv L hm j)
  | .inl (p,.inr (.inr j)) => z (pointEquiv L hk p) (coordEquiv L hm j)
  | .inr (p,.inl j) => u p (coordEquiv L hm j)
  | .inr (p,.inr j) => v p (coordEquiv L hm j)

/-- This is the literal original three-arm partial tangent, not a
new matrix having only the same number of rows and columns. -/
theorem matrix_eq (L : Layout) (hm : width L=m) (hk : marks L=m+d)
    (x : Mark L → Fin 3 → ℂ) (y z : Mark L → Coord L → ℂ)
    (u v : Fin E → Coord L → ℂ) :
    TripleOvermarkNormalization.rawMatrix (rawPack L hm hk x y z u v)=
      (actual L E x y z u v).submatrix (rowEquiv L hm) (colEquiv L hm hk) := by
  classical
  ext q c
  rcases q with ⟨l,j,k⟩
  rcases c with ⟨p,i|i|i⟩|⟨p,i⟩
  · rfl
  · change (if i=j then x (pointEquiv L hk p) l*z (pointEquiv L hk p) (coordEquiv L hm k) else 0)=
      (if coordEquiv L hm i=coordEquiv L hm j then
        x (pointEquiv L hk p) l*z (pointEquiv L hk p) (coordEquiv L hm k) else 0)
    simp only [Equiv.apply_eq_iff_eq]
  · change (if i=k then x (pointEquiv L hk p) l*y (pointEquiv L hk p) (coordEquiv L hm j) else 0)=
      (if coordEquiv L hm i=coordEquiv L hm k then
        x (pointEquiv L hk p) l*y (pointEquiv L hk p) (coordEquiv L hm j) else 0)
    simp only [Equiv.apply_eq_iff_eq]
  · rfl

/-- All genuine factors of any assembled common specialization give
a witness in the exact original raw family with the same rank. -/
theorem rank_transport (L : Layout) (hm : width L=m) (hk : marks L=m+d)
    (a b : Fin E → Block L) (w : Param L E → ℂ) :
    ∃ u : TripleOvermarkNormalization.RawParam m d E → ℂ,
      (TripleOvermarkNormalization.rawMatrix u).rank=((matrix L E a b).map (eval w)).rank := by
  let x := fun p i => eval w (xp L E p i)
  let y := fun p i => eval w (yp L E p i)
  let z := fun p i => eval w (zp L E p i)
  let u := fun p i => eval w (up L E a p i)
  let v := fun p i => eval w (vp L E b p i)
  refine ⟨rawPack L hm hk x y z u v,?_⟩
  rw [matrix_eq,Matrix.rank_submatrix,eval_matrix]

open SatelliteRestrictedProviders

def RestrictedRaw : Prop :=
  ∀ m d E : ℕ,5 ≤ m → 2*(m+d)+3 ≤ 3*m →
    ∃ u : TripleOvermarkNormalization.RawParam m d E → ℂ,
      min (3*m*m) ((m+d)*(2*m+1)+3*E) ≤
        (TripleOvermarkNormalization.rawMatrix u).rank

/-- All layouts in the stronger head range follow from exactly the
nineteen finite witnesses. The unrestricted arithmetic plan is reused,
but the geometry dispatch never references an excluded profile. -/
theorem raw_of_providers (hCross : CrossProvider) (hJet : JetCrossProvider)
    (hJoint : JointProvider) : RestrictedRaw := by
  intro m d E _hm hd
  obtain ⟨L,ha,hwidth,hmarks⟩ := exists_singleton m d hd
  obtain ⟨P⟩ := SatelliteBudgetPlan.all_plans L
  obtain ⟨a,b,w,hw⟩ := rank_of_plan hCross hJet hJoint L ha P E
  obtain ⟨u,hu⟩ := rank_transport L hwidth hmarks a b w
  refine ⟨u,?_⟩
  rw [hu]
  simpa only [hwidth,hmarks,pow_two,mul_assoc] using hw

end ResearchVerification.Friedland.SquareH2.SatelliteRawIntegration

end

