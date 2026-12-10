import ResearchVerification.Friedland.SatellitePrefixRank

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

#print axioms prefix_polynomial
#print axioms simultaneous_prefixes
#print axioms own_column
#print axioms radial_column

end ResearchVerification.Friedland.SatelliteJetPrefixApplication
