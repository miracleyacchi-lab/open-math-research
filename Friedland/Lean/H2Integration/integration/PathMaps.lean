import PathFamily
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix PathDimensions Module LinearMap
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

abbrev domOf {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (_ : V →ₗ[ℂ] W) := V
abbrev codOf {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (_ : V →ₗ[ℂ] W) := W
def spread (t : ℕ) := (ker (pair t (t+1)).mulVecLin).subtype.comp (gapOne t)
def put (low : Bool) (n h k w e t : ℕ) :
    Source n h k →ₗ[ℂ] domOf (family low n h k w e t) :=
  (((replicateMap (Fin n × Fin h) (spread t)).prodMap
    (replicateMap (Fin n × Fin k) (spread t))).prod 0).prod 0
theorem put_ker (low : Bool) (n h k w e t : ℕ) (x : Source n h k) :
    put low n h k w e t x ∈ ker (family low n h k w e t) := by
  rw [mem_ker]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · exact funext fun i => mem_ker.mp (gapOne t (x.1 i)).property
  · exact funext fun i => mem_ker.mp (gapOne t (x.2 i)).property
  · exact map_zero (receivers n h w (e*w) (shortS low t) (longS low t) t)
  · exact map_zero (balanced low n h k w e t)

def shortId {w : ℕ} (r : Fin (2*w)) : Fin w := ⟨(firstId r).val,first_small r⟩
def shortD (a : ℕ) (second : Bool) := if second then a+1 else a

def collect (n h w d a b t : ℕ) :
    codOf (receivers n h w d a b t) →ₗ[ℂ] Rows n h w d :=
  let sh : ((Fin w × Fin h) → Out (a+2) a → ℂ) →ₗ[ℂ] Table (2*w) h :=
    LinearMap.pi fun rj => (readDiag (a+2) a (shortD a (isSecond rj.1))).comp
      (LinearMap.proj (shortId rj.1,rj.2))
  (sh.prodMap (replicateMap (Fin n × Fin h) (readDiag (b+1) b b))).prodMap
    (replicateMap (Fin d) (readDiag (t+1) t t))

theorem collect_zero (n h w d a b t : ℕ) (X : domOf (receivers n h w d a b t)) :
    collect n h w d a b t (receivers n h w d a b t X) = 0 := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext rj
    have h' := read_kills (l:=a+2) (s:=a) (d:=shortD a (isSecond rj.1))
      (by unfold shortD; split <;> omega) (by unfold shortD;split <;> omega)
    exact DFunLike.congr_fun h' (X.1.1 (shortId rj.1,rj.2))
  · funext ij
    exact DFunLike.congr_fun (read_kills (l:=b+1) (s:=b) (d:=b) le_rfl (by omega)) (X.1.2 ij)
  · funext r
    exact DFunLike.congr_fun (read_kills (l:=t+1) (s:=t) (d:=t) le_rfl (by omega)) (X.2 r)

def project (low : Bool) (n h k w e t : ℕ) :
    codOf (family low n h k w e t) →ₗ[ℂ] Rows n h w (e*w) :=
  (collect n h w (e*w) (shortS low t) (longS low t) t).comp
    ((LinearMap.snd ℂ _ _).comp (LinearMap.fst ℂ _ _))

theorem project_zero (low : Bool) (n h k w e t : ℕ) :
    (project low n h k w e t).comp (family low n h k w e t) = 0 := by
  apply LinearMap.ext
  intro X
  exact collect_zero n h w (e*w) (shortS low t) (longS low t) t X.1.2

#print axioms put_ker
#print axioms project_zero
end
end ResearchVerification.Friedland.RectH2.Chain
