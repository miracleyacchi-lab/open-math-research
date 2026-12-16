import PairResidueG59
import HardLeakG59
namespace RectangularH3.G59
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
variable {a b c r : ℕ}

def xEta (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (t : Lbl r a) (i : Fin a) : ℂ :=
  xG e t i + match t with
    | .inl t => if recv t = some i then η else 0
    | .inr _ => 0
def leftEta (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (t : Lbl r a) (f : ExtendedB b → ℂ) : Full a b c :=
  fun i j l => xEta e recv η t i * (f j * zG p t l)
def rightEta (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (t : Lbl r a) (f : ExtendedC c → ℂ) : Full a b c :=
  fun i j l => xEta e recv η t i * (yG p t j * f l)

def qEta (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) : Submodule ℂ (Small a b c) :=
  Submodule.span ℂ {f | (∃ t u, f = quotientRows (addColumn p t u)) ∨
    (∃ t v, f = quotientRows (leftEta e recv η p t v)) ∨
    (∃ t w, f = quotientRows (rightEta e recv η p t w))}

theorem qEta_add (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (t : Lbl r a) (u : Fin a → ℂ) :
    quotientRows (addColumn p t u) ∈ qEta e recv η p :=
  Submodule.subset_span (Or.inl ⟨t,u,rfl⟩)

theorem left_eta_new (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (i : Fin a) (f : ExtendedB b → ℂ) :
    support i (withoutCore (fun j l => frame i f j * tilted 1 0 (zNew p i) l)) ∈ qEta e recv η p := by
  have hh : quotientRows (leftEta e recv η p (.inr i) f) ∈ qEta e recv η p :=
    Submodule.subset_span (Or.inr (Or.inl ⟨.inr i,f,rfl⟩))
  convert hh using 1
  funext k
  change support i _ k = rowFrame k (fun j l => xEta e recv η (.inr i) k * (f j * zG p (.inr i) l))
  rw [frame_outer]
  by_cases h : k=i
  · subst k
    simp [support,xEta,xG,zG,frame_tilt]
  · simp [support,xEta,xG,h,Ne.symm h]

theorem right_eta_new (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (i : Fin a) (f : ExtendedC c → ℂ) :
    support i (withoutCore (fun j l => tilted 1 0 (yNew p i) j * frame i f l)) ∈ qEta e recv η p := by
  have hh : quotientRows (rightEta e recv η p (.inr i) f) ∈ qEta e recv η p :=
    Submodule.subset_span (Or.inr (Or.inr ⟨.inr i,f,rfl⟩))
  convert hh using 1
  funext k
  change support i _ k = rowFrame k (fun j l => xEta e recv η (.inr i) k * (yG p (.inr i) j * f l))
  rw [frame_outer]
  by_cases h : k=i
  · subst k
    simp [support,xEta,xG,yG,frame_tilt]
  · simp [support,xEta,xG,h,Ne.symm h]

theorem own_eta (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (i : Fin a) (u : Vec b) (v : Vec c) :
    support i (ownStrip u v) ∈ qEta e recv η p := by
  have hh := (qEta e recv η p).add_mem (left_eta_new e recv η p i (Sum.elim u (fun _ => 0)))
    (right_eta_new e recv η p i (Sum.elim v (fun _ => 0)))
  rw [frame_old,frame_old] at hh
  convert hh using 1
  funext k q
  by_cases hk : k=i
  · have H := congrFun (actual_own 1 (yNew p i) u (zNew p i) v) q
    rcases q with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> simpa [support,hk,withoutCore] using H.symm
  · simp [support,hk]

theorem q_eta_rows_mem (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (f : Small a b c)
    (h : ∀ i, support i (f i) ∈ qEta e recv η p) : f ∈ qEta e recv η p := by
  have H := (qEta e recv η p).sum_mem (t := Finset.univ) (fun i _ => h i)
  convert H using 1
  funext k q
  simp only [support,Finset.sum_apply]
  rw [Fintype.sum_eq_single k]
  · simp
  · intro j hj; simp [Ne.symm hj]

/-- The literal right-arm projection of a moved old label can be reduced
to its transverse component on every row by subtracting only actual
unchanged new owner arms. No η-limit is taken here. -/
theorem old_right_transverse_eta (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (t : Fin r) (q : Bool → ℂ) :
    (fun k => strip (fun j => xEta e recv η (.inl t) k * transverse k q * yOld p t j) 0)
      ∈ qEta e recv η p := by
  let B : Small a b c := fun k =>
    ownStrip (fun j => xEta e recv η (.inl t) k * (yOld p t j * q false)) 0
  have hB : B ∈ qEta e recv η p := q_eta_rows_mem e recv η p B (fun k => own_eta e recv η p k _ _)
  have hA : quotientRows (rightEta e recv η p (.inl t) (Sum.elim (fun _ => 0) q)) ∈ qEta e recv η p :=
    Submodule.subset_span (Or.inr (Or.inr ⟨.inl t,_,rfl⟩))
  convert (qEta e recv η p).sub_mem hA hB using 1
  funext k l
  change strip _ _ l = rowFrame k (fun j l => xEta e recv η (.inl t) k *
    (yG p (.inl t) j * Sum.elim (fun _ => 0) q l)) l - B k l
  rw [frame_outer]
  simp only [yG,frame_old,old_frame,local_old_C,Bool.false_eq_true,↓reduceIte]
  rcases l with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩
  · simp [strip,ownStrip,B]
  · cases f <;> simp [strip,ownStrip,B] <;> ring
  · cases f <;> simp [strip,ownStrip,B]

theorem oldY_eta_basis (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (i : Fin a) (s : Inc r e i) :
    ∃ q : Bool → ℂ, (∀ k : Fin a, xG e (.inl s.val.1) k * transverse k q = if k=i then 1 else 0) ∧
      support i (strip (yOld p s.val.1) 0) +
        η • (fun k => if recv s.val.1=some k then strip (fun j => transverse k q*yOld p s.val.1 j) 0
          else 0) ∈ qEta e recv η p := by
  obtain ⟨q,hq⟩ := edge_select e h i s
  refine ⟨q,hq,?_⟩
  convert old_right_transverse_eta e recv η p s.val.1 q using 1
  funext k l
  have H : xEta e recv η (.inl s.val.1) k * transverse k q =
      (if k=i then 1 else 0) + (if recv s.val.1=some k then η*transverse k q else 0) := by
    rw [xEta,add_mul,hq]
    by_cases hr : recv s.val.1=some k <;> simp [hr]
  change (support i _ k + η • (if recv s.val.1=some k then _ else 0)) l = _
  simp only [Pi.add_apply,Pi.smul_apply, smul_eq_mul]
  rcases l with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩
  · simp only [support]
    split_ifs <;> simp [strip]
  · cases f
    · simp only [support]
      split_ifs <;> simp [strip]
    · simp only [support,strip,↓reduceIte,H,add_mul,← mul_assoc]
      split_ifs <;> simp [strip,mul_assoc]
  · cases f <;> simp only [support] <;> split_ifs <;> simp [strip]


theorem old_left_transverse_eta (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (t : Fin r) (q : Bool → ℂ) :
    (fun k => strip 0 (fun j => xEta e recv η (.inl t) k * transverse k q * zOld p t j))
      ∈ qEta e recv η p := by
  let B : Small a b c := fun k =>
    ownStrip 0 (fun j => xEta e recv η (.inl t) k * (q false * zOld p t j))
  have hB : B ∈ qEta e recv η p := q_eta_rows_mem e recv η p B (fun k => own_eta e recv η p k _ _)
  have hA : quotientRows (leftEta e recv η p (.inl t) (Sum.elim (fun _ => 0) q)) ∈ qEta e recv η p :=
    Submodule.subset_span (Or.inr (Or.inl ⟨.inl t,_,rfl⟩))
  convert (qEta e recv η p).sub_mem hA hB using 1
  funext k l
  change strip _ _ l = rowFrame k (fun j l => xEta e recv η (.inl t) k *
    (Sum.elim (fun _ => 0) q j * zG p (.inl t) l)) l - B k l
  rw [frame_outer]
  simp only [zG,frame_old,old_frame,local_old_B,Bool.false_eq_true,↓reduceIte]
  rcases l with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩
  · simp [strip,ownStrip,B]
  · cases f <;> simp [strip,ownStrip,B]
  · cases f <;> simp [strip,ownStrip,B] <;> ring

theorem oldZ_eta_basis (e : Fin r → Bool → Fin a) (recv : Fin r → Option (Fin a)) (η : ℂ)
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (i : Fin a) (s : Inc r e i) :
    ∃ q : Bool → ℂ, (∀ k : Fin a, xG e (.inl s.val.1) k * transverse k q = if k=i then 1 else 0) ∧
      support i (strip 0 (zOld p s.val.1)) +
        η • (fun k => if recv s.val.1=some k then strip 0 (fun j => transverse k q*zOld p s.val.1 j)
          else 0) ∈ qEta e recv η p := by
  obtain ⟨q,hq⟩ := edge_select e h i s
  refine ⟨q,hq,?_⟩
  convert old_left_transverse_eta e recv η p s.val.1 q using 1
  funext k l
  have H : xEta e recv η (.inl s.val.1) k * transverse k q =
      (if k=i then 1 else 0) + (if recv s.val.1=some k then η*transverse k q else 0) := by
    rw [xEta,add_mul,hq]
    by_cases hr : recv s.val.1=some k <;> simp [hr]
  change (support i _ k + η • (if recv s.val.1=some k then _ else 0)) l = _
  simp only [Pi.add_apply,Pi.smul_apply, smul_eq_mul]
  rcases l with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩
  · simp only [support]
    split_ifs <;> simp [strip]
  · cases f <;> simp only [support] <;> split_ifs <;> simp [strip]
  · cases f
    · simp only [support]
      split_ifs <;> simp [strip]
    · simp only [support,strip,↓reduceIte,H,add_mul,← mul_assoc]
      split_ifs <;> simp [strip,mul_assoc]

#print axioms oldY_eta_basis
#print axioms oldZ_eta_basis
end
end RectangularH3.G59
