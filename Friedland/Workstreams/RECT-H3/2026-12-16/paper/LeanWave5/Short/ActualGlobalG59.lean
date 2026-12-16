import RowOpenG59
import FrameG59
import StandaloneG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {a b c r : ℕ}
abbrev Lbl (r a : ℕ) := Fin r ⊕ Fin a
abbrev Full (a b c : ℕ) := Fin a → ExtendedB b → ExtendedC c → ℂ
abbrev Small (a b c : ℕ) := Fin a → CornerRow b c → ℂ
def support (i : Fin a) (f : CornerRow b c → ℂ) : Small a b c :=
  fun j => if j=i then f else 0
def xG (e : Fin r → Bool → Fin a) (t : Lbl r a) (i : Fin a) : ℂ :=
  match t with
  | .inl s => (if e s false=i then 1 else 0)+(if e s true=i then 1 else 0)
  | .inr j => if j=i then 1 else 0
def yG (p : Par a b c r → ℂ) (t : Lbl r a) : ExtendedB b → ℂ :=
  match t with
  | .inl s => Sum.elim (yOld p s) (fun _ => 0)
  | .inr j => tilted 1 (slope j) (yNew p j)
def zG (p : Par a b c r → ℂ) (t : Lbl r a) : ExtendedC c → ℂ :=
  match t with
  | .inl s => Sum.elim (zOld p s) (fun _ => 0)
  | .inr j => tilted 1 (slope j) (zNew p j)
def rowFrame (i : Fin a) (T : ExtendedB b → ExtendedC c → ℂ) :=
  withoutCore (fun j l => frame i (fun k => frame i (T k) l) j)

def addColumn (p : Par a b c r → ℂ) (t : Lbl r a) (f : Fin a → ℂ) : Full a b c :=
  fun i j l => f i * (yG p t j * zG p t l)
def leftColumn (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) (t : Lbl r a)
    (f : ExtendedB b → ℂ) : Full a b c :=
  fun i j l => xG e t i * (f j * zG p t l)
def rightColumn (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) (t : Lbl r a)
    (f : ExtendedC c → ℂ) : Full a b c :=
  fun i j l => xG e t i * (yG p t j * f l)
def quotientRows (T : Full a b c) : Small a b c :=
  fun i => rowFrame i (T i)
def qSpace (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) :
    Submodule ℂ (Small a b c) :=
  Submodule.span ℂ {f | (∃ t u, f = quotientRows (addColumn p t u)) ∨
    (∃ t v, f = quotientRows (leftColumn e p t v)) ∨
    (∃ t w, f = quotientRows (rightColumn e p t w))}

theorem add_memQ (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ)
    (t : Lbl r a) (f : Fin a → ℂ) :
    quotientRows (addColumn p t f) ∈ qSpace e p :=
  Submodule.subset_span (Or.inl ⟨t,f,rfl⟩)
theorem left_memQ (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ)
    (t : Lbl r a) (f : ExtendedB b → ℂ) :
    quotientRows (leftColumn e p t f) ∈ qSpace e p :=
  Submodule.subset_span (Or.inr (Or.inl ⟨t,f,rfl⟩))
theorem right_memQ (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ)
    (t : Lbl r a) (f : ExtendedC c → ℂ) :
    quotientRows (rightColumn e p t f) ∈ qSpace e p :=
  Submodule.subset_span (Or.inr (Or.inr ⟨t,f,rfl⟩))

theorem frame_scale {n d : ℕ} (i : Fin n) (m : ℂ) (x : ExtendedB d → ℂ)
    (j : ExtendedB d) : frame i (fun k => m * x k) j = m * frame i x j := by
  cases j with
  | inl => rfl
  | inr f => cases f <;> simp [frame,transverse]; ring

theorem frame_outer (i : Fin a) (m : ℂ) (y : ExtendedB b → ℂ) (z : ExtendedC c → ℂ) :
    rowFrame i (fun j l => m*(y j*z l)) =
      m • withoutCore (fun j l => frame i y j * frame i z l) := by
  have h₁ (j : ExtendedB b) (l : ExtendedC c) :
      frame i (fun k => frame i (fun o => m * (y k * z o)) l) j =
        m * (frame i y j * frame i z l) := by
    have hh (k : ExtendedB b) : frame i (fun o => m * (y k * z o)) l =
        (m * y k) * frame i z l := by
      simp_rw [← mul_assoc m]
      exact frame_scale i _ z l
    simp_rw [hh]
    have he : (fun k => (m * y k) * frame i z l) =
        fun k => (m * frame i z l) * y k := by funext k; ring
    rw [he,frame_scale]
    ring
  funext q
  rcases q with ⟨j,l⟩ | ⟨j,l⟩ | ⟨j,l⟩
  · exact h₁ (.inr j) (.inr l)
  · exact h₁ (.inl j) (.inr l)
  · exact h₁ (.inr j) (.inl l)

theorem frame_old {n d : ℕ} (i : Fin n) (y : Fin d → ℂ) :
    frame i (Sum.elim y (fun _ => 0)) = Sum.elim y (fun _ => 0) := by
  funext q
  cases q with
  | inl => rfl
  | inr f => cases f <;> simp [frame,transverse]

theorem radialQ (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) (i j : Fin a) :
    support i (radial 1 (slope j-slope i) (slope j-slope i) (yNew p j) (zNew p j)) ∈ qSpace e p := by
  convert add_memQ e p (.inr j) (fun k => if k=i then 1 else 0) using 1
  funext k
  change support i _ k = rowFrame k
    (fun j' l => (if k=i then 1 else 0)*(yG p (.inr j) j'*zG p (.inr j) l))
  rw [frame_outer]
  by_cases hk : k = i
  · subst k
    simp only [support,↓reduceIte,one_smul,yG,zG,frame_tilt,actual_A]
  · simp [support,hk]
#print axioms radialQ
end
end RectangularH3.G59
