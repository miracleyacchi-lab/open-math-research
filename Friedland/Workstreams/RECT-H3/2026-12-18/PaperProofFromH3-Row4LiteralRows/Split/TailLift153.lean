import TailRows153
import PacketReceiver

/-! Literal receiver outputs from the genuine tail charge.  The
receiving middle factor is the projection of the same core
combination, not a freshly chosen independent vector. -/
namespace RectangularH3.SmallWide.Split153
open RectangularH3.Packet Matrix
noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]

def coreWeight (role : TailRole a) (w : ℂ) : ℂ :=
  match role with
  | .core _ _ => w
  | _ => 0

def rawCoreMiddle (y : ListOf r b) (j : J → Fin r)
    (role : J → TailRole a) (w : J → ℂ) : Coords b :=
  ∑ l, coreWeight (role l) (w l) • y (j l)

theorem projected_rawCoreMiddle {k : ℕ} (y : ListOf r b) (j : J → Fin r)
    (role : J → TailRole a) (w : J → ℂ) (F : Matrix (Fin b) (Fin k) ℂ) :
    vecMul (rawCoreMiddle y j role w) F =
      ∑ l, coreWeight (role l) (w l) • vecMul (y (j l)) F := by
  change F.vecMulLinear (rawCoreMiddle y j role w) = _
  simp only [rawCoreMiddle,map_sum,map_smul,Matrix.vecMulLinear_apply]

variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
variable (center : Fin r → ℂ) (slope : ℂ → ℂ → Fin r → ℂ) (velocity : ℂ → ℂ → ListOf r a)

/-- At the evaluation's own valuation anchor all tail contributions
are killed; the core list remains as one actual middle combination. -/
theorem genuine_core_combination {P q h : ℕ} (hP : 0<P) (hh0 : 0<h) (hh : h≤q)
    (i : Fin r) (j : J → Fin r) (W : Coords a) (role : J → TailRole a)
    (ho : ∀ l, x (j l)=x i) (hf : ∀ l, f (j l)=f i)
    (w : J → ℂ) (hw : (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z)
    (ev : TailEvalFits slope velocity P q h i W)
    (fit : ∀ l, RoleFits center slope velocity P q h i (j l) (role l))
    (early_zero : ∀ l n V, role l = .tail n V → n<h → w l=0) :
    box W (rawCoreMiddle y j role w) (z i) ∈ splitActual x y z f center slope velocity := by
  have hrow := genuine_tail_row y z center slope velocity x f hP hh0 hh le_rfl
    i j W role ho hf w hw ev fit early_zero
  have he : (∑ l, w l • roleOutput y z h h i (j l) W (role l)) =
      middleBox W (z i) (rawCoreMiddle y j role w) := by
    rw [rawCoreMiddle,map_sum]
    simp_rw [map_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    cases hR : role l with
    | skip => simp [roleOutput,coreWeight]
    | core => simp [roleOutput,coreWeight,middleBox]
    | tail n V =>
      have hn : ¬(n<h ∧ h=n) := by omega
      simp [roleOutput,coreWeight,hn]
  rw [he] at hrow
  exact hrow

/-- The receiver-ready lift: the prescribed projected combination is
represented by an actual ambient row with the original third label. -/
theorem genuine_projected_core {P q h k : ℕ} (hP : 0<P) (hh0 : 0<h) (hh : h≤q)
    (i : Fin r) (j : J → Fin r) (g : Fin a) (role : J → TailRole a)
    (ho : ∀ l, x (j l)=x i) (hf : ∀ l, f (j l)=f i)
    (w : J → ℂ) (hw : (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z)
    (ev : TailEvalFits slope velocity P q h i (axis g))
    (fit : ∀ l, RoleFits center slope velocity P q h i (j l) (role l))
    (early_zero : ∀ l n V, role l = .tail n V → n<h → w l=0)
    (F : Matrix (Fin b) (Fin k) ℂ) :
    ∃ Y : Coords b, box (axis g) Y (z i) ∈ splitActual x y z f center slope velocity ∧
      vecMul Y F = ∑ l, coreWeight (role l) (w l) • vecMul (y (j l)) F :=
  ⟨rawCoreMiddle y j role w,
    genuine_core_combination x y z f center slope velocity hP hh0 hh i j (axis g) role ho hf
      w hw ev fit early_zero, projected_rawCoreMiddle y j role w F⟩

/-- A chosen earlier tail with unit coefficient gives its actual pure
row. Multiplying the isolated negatively signed limit by −1 is allowed
inside the same common linear space. -/
theorem genuine_earlier_tail {P q h t : ℕ} (hP : 0<P) (hh0 : 0<h) (hh : h≤q) (hth : t<h)
    (i : Fin r) (j : J → Fin r) (W U : Coords a) (role : J → TailRole a)
    (ho : ∀ l, x (j l)=x i) (hf : ∀ l, f (j l)=f i)
    (w : J → ℂ) (hw : (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z)
    (ev : TailEvalFits slope velocity P q h i W)
    (fit : ∀ l, RoleFits center slope velocity P q h i (j l) (role l))
    (s : J) (pick : role s = .tail t U) (unit : w s = 1)
    (others : ∀ l n V, role l=.tail n V → n≤t → l≠s → w l=0) :
    box U (y (j s)) (z i) ∈ splitActual x y z f center slope velocity := by
  classical
  have hz (l : J) (n : ℕ) (V : Coords a)
      (hr : role l=.tail n V) (hn : n<t) : w l=0 := by
    apply others l n V hr hn.le
    intro he
    subst l
    rw [pick] at hr
    have hEq := congrArg (fun v => match v with
      | TailRole.tail j _ => j
      | _ => 0) hr
    change t=n at hEq
    omega
  have hrow := genuine_tail_row y z center slope velocity x f hP hh0 hh hth.le i j W
    role ho hf w hw ev fit hz
  have he : (∑ l, w l • roleOutput y z h t i (j l) W (role l)) = -box U (y (j s)) (z i) := by
    rw [Finset.sum_eq_single s]
    · simp [pick,unit,roleOutput,hth]
    · intro l _ hls
      cases r' : role l with
      | skip => simp [roleOutput]
      | core => simp [roleOutput,hth.ne]
      | tail n V =>
        by_cases ht : t=n
        · have hc := others l n V r' (by omega) hls
          simp [hc]
        · simp [roleOutput,ht]
    · simp
  rw [he] at hrow
  exact (splitActual x y z f center slope velocity).neg_mem_iff.mp hrow

#print axioms genuine_projected_core
#print axioms genuine_earlier_tail
end
end RectangularH3.SmallWide.Split153
