import DuetU2.IntBasisZ
import DuetU2.Rado

/-!
# 受け手の条件を第二ベクトルそのもので述べる

`intbasis_concrete` の具体的なデータ（交わりの基底 `X`、自由なベクトル `F`、係数行列 `C`）は、
第二ベクトル `y_t` そのものと交わりの基底 `X` から作れる。条件は各番号 `i` で

* 番号 `i` の点の第二ベクトル `y_t`（`M_i` 本）が一次独立、
* `X_i` と `X_{prv i}` を並べたものが一次独立で、どれも `U_i = span {y_t : t は番号 i}` に入る

ことだけである（`concrete_of_vectors`）。このとき `F_i` は `U_i` での基底の延長として取れ（`block_basis`）、
`C_i` は `y_t` の座標で、`y_t` が独立なので正則になる。

従って `S_r` は次から従う（`intbasis_vectors`）：
* 各点 `u` で、上の条件を満たす `y, X` で `U_{u.1} + U_{nxt u.1}` が全体となるものがある。
* 各受け手 `g` で、上の条件を満たす `y, z, X` で、受け手の集合（`J` の係数は結合が `span X_{u.1}` に入る係数全体）が全体を張る。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule

set_option linter.unusedSectionVars false

variable {a b c : ℕ} {prv : Fin a → Fin a} {d f : Fin a → ℕ}

/-- 部分空間の中で、小さい部分空間を法として独立なベクトルを `n` 本取る。 -/
theorem extend_li {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T S : Submodule ℂ V) (hTS : T ≤ S) (n : ℕ) (hn : finrank ℂ S = finrank ℂ T + n) :
    ∃ F : Fin n → V, (∀ r, F r ∈ S) ∧ LinearIndependent ℂ (T.mkQ ∘ F) := by
  classical
  have h1 := finrank_map_mkQ_add T S
  rw [sup_eq_left.mpr hTS] at h1
  set Wq := S.map T.mkQ
  have hWq : finrank ℂ Wq = n := by omega
  let B : Basis (Fin n) ℂ Wq := (Module.finBasis ℂ Wq).reindex (finCongr hWq)
  have hmem : ∀ r, ∃ s ∈ S, T.mkQ s = (B r : V ⧸ T) := fun r => (Submodule.mem_map).mp (B r).2
  choose F hFS hFq using hmem
  refine ⟨F, hFS, ?_⟩
  have : T.mkQ ∘ F = Wq.subtype ∘ B := funext fun r => hFq r
  rw [this]
  exact B.linearIndependent.map' Wq.subtype (Submodule.ker_subtype _)

/-- 番号 `i` の基底：`X_i, X_{prv i}` を `U_i` の基底に延長する。 -/
theorem block_basis {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (i : Fin a) (yb : Lab prv d f i → V) (hy : LinearIndependent ℂ yb)
    (X : Fin (d i) → V) (X' : Fin (d (prv i)) → V) (hXX : LinearIndependent ℂ (Sum.elim X X'))
    (hX : ∀ r, X r ∈ span ℂ (Set.range yb)) (hX' : ∀ r, X' r ∈ span ℂ (Set.range yb)) :
    ∃ F : Fin (f i) → V, (∀ s, F s ∈ span ℂ (Set.range yb)) ∧
      LinearIndependent ℂ (Sum.elim X (Sum.elim X' F)) := by
  classical
  set S := span ℂ (Set.range yb)
  set T := span ℂ (Set.range (Sum.elim X X'))
  have hTS : T ≤ S := by
    rw [span_le]; rintro _ ⟨k, rfl⟩
    rcases k with r | r
    · exact hX r
    · exact hX' r
  have hS : finrank ℂ S = d i + (d (prv i) + f i) := by
    rw [finrank_span_eq_card hy]; simp [Fintype.card_sum]
  have hT : finrank ℂ T = d i + d (prv i) := by
    rw [finrank_span_eq_card hXX]; simp [Fintype.card_sum]
  obtain ⟨F, hFS, hFq⟩ := extend_li T S hTS (f i) (by omega)
  refine ⟨F, hFS, ?_⟩
  have hli := li_sum_of_quot T (Sum.elim X X') (fun k => subset_span ⟨k, rfl⟩) hXX F hFq
  have : Sum.elim X (Sum.elim X' F) = Sum.elim (Sum.elim X X') F ∘ (Equiv.sumAssoc _ _ _).symm := by
    funext k; rcases k with r | r | s <;> rfl
  rw [this]
  exact hli.comp _ (Equiv.injective _)

/-- 番号 `i` の点の第二ベクトルの張る空間。 -/
def Ublk (y : IBPt prv d f → Fin b → ℂ) (i : Fin a) : Submodule ℂ (Fin b → ℂ) :=
  span ℂ (Set.range fun k : Lab prv d f i => y ⟨i, k⟩)

/-- 番号ごとの条件。 -/
def BlockOK (y : IBPt prv d f → Fin b → ℂ) (X : (i : Fin a) → Fin (d i) → Fin b → ℂ) : Prop :=
  ∀ i : Fin a, LinearIndependent ℂ (fun k : Lab prv d f i => y ⟨i, k⟩) ∧
    LinearIndependent ℂ (Sum.elim (X i) (X (prv i))) ∧
    (∀ r, X i r ∈ Ublk y i) ∧ (∀ r, X (prv i) r ∈ Ublk y i)

/-- **第二ベクトルから具体的なデータを作る。** -/
theorem concrete_of_vectors (y : IBPt prv d f → Fin b → ℂ) (X : (i : Fin a) → Fin (d i) → Fin b → ℂ)
    (hB : BlockOK y X) :
    ∃ (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ) (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ),
      (∀ i, (Cc i).det ≠ 0) ∧ (∀ i, LinearIndependent ℂ (bC (prv := prv) X Fc i)) ∧
      (∀ i, span ℂ (Set.range (bC (prv := prv) X Fc i)) = Ublk y i) ∧ yC X Fc Cc = y := by
  classical
  have hF : ∀ i, ∃ F : Fin (f i) → Fin b → ℂ, (∀ s, F s ∈ Ublk y i) ∧
      LinearIndependent ℂ (Sum.elim (X i) (Sum.elim (X (prv i)) F)) := fun i =>
    block_basis (d := d) (f := f) i (fun k : Lab prv d f i => y ⟨i, k⟩) (hB i).1 (X i) (X (prv i)) (hB i).2.1
      (hB i).2.2.1 (hB i).2.2.2
  choose Fc hFU hFli using hF
  have hli : ∀ i, LinearIndependent ℂ (bC (prv := prv) X Fc i) := hFli
  have hspan : ∀ i, span ℂ (Set.range (bC (prv := prv) X Fc i)) = Ublk y i := by
    intro i
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [span_le]; rintro _ ⟨k, rfl⟩
      rcases k with r | r | s
      · exact (hB i).2.2.1 r
      · exact (hB i).2.2.2 r
      · exact hFU i s
    · rw [finrank_span_eq_card (hli i), Ublk, finrank_span_eq_card (hB i).1]
  have hC : ∀ i (k : Lab prv d f i), ∃ cf : Lab prv d f i → ℂ, ∑ k', cf k' • bC (prv := prv) X Fc i k' = y ⟨i, k⟩ := by
    intro i k
    have : y ⟨i, k⟩ ∈ span ℂ (Set.range (bC (prv := prv) X Fc i)) := by
      rw [hspan i]; exact subset_span ⟨k, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp this
  choose Cf hCf using hC
  let Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ := fun i => Matrix.of fun k k' => Cf i k k'
  have hyC : yC X Fc Cc = y := by
    funext t; obtain ⟨i, k⟩ := t; exact hCf i k
  refine ⟨Fc, Cc, fun i => ?_, hli, hspan, hyC⟩
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hv0
  have hsum : ∑ k, v k • y ⟨i, k⟩ = 0 := by
    calc ∑ k, v k • y ⟨i, k⟩ = ∑ k, v k • ∑ k', Cc i k k' • bC (prv := prv) X Fc i k' := by
          refine sum_congr rfl (fun k _ => ?_); rw [← hCf i k]; rfl
      _ = ∑ k', (∑ k, v k * Cc i k k') • bC (prv := prv) X Fc i k' := by
          simp_rw [smul_sum, smul_smul, sum_smul]; rw [sum_comm]
      _ = 0 := by
          refine sum_eq_zero (fun k' _ => ?_)
          have := congrFun hv k'
          simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
          rw [this, zero_smul]
  funext k
  exact Fintype.linearIndependent_iff.mp (hB i).1 v hsum k

/-- **第二ベクトルによる受け手の条件から `S_r`。** -/
theorem intbasis_vectors {N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) {nxt : Fin a → Fin a}
    (hpn : ∀ i, prv (nxt i) = i)
    (lc uo vsc : IBPt prv d f → ℂ) (dst : IBPt prv d f → Fin a)
    (hdist : ∀ j u : IBPt prv d f, j ≠ u → j.1 = u.1 → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u : IBPt prv d f, j.1 = u.1 → lc j = lc u → dst j = dst u)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → IBPt prv d f) (g3 : κ3 → Fin a)
    (hFv : ∀ u : IBPt prv d f, ∃ (y : IBPt prv d f → Fin b → ℂ) (X : (i : Fin a) → Fin (d i) → Fin b → ℂ),
      BlockOK y X ∧ Ublk y u.1 ⊔ Ublk y (nxt u.1) = ⊤)
    (hcv : ∀ g, ∃ (y : IBPt prv d f → Fin b → ℂ) (X : (i : Fin a) → Fin (d i) → Fin b → ℂ)
      (z : IBPt prv d f → Fin c → ℂ), BlockOK y X ∧
      span ℂ (recvSet Sigma.fst nxt lc uo vsc dst y z (fun u => WspC y (X u.1) u.1) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)) := by
  refine intbasis_concrete hN hc hpn lc uo vsc dst hdist hdst t3i g3 (fun u => ?_) (fun g => ?_)
  · obtain ⟨y, X, hB, hU⟩ := hFv u
    obtain ⟨Fc, Cc, hdet, -, hsp, -⟩ := concrete_of_vectors y X hB
    exact ⟨X, Fc, Cc, hdet _, hdet _, by rw [hsp, hsp]; exact hU⟩
  · obtain ⟨y, X, z, hB, hsp⟩ := hcv g
    obtain ⟨Fc, Cc, hdet, hli, -, hy⟩ := concrete_of_vectors y X hB
    refine ⟨X, Fc, Cc, z, fun u _ => ⟨hdet _, hdet _, hli _⟩, ?_⟩
    rw [hy]; exact hsp

end RectangularH3.DuetU2
