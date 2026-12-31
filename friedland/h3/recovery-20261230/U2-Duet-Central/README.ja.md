# 長方形H3　U2 第8章中央領域の作業（Duet）　2026年12月31日

**U2 の残余 `secondPort1113 (after1326 S)` は閉じていない。** この段で得たのは、第8章の中央領域・
高欠損側の証明が全面的に頼っている「極限で次元を計算し、非零小行列式で ε, η を非零に戻す」議論を、
極限を使わない代数的な補題に置き換えた Lean ライブラリと、第8.42節の補間の事実の Lean 証明である。
どちらも Mathlib だけに依存し、まだ U2 の環境（JoinedClaudeA〜D、small／main 系統）には接続していない。

## 検証
- Lean 4.33.1（commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6、公式リリースの tar を直接取得）
- Mathlib 0df444a360eaa60ab8c11dca51a86af692955474（リポジトリ本体の lake-manifest.json と依存の版も全て一致）。
  キャッシュ配布元に接続できないため、必要な 1,891 件を手元でビルドした。
- 厳格設定 `lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000` でコンパイル rc=0。
- `leanchecker -v` で DuetU2.Degeneration、Interpolation、Generic、Lemma85First、Factorization、LeadingDegree、Strip、Orbit、StripDet、GoodBeta、ShiftBasis、Interp828、DivDiff828、StripCarry、SpanLimit、Combin85、Large85A、Large85B、Lemma85Large、Annihilator、Local72、Sys72、Count72、Main72、Eta72、Basis72、Conc72、Eigen72、EigenConc72、Coloring72、SmallB、SmallPos、SmallA、SmallC、SmallD、SmallCore、Reindex72、Arith85S、Lemma85Small、Lemma85、TangentLimit、Lemma733、Lemma733Q、GroupLimit、Receiver、ReceiverYZ、GenericReceiver、Rado、ABound、Fill、JBound、ReceiverQuot、GenericReceiver2、IntBasis、IntBasisPoint、GroupMatrix、IntBasisZ、IntBasisVec、GroupEmbed、GroupEmbed2、Fam85、Fam85P がいずれも rc=0、`replaying` あり、
  `error|sorryAx|warning|ofReduce|trustCompiler` なし（records/*.kernel.log）。
- `#print axioms`（records/Verify.log）：全364定理が `[propext, Classical.choice, Quot.sound]` のみ。
  sorry、admit、native_decide、追加公理なし。

## 成果1：退化の代数化（lean/DuetU2/Degeneration.lean）
名前空間 `RectangularH3.DuetU2`。K は無限体（ℂ を含む）、A は整域。

```lean
theorem exists_eval_ne_zero_avoid (p : K[X]) (hp : p ≠ 0) (S : Finset K) : ∃ x, x ∉ S ∧ p.eval x ≠ 0
theorem exists_common_nonroot (s : Finset ι) (p : ι → K[X]) (hp : ∀ i ∈ s, p i ≠ 0) (S : Finset K) :
    ∃ x, x ∉ S ∧ ∀ i ∈ s, (p i).eval x ≠ 0
theorem exists_ne_zero_eval_ne_zero (p : K[X]) (hp : p ≠ 0) (S : Finset K) : ∃ x, x ∉ S ∧ x ≠ 0 ∧ p.eval x ≠ 0
theorem ne_zero_of_eq_X_pow_mul {p q : A[X]} {k : ℕ} (h : p = X ^ k * q) (hq : q.eval 0 ≠ 0) : p ≠ 0
theorem det_eq_of_scaled (M N : Matrix n n A[X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j) : M.det = X ^ (∑ i, α i + ∑ j, β j) * N.det
theorem det_ne_zero_of_limit (M N : Matrix n n A[X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j) (h0 : (N.map (eval 0)).det ≠ 0) : M.det ≠ 0
theorem det_ne_zero_of_two_step_limit (M N : Matrix n n A[X][X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j) (N₁ : Matrix n n A[X]) (γ δ : n → ℕ)
    (hN : ∀ i j, (N i j).eval 0 = X ^ (γ i + δ j) * N₁ i j) (h0 : (N₁.map (eval 0)).det ≠ 0) : M.det ≠ 0
theorem exists_two_step_point (P : K[X][X]) (hP : P ≠ 0) (S : Finset K) :
    ∃ ε η, ε ∉ S ∧ ε ≠ 0 ∧ η ∉ S ∧ η ≠ 0 ∧ ((P.map (Polynomial.evalRingHom ε)).eval η) ≠ 0
theorem exists_det_ne_zero_of_limit … : ∃ ε, ε ∉ S ∧ ε ≠ 0 ∧ (M.map (eval ε)).det ≠ 0
theorem exists_det_ne_zero_of_two_step_limit … :
    ∃ ε η, ε ∉ S ∧ ε ≠ 0 ∧ η ∉ S ∧ η ≠ 0 ∧ (M.map (fun p => (p.map (evalRingHom ε)).eval η)).det ≠ 0
theorem le_rank_of_det_submatrix_ne_zero (A : Matrix m n K) (r : k → m) (c : k → n)
    (h : (A.submatrix r c).det ≠ 0) : Fintype.card k ≤ A.rank
theorem exists_rank_ge_of_limit … : ∃ ε, ε ∉ S ∧ ε ≠ 0 ∧ Fintype.card k ≤ (M.map (eval ε)).rank
theorem exists_rank_ge_simultaneous … : ∃ ε, ε ∉ S ∧ ε ≠ 0 ∧ ∀ i ∈ s, Fintype.card (k i) ≤ ((M i).map (eval ε)).rank
theorem complex_exists_det_ne_zero_of_two_step_limit …   -- ℂ での具体形
```
`hMN` が論文の「行と列を ε の冪で割る」操作、`N.map (eval 0)` が「極限の行列」に当たる。
二段の版（外側 η、内側 ε）は第8.43節末「非零小行列式で η、次に ε を非零に戻せる」をそのまま置き換える。
論文で負の冪を掛ける再尺度（第8.41節の `Z_j = η^{1-j} Z̃_j` など）は、全体に共通の冪を掛けて非負にしてから使う。
`exists_rank_ge_simultaneous` は第8.38節の「一位置ごとの非消滅条件を掛ければ全位置で成立する」に当たる。
得た ℂ の点から整数格子の点へは、既存の `GridBase.nonvanishing`／`Target.grid_of_complex`
（RECT-H3/2026-12-16/paper/Lean）で渡せる。

## 成果2：第8.42節の補間（lean/DuetU2/Interpolation.lean）
```lean
theorem lagrange_coeff_ne_zero (β : Fin m → K) (hβ : Function.Injective β) (z : K) (hz : ∀ j, z ≠ β j) (i : Fin m) :
    (∏ j ∈ univ.erase i, (z - β j) / (β i - β j)) ≠ 0
theorem shifted_vandermonde_eq (β : Fin m → K) :
    (Matrix.of fun i (j : Fin m) => β i ^ ((j : ℕ) + 1)) = diagonal β * vandermonde β
theorem det_shifted_vandermonde_ne_zero (β : Fin m → K) (hβ : Function.Injective β) (h0 : ∀ i, β i ≠ 0) :
    (Matrix.of fun i (j : Fin m) => β i ^ ((j : ℕ) + 1)).det ≠ 0
def cond (β : Fin (m + 1) → K) : Matrix (Fin m) (Fin (m + 1)) K := Matrix.of fun e i => β i ^ (e : ℕ)
theorem vandermonde_kernel_coord_ne_zero (β : Fin (m + 1) → K) (hβ : Function.Injective β) (w : Fin (m + 1) → K)
    (hw : cond β *ᵥ w = 0) (hne : w ≠ 0) (i : Fin (m + 1)) : w i ≠ 0
theorem vandermonde_kernel_exists (β : Fin (m + 1) → K) : ∃ w, w ≠ 0 ∧ cond β *ᵥ w = 0
theorem vandermonde_kernel_unique (β : Fin (m + 1) → K) (hβ : Function.Injective β) (w w' : Fin (m + 1) → K)
    (hw : cond β *ᵥ w = 0) (hne : w ≠ 0) (hw' : cond β *ᵥ w' = 0) : ∃ t : K, w' = t • w
```
それぞれ第8.42節の「z が節点と異なれば全係数は非零」「非零の k+1 節点で一次から k+1 次までの行列は可逆」
「最初の r+2 成分で次数0から r までの核は一次元で、どの成分も零でない生成元をもつ（一成分でも零なら
残りの正方行列により全て零）」に当たる（体 K は任意、無限性は不要）。

## 成果3：一般の階数（lean/DuetU2/Generic.lean、第2区切り）
```lean
theorem exists_minor_of_le_rank (A : Matrix m n K) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ r : Fin k → m, ∃ c : Fin k → n, (A.submatrix r c).det ≠ 0
theorem le_rank_iff_exists_minor (A : Matrix m n K) (k : ℕ) :
    k ≤ A.rank ↔ ∃ r : Fin k → m, ∃ c : Fin k → n, (A.submatrix r c).det ≠ 0
def GenericRankGE (M : Matrix m n (MvPolynomial σ K)) (k : ℕ) : Prop :=
  ∃ r : Fin k → m, ∃ c : Fin k → n, (M.submatrix r c).det ≠ 0
theorem genericRankGE_of_point (M : Matrix m n (MvPolynomial σ K)) (x : σ → K) {k : ℕ}
    (h : k ≤ (M.map (MvPolynomial.eval x)).rank) : GenericRankGE M k
theorem exists_point_of_genericRankGE [Infinite K] (s : Finset ι) (M : ∀ i, Matrix (m i) (n i) (MvPolynomial σ K))
    (k : ι → ℕ) (h : ∀ i ∈ s, GenericRankGE (M i) (k i)) :
    ∃ x : σ → K, ∀ i ∈ s, k i ≤ ((M i).map (MvPolynomial.eval x)).rank
```
論文が証明中に特別な値を選ぶ操作（例：補題8.5 の `v_j = s_j`）は `genericRankGE_of_point` で一般の階数に戻り、
複数の受け手・位置での条件は `exists_point_of_genericRankGE` で同じ点にそろう。

## 成果4：補題8.5 第一主張の下界（lean/DuetU2/Lemma85First.lean、第2区切り）
```lean
def tensor (y : Fin Kd → F) (z : Fin l → F) : Fin Kd → Fin l → F := fun a b => y a * z b
def ratio (s v c : Fin P → F) (h j : Fin P) : F := if j = h then c h else (v j - v h) / (s j - s h)
def family69 (hp : p ≤ P) (s v c : Fin P → F) (Y : Fin P → Fin Kd → F) (z : Fin P → Fin l → F)
    (W : Submodule F (Fin p → F)) : Set (Fin Kd → Fin l → F) :=
  {T | ∃ h, T = tensor (Y h) (z h)} ∪
    {T | ∃ h, ∃ w ∈ W, T = tensor (∑ j : Fin p, (w j * ratio s v c h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (z h)}
theorem lemma85_first_lower [CharZero F] (hp : p ≤ P) (hdp : d + 1 ≤ p) :
    ∃ (s v c : Fin P → F) (Y : Fin P → Fin Kd → F) (z : Fin P → Fin l → F) (W : Submodule F (Fin p → F)),
      Function.Injective s ∧ Function.Injective v ∧ finrank F W = d ∧ (∀ w ∈ W, ∑ j, w j = 0) ∧
      min P l * min Kd (d + 1) ≤ finrank F (span F (family69 hp s v c Y z W))
```
`family69` は第8.37節の (69) をそのまま写した定義（追加点は係数を持たない）。証明は論文どおり `v_j = s_j`、
`W = span{e_{i+1} − e_0}`（成分和零）とし、`Y`、`z` を単位ベクトルで具体的に取って、
標準テンソル `min(K,n)·min(P,l)` 本が張る空間に入ることを示す。第8.58節の下界 `A(x,l;P,n)` の
第一・第二行がこの形で使える。等号（上界）と第二主張（`P>l, K>n` で (70) の下で `min(Pn,Kl)`）は未着手。
注意：ここは具体的な一点での下界である。第8.58節以降の二組を同時に動かす議論に使うには、
その配置の列行列を多項式で書き、成果3の `genericRankGE_of_point` に渡す必要がある。

## 成果5：第6.12節の分解定理と次数評価（Factorization.lean、LeadingDegree.lean、第3区切り）
```lean
theorem kernel_eval_iff_factor (M : Matrix (Fin ℓ) (Fin ℓ) K[X]) (t : ι → K) (ht : Function.Injective t) (c : K)
    (hc : c ≠ 0) (hdet : M.det = C c * ∏ i, (X - C (t i))) (ζ : ι → Fin ℓ → K)
    (hζ : ∀ i, ζ i ᵥ* (M.map (eval (t i))) = 0)
    (hker : ∀ i (x : Fin ℓ → K), x ᵥ* (M.map (eval (t i))) = 0 → ∃ a : K, x = a • ζ i) (f : Fin ℓ → K[X]) :
    (∀ i, ζ i ⬝ᵥ (fun k => (f k).eval (t i)) = 0) ↔ ∃ g : Fin ℓ → K[X], f = M *ᵥ g
def monomialMatrix (π : Equiv.Perm n) (β : n → K) : Matrix n n K := Matrix.of fun i j => if i = π j then β j else 0
def stripMatrix (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) : Matrix n n K[X] :=
  1 + (monomialMatrix π β).map C * diagonal (fun j => (X : K[X]) ^ e j)
theorem coeff_eq_zero_of_strip (π) (β) (hβ : ∀ j, β j ≠ 0) (e) (he : ∀ j, 1 ≤ e j) (g : n → K[X]) (N : ℕ)
    (hf : ∀ i m, N ≤ m → ((stripMatrix π β e *ᵥ g) i).coeff m = 0) :
    ∀ j m, N ≤ m + e j → (g j).coeff m = 0
theorem eq_zero_of_strip_short … (hN : ∀ j, N ≤ e j) … : g = 0
```
第6.12節の「余因子行列を掛けると各根で消え、各成分が det M で割り切れる」と
「各列の最高次係数は独立だから deg g_U < N−q, deg g_W < N−q−1、幅 q 以下なら全係数が零」。
左核が一次元であること（論文では単根から導く）は仮定 `hker` として受け取る。

## 成果6：区間の帰納法（Strip.lean、第3区切り）
`J(T) = I + S diag(T^q I_{ℓ−v}, T^{q+1} I_v)`（`S` は非零倍を伴い添字を `v` だけ巡回、`Jmat ℓ v q hv β`）、
`p = qℓ + v`、区間 `m` は第 `⌊mp/ℓ⌋` 列の第 `mp mod ℓ` 行から始まる。
```lean
theorem interval_A … (h : IntervalEq ℓ v q hv β G Y (q + 1)) (_hov : o + v ≤ ℓ) (hY0 : ∀ i, (i : ℕ) < o → Y 0 i = 0) :
    (∀ t, 0 < t → t < q → Y t = 0) ∧ (∀ i : Fin ℓ, (i : ℕ) < o + v → Y q i = 0) ∧ (Y q = 0 → Y 0 = 0)
theorem interval_B … (h : IntervalEq ℓ v q hv β G Y (q + 2)) (hov : ℓ < o + v) (ho : o ≤ ℓ) (hY0 …) :
    (∀ t, 2 ≤ t → t ≤ q → Y t = 0) ∧ (∀ i : Fin ℓ, (i : ℕ) < o + v - ℓ → Y (q + 1) i = 0) ∧
    (Y (q + 1) = 0 → Y 0 = 0 ∧ Y 1 = 0)
theorem strip_zero (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K) (hβ : ∀ j, β j ≠ 0) (X : ℕ → Fin ℓ → K) (nI : ℕ)
    (hcond : ∀ m, m < nI → StripCond ℓ v q hv β X m)
    (hout : ∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) : ∀ c, X c = 0
theorem strip_zero_of_eval … (hdet : (Jmat ℓ v q hv β).det = C c * ∏ i, (X - C (t i))) (ζ) (hζ) (hker) (X) (nI)
    (hcheck : ∀ m, m < nI → ∀ i, ζ i ⬝ᵥ (fun k => (Fpoly X (startCol ℓ (q * ℓ + v) m)
      (width ℓ v q (startRow ℓ (q * ℓ + v) m)) k).eval (t i)) = 0)
    (hout …) : ∀ c, X c = 0
```
`interval_A` は第8.27節の (一)(二)（`s = ℓ − o ≥ v`、`s = v` なら区間全体が零）、`interval_B` は (三)（`0 < s < v`）、
`interval_zero` は `v = 0`。`strip_zero` は「完全な列末で終わるごとに逆向きにたどれば全て零」で、
覆われないマスの座標が零なら全ての列が零、すなわち区間の検査は独立で、解の次元は `Kℓ − nI·p` 以下。
`q ≥ 2` で証明している（第8.38節の `q = 2` を含む）。第8.26節で区間を `p` マスずつ全て使う場合（`K = k+1`、階数 `pn`）に当たる。

## 成果7：根の選択と第6.12〜6.13節の階数の主張（Orbit.lean、StripDet.lean、GoodBeta.lean、第4区切り）
```lean
theorem vecMul_strip_eq_zero_iff (π) (β) (e) (t : K) (x : n → K) :
    x ᵥ* (stripMatrix π β e).map (eval t) = 0 ↔ ∀ i, x i = (-(β i) * t ^ e i) * x (π i)
theorem det_strip_ne_zero (π) (β) (e) (he : ∀ j, 1 ≤ e j) : (stripMatrix π β e).det ≠ 0
theorem natDegree_det_strip_le (π) (β) (e) : (stripMatrix π β e).det.natDegree ≤ ∑ j, e j
theorem exists_good_beta (π : Equiv.Perm n) (e : n → ℕ) (he : ∀ j, 1 ≤ e j) :
    ∃ β : n → ℂ, (∀ j, β j ≠ 0) ∧ ∃ U : Finset ℂ, U.card = ∑ j, e j ∧
      ∃ c : ℂ, c ≠ 0 ∧ (stripMatrix π β e).det = C c * ∏ u : U, (X - C (u : ℂ)) ∧
      ∃ ζ : U → n → ℂ, (∀ u : U, ζ u ᵥ* (stripMatrix π β e).map (eval (u : ℂ)) = 0) ∧
        (∀ (u : U) (x : n → ℂ), x ᵥ* (stripMatrix π β e).map (eval (u : ℂ)) = 0 → ∃ a : ℂ, x = a • ζ u)
theorem strip_rank_complex (hv : v < ℓ) (hq : 2 ≤ q) :
    ∃ β : Fin ℓ → ℂ, (∀ j, β j ≠ 0) ∧ ∃ U : Finset ℂ, U.card = q * ℓ + v ∧
      ∃ ζ : U → Fin ℓ → ℂ, ∀ (X : ℕ → Fin ℓ → ℂ) (nI : ℕ),
        (∀ m, m < nI → ∀ u : U, ζ u ⬝ᵥ (fun k => (Fpoly X (startCol ℓ (q * ℓ + v) m)
          (width ℓ v q (startRow ℓ (q * ℓ + v) m)) k).eval (u : ℂ)) = 0) →
        (∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) → ∀ c, X c = 0
```
左核の方程式は置換 `π` の軌道に沿う漸化式 `x_i = c_i x_{π i}` になる（Orbit.lean で一般に処理）。
各軌道の代表点にだけ重み `λ_O = (2^{idx O})^{h_O}` を置き、根を `2^{-idx O} ζ^k`（`ζ` は 1 の原始 `h_O` 乗根）と
具体的に与えた。軌道ごとに根の絶対値が異なるので根は重ならず、各根で左核は一次元。行列式の次数
`≤ Σ e_j` と根の個数 `Σ_O h_O = Σ e_j` から `det J = c ∏ (T − t)`。論文が使う「巡回成分ごとの行列式
`1+βT^h`」の分解は経由しない。`strip_rank_complex` は第6.12〜6.13節（第8.26〜8.27節で再利用）の
「区間の検査は独立」という階数の主張を、条件なしに複素数上で与える（区間を `p` マスずつ全て使う場合）。

## 成果8：補間の基底 `P_s` と係数抽出の恒等式（ShiftBasis.lean、第5区切り）
`H` を次数 `p` のモニック多項式（第8.28節では `H_0 = ∏_h (T − t_h)`）、`P_s` を `H / T^{p−s}` の多項式部分とする。
```lean
def Pb (H : K[X]) (p s : ℕ) : K[X] := ∑ i ∈ range (s + 1), C (H.coeff (p - s + i)) * X ^ i
theorem Pb_top (hdeg : H.natDegree = p) : Pb H p p = H
theorem X_mul_Pb (hs : s < p) : X * Pb H p s = Pb H p (s + 1) - C (H.coeff (p - s - 1))
theorem X_pow_mul_Pb : ∀ l, s + l ≤ p → ∃ R, X ^ l * Pb H p s = Pb H p (s + l) + R ∧ (R = 0 ∨ R.natDegree < l)
theorem expand_Pb (hH : H.Monic) (hdeg) : ∀ m, m ≤ p → ∀ f, (f = 0 ∨ f.natDegree < m) →
    ∃ c : ℕ → K, f = ∑ b ∈ range m, c b • Pb H p b ∧ ∀ b, m ≤ b → c b = 0
theorem Pb_coord_unique (hH) (hdeg) : ∀ m, m ≤ p → ∀ d : ℕ → K, ∑ b ∈ range m, d b • Pb H p b = 0 → ∀ b, b < m → d b = 0
theorem coeff_extraction (hH) (hdeg) (s l a : ℕ) (hs : s < p) (hla : l ≤ a) (ha : a < p) :
    ∃ c : ℕ → K, (X ^ l * Pb H p s) %ₘ H = ∑ b ∈ range p, c b • Pb H p b ∧ c a = if s + l = a then 1 else 0
```
`coeff_extraction` と `Pb_coord_unique` を合わせたものが、論文の恒等式
`Σ_h w_{a,h} t_h^l P_s(t_h) = 1_{s+l=a}`（`0 ≤ l ≤ a`、`w_a` は補間多項式の `P_a` 係数を読む形式）である
（評価値の補間多項式は `H_0` を法とした剰余に等しい）。第6.15節、第8.28節、第8.40節、第8.60節で使われる。

## 成果9：係数抽出の形式 `w_a` と第8.28節の恒等式（Interp828.lean、第6区切り）
```lean
def H0 (t : Fin p → F) : F[X] := nodal univ t                      -- ∏_h (T - t_h)
def coord (a : ℕ) (g : F[X]) : F                                    -- g mod H_0 の P_a 係数
def wForm (a : ℕ) (h : Fin p) : F := coord t a (Lagrange.basis univ t h)
theorem interpolate_eq_mod (ht : Function.Injective t) (f : F[X]) :
    interpolate univ t (fun h => f.eval (t h)) = f %ₘ H0 t
theorem wForm_identity (ht : Function.Injective t) (s l a : ℕ) (hs : s < p) (hla : l ≤ a) (ha : a < p) :
    ∑ h, wForm t a h * (t h ^ l * (Pb (H0 t) p s).eval (t h)) = if s + l = a then 1 else 0
```
論文の恒等式 `Σ_h w_{a,h} t_h^l P_s(t_h) = 1_{s+l=a}` を評価の形でそのまま与える。`w_a` は値の列から
補間多項式の `P_a` 係数を読む線形形式（`coord_sum` で線形性）。

## 成果10：差商の第二因子、繰り越し版の区間定理、次元の二原理（DivDiff828.lean、StripCarry.lean、SpanLimit.lean、第7区切り）
```lean
def divDiff (u : ℕ) (x y : F) : F := if x = y then u * y^(u-1) else (x^u - y^u)/(x - y)
theorem divDiff_eq_geom : divDiff u x y = ∑ l ∈ range u, x^l * y^(u-1-l)
def Yat (c : ℕ → M) (x : F) : M := ∑ s ∈ range p, (Pb (H0 t) p s).eval x • c s
theorem second_factor (ht : Injective t) (c : ℕ → M) (u a) (hu : u ≤ a+1) (ha : a < p) (x : F) :
    ∑ j, wForm t a j • (divDiff u (t j) x • Yvec t c j) = ∑ l ∈ range u, x^(u-1-l) • c (a-l)
def penultCol (ℓ v q m) := startCol ℓ (qℓ+v) m + width ℓ v q (startRow ℓ (qℓ+v) m) - 2
theorem strip_penult : (∀ m' ≤ m, StripCond … m') → X (penultCol ℓ v q m) = 0
theorem strip_zero_carry_of_eval … (hcheck : ∀ m < nI, (∀ m' < m, X (penultCol ℓ v q m') = 0) →
    ∀ i, ζ i ⬝ᵥ F_m(t i) = 0) (hout : …) : ∀ c, X c = 0
theorem exists_finrank_span_ge_of_limit (V V' : κ → ι → F[X]) (e) (hV : V k i = X^(e k) * V' k i) (S) :
    ∃ ε ∉ S, ε ≠ 0 ∧ finrank (span {V'(0)}) ≤ finrank (span {V(ε)})
theorem le_finrank_span_of_annihilator (S : Set (ι → F)) (C : Finset ι)
    (h : ∀ x, (∀ i ∉ C, x i = 0) → (∀ s ∈ S, x ⬝ᵥ s = 0) → x = 0) : C.card ≤ finrank (span S)
```
第8.28節の第二因子 `Σ_{l<u} t_h^{u-1-l} c_{a-l}` を、追加点を含む任意の評価点で示した（`M` は任意の加群）。
差商区間の極限の検査に前区間の「末尾の一つ前の係数」が一項余る点は、第8.27節の「その係数は零」を
帰納で回す繰り越し版で処理する。最後の二つは、η の極限から戻す操作と、第8.27節末の解空間の次元の数え方を
一般の形にしたもの。

## 成果11：補題8.5 第二主張の P ≥ 2l の場合（Combin85.lean、Large85A.lean、Large85B.lean、Lemma85Large.lean、第8区切り）
```lean
theorem lemma85_large {p P K l d : ℕ} (hp : p ≤ P) (hdp : d + 1 ≤ p) (hl : 0 < l)
    (h2l : 2 * l ≤ P) (h70 : min K ((P * (d + 1) + l - 1) / l) + 2 ≤ p) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      min (P * (d + 1)) (K * l) ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W))
```
第24版第8.38節（P ≥ 2l）の主張の下界を、仮定を弱めた形で示した。`(P*(d+1)+l-1)/l` は `⌈Pn/l⌉`。
論文の (70) は `p ≥ min(K,⌈Pn/l⌉) + 3`、ここでは `+ 2` で足りる。`P > l, K > n` や追加点が
高々一つという制限も要らない（`P ≤ l` や `K ≤ n` でも結論は成り立つ）。上界 `min(Pn,Kl)` は列の本数と
空間の次元から明らか。

構成（論文の連なりの並べ替えの代わりに列番号順の指数を使う）：
- 傾きは第8.26節の `J(T)` の行列式の根（`exists_good_beta`）、第三ベクトルはその左核。
- 区間の数 `nI = min(n, ⌈Kl/P⌉)`。最後の区間を通常区間とし、理想多項式の `P_s` 基底での係数を指数
  `0..w₀-1` に置く（`w₀ = min(w_L, K - sc_L)`）。指数 `w₀` は空け、差商区間の列 `col` に指数 `w₀+1+col`。
  列の途中の切れ目では前後の区間が同じ指数を共有する。
- 列 `col` の係数に `η^{ddPow col}`（列頭で始まる差商区間の数に応じて減る冪）を掛ける。
- `η` で割った極限の検査は理想の検査に前区間の末尾の一つ前の列の一項を足したもので、繰り越し版の
  区間定理（成果10）で全列が零になる。消滅形式の原理で `η = 0` の次元が `min(Kl, nI·P)` 以上、
  極限の原理で `η ≠ 0` でも同じ。その `η` での列は第二因子の恒等式により全て (69) の族に入る（`large_core`）。

## 成果12：P < 2l の核心、η = 0 の連立系 (72) の次元（Annihilator.lean、Local72.lean、Sys72.lean、Count72.lean、Main72.lean、第9区切り）
```lean
theorem finrank_span_add_finrank_ann (S : Set (ι → F)) :
    finrank F (span F S) + finrank F (ann S) = Fintype.card ι
theorem count72 (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0)
    (γ : Fin v → Fin (k + 1)) (κ : ℕ → Fin v → ℂ) (hκ : ∀ j t, κ j t ≠ 0)
    (S : ℕ) (b u : ℕ → ℕ) (hu0 : u 0 = 0) (hus : ∀ j, u (j + 1) = (u j + w) % v)
    (hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0) :
    finrank ℂ (Sol72 S (Arow hw α αs) (Orow hw γ κ) b) ≤ u S + (k * v + w) - (b S + 1) * v
```
第8.41〜8.43節の (72)（`N Z_1 = 0`、`N D₀^i Z_j = 0`、`N Z_{j+1} = C₀ D₀^{b_j} Z_j`、`C₀ D₀^{b_s} Z_s = 0`）を、
`ℂ^P = V^{k+1} ⊕ ℂ^w` の指標 `Idx = (Fin (k+1) × Fin v) ⊕ Fin w` で書き、η = 0 の出力 `C₀` を「座標 `c` の成分 `γ c` を
`c + w (mod v)` に非零倍で送る写像」として一般化した。解空間の次元は `u_S + l − (b_S + 1)v`（自然数の引き算、
`l = kv + w`）以下。論文の `(u + l − (r+1)v)_+ = (sl − nv)_+ = (Kl − Pn)_+` に当たる。

証明は座標ごとの Vandermonde 系（節点は `α_0..α_k` と末尾座標では `α_*`）に分ける：前向きに区間 `j` の入力が先頭 `u_j` 座標に
限られること、後ろ向きに最後の区間が零なら全区間が零になることを示し、最後の区間の空間の次元を座標ごとに数えた。
`k ≥ 1` は不要だった。

## 成果13：η の半連続性・基底の取り替え・固有基底（Eta72.lean、Basis72.lean、Conc72.lean、Eigen72.lean、EigenConc72.lean、第10区切り）
```lean
theorem finrank_sol72_smul (A Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ) (ε : ℂ) (hε : ε ≠ 0) :
    finrank ℂ (Sol72 S A (fun j t a => ε * Out j t a) b) = finrank ℂ (Sol72 S A Out b)
theorem finrank_sol72_semicont (B : ℕ) (A : ℕ → Fin v → ι → ℂ) (OutP : ℕ → Fin v → ι → ℂ[X])
    (b : ℕ → ℕ) (hB : ∀ j : Fin (S + 1), b j ≤ B) (T : Finset ℂ) :
    ∃ ε, ε ∉ T ∧ ε ≠ 0 ∧ finrank ℂ (Sol72 S A (fun j t a => (OutP j t a).eval ε) b) ≤
        finrank ℂ (Sol72 S A (fun j t a => (OutP j t a).eval 0) b)
theorem finrank_sol72_mulRows (M : Matrix ι ι ℂ) (hM : IsUnit M.det) (A Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ) :
    finrank ℂ (Sol72 S (mulRows M A) (mulRows M Out) b) = finrank ℂ (Sol72 S A Out b)
theorem TE_eq (hP : PathCond sc Δ) (η : ℂ) : Tm sc Δ η * Em sc Δ η = Em sc Δ η * diagonal Δ
theorem det_Em (hP : PathCond sc Δ) (η : ℂ) : (Em sc Δ η).det = 1
theorem eigen72_bound (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0)
    (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ) (hP : PathCond (scI hw γ) Δ)
    (S : ℕ) (b u : ℕ → ℕ) (hu0 : u 0 = 0) (hus : ∀ j, u (j + 1) = (u j + w) % v)
    (hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0) (T' : Finset ℂ) :
    ∃ η, η ∉ T' ∧ η ≠ 0 ∧
      finrank ℂ (Sol72 S (fun i c a => Ne hw γ Δ η c a * nd α αs a ^ i)
        (fun j c a => Ne hw γ Δ η c a * Δ a * nd α αs a ^ b j) b) ≤ u S + (k * v + w) - (b S + 1) * v
```
第8.41節の実際の行列 `T = Δ + η⁻¹B`（辺 `c → c+w` の色 `γ c` の成分で `e_{(γc,c)} ↦ η⁻¹ e_{(γc,c+w)}`）で、
(72) の解空間の次元を成果12の評価以下に抑えた（有限個を除く η ≠ 0）。手順は論文どおり
`Z_j = η^{1-j} Z̃_j`（`finrank_sol72_smul`）、`η N T D₀^b → C₀`（多項式の行と `finrank_sol72_semicont`）。
さらに道の条件（同じ色の辺は三本続かない、道の上の対角成分は相異なる）の下で、固有ベクトル
`f_a = e_a + c₁ e_{sc a} + c₂ e_{sc² a}` を並べた行列 `E` が `T E = E Δ`、`det E = 1` を満たすことを示し、
`E` で係数を取り替えて `D₀` と `T` を同時に対角化した系（`N_e = N E`）でも同じ評価が成り立つ（`eigen72_bound`）。
`E` は成分ごとに閉じるので `D₀` と可換。`det E = 1` はブロック三角（残り段数で分割）で示した。

## 成果14：P < 2l の場合の列族の構成（Coloring72.lean、SmallB.lean、SmallPos.lean、SmallA.lean、SmallC.lean、SmallD.lean、SmallCore.lean、第11区切り）
```lean
theorem pathCond_scI (hk : 1 ≤ k) (hw : w < v) (hw0 : 0 < w) (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    PathCond (scI hw (gamC hk hw)) (DeltaC hk hw ω)
theorem small_core (hK : K = startP b S + b S + 2) (hKp : K + 3 ≤ p)
    (hbpos : ∀ j, j < S → 1 ≤ b j)
    (ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S))
    (hθ : ∀ h, θ h ^ 3 = 1) (hlam : ∀ h, lam h ≠ 0) (Ne : Fin v → Fin P → ℂ)
    (hζU : ∀ m c, ∑ h, Ne c h * ζ h m = 0)
    (hζli : ∀ y : Fin l → ℂ, (∀ h, ∑ m, ζ h m * y m = 0) → y = 0) (B0 : ℕ)
    (hB0 : finrank ℂ (Sol72 S (fun i c h => Ne c h * lam h ^ i)
      (fun j c h => Ne c h * θ h * lam h ^ b j) b) ≤ B0) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = cntP b S (Qm b S o) ∧
      K * l - B0 ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W))
```
第8.40節の構成をそのまま形式化した。傾き `s_h = τ_h − ε/(3λ_h) + ε² h`（`τ = θ²`、`θ³ = 1`）、速度 `s_h⁴ − s_h`、
係数は指数 `o + 2 + q`（位置 `q ≤ K − o`）に `ε^{E(q)} e_q`、通常多項式は `Σ_{ρ<o} x^ρ e_{K−o+ρ}`
（`b_s > 0` または区間が一つなら `o = 2`、`b_s = 0` なら `o = 3`）。番号付きの位置の第二因子 (71) を `ε^{E(q−1)}` で割った
極限は `−τ²/λ e_q + τ² e_{q−1} + [q−1 は番号なし] τ e_{q−2}`（`FPp_eval0`）。基本点の積 `H_0` は `ε` の多項式を係数とする
多項式として扱い（`Hb`、`PbE_eval`）、通常列の係数は `ε` を決めた後で `ord_coeffs` から取る。
極限の消滅形式 `X` から評価ベクトル `x_q ∈ ker N_e` を作ると極限の関係を満たし（`limrel_of_ann`）、区間の初期ベクトル
`Z_i = x_{start i} + [i ≥ 1] θ x_{start i − 1}` は固有基底の (72) の解で、`Z = 0` なら `X = 0`（`zof_mem`、`zof_inj`）。
`b_s = 0` の場合は論文の「独立な二座標」の代わりに、通常多項式を二次にして同じ単射を得た。
辺の色分けは各軌道の代表元からの位置の偶奇、対角成分は同色の道での深さに応じた `ω^{0,1,2}`（`pathCond_scI`）。

## 成果15：補題8.5 第二主張の完成（Reindex72.lean、Arith85S.lean、Lemma85Small.lean、Lemma85.lean、第12区切り）
```lean
theorem lemma85_small {p P K l d : ℕ} (hp : p ≤ P) (hlP : l < P) (h2l : P < 2 * l)
    (hnK : d + 1 < K) (h70 : min K ((P * (d + 1) + l - 1) / l) + 3 ≤ p) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      min (P * (d + 1)) (K * l) ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W))
theorem lemma85_second {p P K l d : ℕ} (hp : p ≤ P) (hl : 0 < l) (hlP : l < P) (hnK : d + 1 < K)
    (h70 : min K ((P * (d + 1) + l - 1) / l) + 3 ≤ p) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      min (P * (d + 1)) (K * l) ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W))
```
**補題8.5 の第二主張（`P > l`、`K > n` で一般の階数が `min(Pn, Kl)`）の下界が、`P ≥ 2l` と `P < 2l` の両方で
Mathlib だけから証明された。** `P < 2l` の組み立て：`v = P − l`、`l = kv + w`、`K` を `min(K, ⌈Pn/l⌉)` に下げて
（`family69_pad` で戻す）、`s = K − n` 個の区間に長さ `b_j = ⌊(j+1)l/v⌋ − ⌊jl/v⌋`、`b_S = d − ⌊Sl/v⌋` を与え
（`bseq_lt` で `b_j = k + [u_j + w ≥ v]`）、`B₀ = u_S + l − (b_S+1)v = Kl − Pn`（`B0_eq`）。固有基底の (72) の評価
（`w > 0` は成果13の `eigen72_bound`、`w = 0` は `w0_bound`：第一成分に `ω` を掛ける対角の `T`）を `Idx ≃ Fin P` で付け替え
（`finrank_sol72_reindex`、`eigen_fin`）、`ker N_e` の `l` 個の独立なベクトルを第三ベクトルにして（`exists_zeta`）
成果14の `small_core` を適用した。

## 成果16：接空間の極限原理と補題7.33 の極限形（TangentLimit.lean、Lemma733.lean、第13区切り）
```lean
def ComplexSpanD (a b c r : ℕ) : Prop   -- U2 の ComplexSpan と同じ定義（Terracini：r 点の接空間が ℂ^{abc} を張る）
theorem complexSpan_of_tanP ... (hV : ∀ k ijk, tanP blk nxt s Vx y z N (U k) (Vv k) (W k) ijk = X ^ e k * V' k ijk)
    (hspan : span ℂ (Set.range fun k => fun ijk => (V' k ijk).eval 0) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι)
theorem lemma733_limit (hN : 2 ≤ N) ... (t1 γ1) (t2 β2) (t3 u3) (wm4, WmOK) (wm5, WmOK, lam5 γ5 β5, RelOK)
    (hspan : span ℂ (Set.range (Sum.elim 〈S1 の列〉 (Sum.elim 〈S2〉 (Sum.elim 〈T3〉 (Sum.elim 〈差商の対 pair0〉 〈関係の余り −pair1〉))))) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι)
```
点 `x_t = e_{blk t} + ε^N (s_t e_{nxt(blk t)} + ε V_t)` を一変数多項式で動かし、接ベクトルの多項式結合が
`ε^{e_k} V'_k` の形になって `V'_k(0)` が全空間を張れば、ある ε で接空間が全空間を張る（`complexSpan_of_limit`、
成果10 の次元の下半連続性を使う）。第7.77節の五種の列（`S1`、`S2`、`T3`、同じ受け手に向かう二点の差商、
打ち消しの関係から一次上の項を取り出す列）がすべてこの形になることを示し（`tanP_pair`、`tanP_pairs`、`tanP_rel`）、
論文の補題7.33「成分ごとの張り ⇒ S_r」を、極限の像が張ることを仮定とする形で証明した。点の添字は一般の有限型
（`Fintype.equivFin` で `Fin r` に付け替え、`complexSpan_of_rangeI`）。ComplexSpan ⇒ GridSpan は U2 の `grid_of_complex`。

## 成果17：補題7.33 の商の形、組ごとの η 極限、第8.44節の原則（Lemma733Q.lean、GroupLimit.lean、Receiver.lean、第14区切り）
```lean
theorem lemma733_quot ... (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hYg : ∀ g y', (P g).mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hZg : ∀ g z', (Q g).mulVec z' = 0 → z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}))
    (hF : ∀ u, span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ s j ≠ s u)}) ⊔ span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤) ...
    (hspan : span ℂ (PiQ P Q '' (〈通常列〉 ∪ 〈関係の列 −Σ pair1〉)) = ⊤) : ComplexSpanD a b c (Fintype.card ι)
theorem group_limit ... (lc uo : ι → ℂ) (vv : ι → Fin a → ℂ) ...   -- s = lc + η uo、V = η vv
    (hspan0 : LinearMap.ker (PiQ P Q) ⊔ span ℂ (〈通常列〉 ∪ range (lim0 lc uo vv y z ∘ wm5)) = ⊤) : ComplexSpanD ...
theorem receiver_assembly ... (dst : ι → Fin a) (Wsp : ι → Submodule ℂ (ι → ℂ)) ...
    (hcomp : ∀ g, span ℂ ({tens (P g *ᵥ y α) (Q g *ᵥ z α) | 通常列 α → g} ∪
      {tens (P g *ᵥ jvec lc uo vsc y u w) (Q g *ᵥ z u) | dst u = g, w ∈ Wsp u}) = ⊤) : ComplexSpanD ...
```
- `lemma733_quot`：第三因子・第二因子を動かす列と差商の第一部分が、成分ごとの商写像 `P_g ⊗ Q_g` の核を含むこと
  （`ker_PiQ_le`：`Q_g` の右逆で核を `ker P_g ⊗ C + B ⊗ ker Q_g` に分解）を示し、論文どおり「商 `⊕_g V_g` を張れば `S_r`」の形にした。
- `group_limit`：第7.79節・第8.45節の組分け。傾き `lc_t + η uo_t`、速度 `η vv_t` で `η → 0` とすると、組をまたぐ差商は消え、
  同じ組の差商 `(vv_j − vv_u)/(uo_j − uo_u)` だけが残る（`lim0`）。組をまたぐ傾きの差の積 `D(η)`（`D(0) ≠ 0`）を掛けて
  多項式の極限原理に乗せた。
- `receiver_assembly`：第8.44節。列 `J_u(w)`（`w ∈ ker F_i`、(55) の列は数えない）は極限で成分 `dst u` だけに台をもち、
  その像は第8.37節の列族 (69) の元 `P_g(Σ_j w_j (vsc_j − vsc_u)/(uo_j − uo_u) y_j) ⊗ Q_g z_u` になる。
  従って **各受け手 `g` で、送られる (69) の列と通常列の像が `C^{K_g} ⊗ C^{ℓ_g}` を張れば `S_r`**。
  これで補題8.5（成果15、(69) の階数）を受け手ごとの計算に使う枠組みが、公式の `ComplexSpan` まで繋がった。

## 成果18：受け手の条件を点のデータだけで述べ、一般の点で同時に課す（ReceiverYZ.lean、GenericReceiver.lean、第15区切り）
```lean
theorem receiver_yz ... (hcomp : ∀ g, span ℂ ({y_t ⊗ γ | blk t = g} ∪ {β ⊗ z_t | blk t = g ∨ nxt (blk t) = g} ∪
    {y_α ⊗ z_α | 通常列 α → g} ∪ {jvec u w ⊗ z_u | dst u = g, w ∈ Wsp u}) = ⊤) : ComplexSpanD a b c (Fintype.card ι)
theorem receiver_generic ... (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ) ...
    (hWk : ∀ u, ∀ w ∈ Wsp u, ∃ cf, (∀ t, cf t ≠ 0 → blk t = nxt (blk u)) ∧ ∀ i, Σ_j C (w j) * yP j i = Σ_t cf t * yP t i)
    (hFpt : ∀ u, ∃ x, 〈F_i の全射〉 at x) (hcpt : ∀ g, ∃ x, span ℂ (recvSet ... at x ... g) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι)
```
- `receiver_yz`：商写像 `P_g, Q_g` を点の第二・第三ベクトルの張る空間による商として作り（`quotMat`）、受け手の条件を
  `C^b ⊗ C^c` の中の張りの条件に直した。`P_g, Q_g` の全射性・核の条件は自動的に満たされる。
- `receiver_generic`：論文の第8.44節「成分ごとに個別に実現した有限個の階数条件を同時に課せる」。点のデータを多変数多項式で
  与え（`ker F_i` の形は多項式の恒等式で課す）、各受け手・各 `F_i` の条件がそれぞれどこか一点で成り立てば、
  `exists_common_span_top`（非零小行列式の積）で共通の点がとれ、`S_r` が従う。
  **これで、受け手ごとに別々の特殊化（標準基底の選択など）で計算してよいという論文の手続きが Lean で使える。**

## 成果19：補題6.24（独立な代表元）（Rado.lean、第16区切り）
```lean
theorem rado_linear {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (U : ι → Submodule K V)
    (h : ∀ I : Finset ι, I.card ≤ finrank K ↥(I.sup U)) :
    ∃ w : ι → V, (∀ i, w i ∈ U i) ∧ LinearIndependent K w
```
論文の証明どおり個数の帰納法（等号の真部分集合があれば `U(I)` で割る、なければ一点の直線で割る）。
補助：`finrank_map_mkQ_add`（商の像の次元）、`li_sum_of_quot`（部分空間内の独立族と商で独立な族の和）。
第8.44節「独立な列を補う手順」、第8.48節、第8.59節（補題8.9）の数え上げで使う。

## 成果20：一組の階数の下界 A と、不足のある独立な代表（ABound.lean、Fill.lean、第17区切り）
```lean
def Abound (x l P n : ℕ) : ℕ :=
  if x = 0 ∨ l = 0 then 0 else if P ≤ l ∨ x ≤ n then min x n * min l P
  else min (P * n) (l * max n (min x (P - 3)))
theorem abound_realized {P x l d : ℕ} (hdP : d + 1 ≤ P) :
    ∃ s vv cc Y z W, Function.Injective s ∧ finrank ℂ W = d ∧
      Abound x l P (d + 1) ≤ finrank ℂ (span ℂ (family69 (le_refl P) s vv cc Y z W))
theorem li_pick ... (hu : ∀ α, u α ∈ span K (D α)) (hli : LinearIndependent K u) :
    ∃ d, (∀ α, d α ∈ D α) ∧ LinearIndependent K d                        -- 系6.27
theorem fill_slots (S : Submodule K V) (D : A → Set V) (hD : ∀ α, (D α).Nonempty) (e : ℕ)
    (hcond : ∀ I : Finset A, I.card ≤ finrank K ((I.sup fun α => span K (D α)).map S.mkQ) + e) :
    ∃ d, (∀ α, d α ∈ D α) ∧ Fintype.card A ≤ finrank K ((span K (Set.range d)).map S.mkQ) + e
```
- `abound_realized`：第8.58節の一組の下界 `A(x,l;P,n)`。補題8.5 の第一主張・第二主張と `C^K ⊂ C^x` への埋め込みから。
- `fill_slots`：補題8.9 の証明の核。補助空間 `K^e` との直積で補題6.24 を使い、系6.27 で候補集合そのものから選び、
  補助成分を捨てる（論文の「一時的に W−h 次元の補助空間を直和し…」）。

## 成果21：二組の下界（第二空間の直和分割）と、受け手の条件の商による表示（JBound.lean、ReceiverQuot.lean、第18区切り）
```lean
theorem jsplit_realized {P Q v w l d d' : ℕ} (hdP : d + 1 ≤ P) (hdQ : d' + 1 ≤ Q) :
    ∃ s1 v1 c1 (Y1 : Fin P → Fin (v + w) → ℂ) z1 W1 s2 v2 c2 (Y2 : Fin Q → Fin (v + w) → ℂ) z2 W2, ... ∧
      Abound v l P (d + 1) + Abound w l Q (d' + 1) ≤ finrank ℂ (span ℂ (family69 .. Y1 .. ∪ family69 .. Y2 ..))
theorem recv_of_quot ... (P : Matrix (Fin k) (Fin b) ℂ) (Q : Matrix (Fin l) (Fin c) ℂ) (hQ : surjective Q)
    (hPk : ker P ⊆ span {y_t : blk t = g}) (hQk : ker Q ⊆ span {z_t : blk t = g ∨ nxt (blk t) = g})
    (hspan : span ({P y_α ⊗ Q z_α} ∪ {P jvec ⊗ Q z_u}) = ⊤) : span ℂ (recvSet ... g) = ⊤
```
- `jsplit_realized`：第8.58節 `J(x,l)` の第三の場合 `A(v,l;P,n) + A(x−v,l;Q,n')`。第一組を前の座標、第二組を後の座標に置く
  （`rowMap`、`embL`、`embR`）。
- `recv_of_quot`：受け手の条件を商 `V_g = C^K ⊗ C^ℓ` での張りに直す（`ker_PQ_le`：一成分の核の分解）。
  これで受け手ごとの計算は論文どおり `V_g` の中の列族 (69) と通常列の階数の問題になった。

## 成果22：核のベクトルもパラメータに依存する版とクラメルの核ベクトル（GenericReceiver2.lean、第19区切り）
```lean
theorem cramer_kernel {R : Type*} [CommRing R] {n : ℕ} (C : Matrix (Fin n) (Fin (n + 1)) R) :
    C.mulVec (fun k => (-1) ^ (k : ℕ) * det (C.submatrix id k.succAbove)) = 0
theorem receiver_generic2 ... (wP cfP : (u : ι) → Fin (nw u) → ι → MvPolynomial σ ℂ)
    (hWb : ∀ u r j, wP u r j ≠ 0 → blk j = blk u) (hcf : ∀ u r t, cfP u r t ≠ 0 → blk t = nxt (blk u))
    (hWk : ∀ u r i, Σ_j wP u r j * yP j i = Σ_t cfP u r t * yP t i) ...
    (hcpt : ∀ g, ∃ x, span ℂ (recvSet ... (WspAt wP x) ... g) = ⊤) : ComplexSpanD a b c (Fintype.card ι)
```
`ker F_i = Ψ_i^{-1}(U_i ∩ U_{i+1})` は第二ベクトルに依存するので、係数ベクトル自身を多項式で与える版を用意した。
多項式の核ベクトルは余因子（`cramer_kernel`、行の重複した行列式の展開）で作れる。

## 成果23：交わりの基底によるパラメータ表示（IntBasis.lean、第20区切り）
```lean
abbrev Lab (i : Fin a) := Fin (d i) ⊕ Fin (d (prv i)) ⊕ Fin (f i)      -- 点のラベル：X_i, X_{prv i}, F_i
noncomputable def ibY (t : IBPt prv d f) : Fin b → MvPolynomial (IBVar prv d f b) ℂ :=
  fun m => ∑ k, Cm t.1 t.2 k * basisv t.1 k m                          -- y_t = Σ (C_i)_{t k} basis_k
theorem kernel_identity (hpn : ∀ i, prv (nxt i) = i) u r m :
    ∑ t, wv nxt u r t * ibY t m = ∑ t, cfv hpn u r t * ibY t m
theorem intbasis_generic ... (hFpt : ∀ u, ∃ x, 〈F_i の全射〉) (hcpt : ∀ g, ∃ x, span ℂ (recvSet ... g) = ⊤) :
    ComplexSpanD a b c (Fintype.card (IBPt prv d f))
```
第8.44節の部分空間 `U_i` と指定された交わり `U_i ∩ U_{nxt i}` を、交わりの基底 `X_{i,r}`、自由なベクトル `F_{i,s}`、
一般の係数行列 `C_i` の変数で多項式に表した。`ker F_i` の係数ベクトルは余因子 `det(C_{nxt i}) adj(C_i)` で書け、
核の恒等式は `adjugate_mul` から従う。これで「各受け手の条件を、それぞれ一点のパラメータで示せば `S_r`」が
具体的な変数の上で使える（第8.46〜8.47節の特殊化はこのパラメータの一点の選択になる）。

## 成果24：パラメータ表示の一点での評価（IntBasisPoint.lean、第21区切り）
```lean
theorem span_block_eq (x) (i) (hdet : (CmE x i).det ≠ 0) :
    span ℂ ((fun t => evV x (ibY t)) '' {t | t.1 = i}) = span ℂ (Set.range (basisE x i))
theorem hF_of_basis ... (hspan : span (basisE x i) ⊔ span (basisE x (nxt i)) = ⊤) : 〈F_i の全射〉 at x
theorem mem_WspAt (x) (nxt) (u) (hdi : (CmE x u.1).det ≠ 0) (hdn : (CmE x (nxt u.1)).det ≠ 0)
    (hli : LinearIndependent ℂ (basisE x u.1)) (w) (hw0 : ∀ t, t.1 ≠ u.1 → w t = 0)
    (hX : Σ_t w t • y_t(x) ∈ span ℂ (range fun r => basisE x u.1 (Sum.inl r))) :
    w ∈ WspAt (wv nxt) x u
```
係数行列が正則な点では、`J` の列に使える係数は「番号 `i` に台をもち、第二ベクトルの結合が交わり
`span X_i = U_i ∩ U_{nxt i}` に入る係数」全てである（`mem_WspAt`、余因子と `mul_adjugate` による）。
受け手ごとの特殊化では、この条件だけを確かめればよい。

## 成果25：組の行列と、第三因子も自由にした具体的な受け手の条件（GroupMatrix.lean、IntBasisZ.lean、第22区切り）
```lean
theorem group_matrix (Bw : Matrix (Fin d) (Fin (d + e)) ℂ) (hsurj : Surjective Bw.mulVec)
    (hker : finrank (ker Bw) = e) :
    ∃ G, G.det ≠ 0 ∧ ∀ r k, (Bw * G) r (Fin.natAdd d k) = 0
theorem intbasis_concrete (hN : 2 ≤ N) (hc : 0 < c) (hpn : ∀ i, prv (nxt i) = i) (lc uo vsc dst)
    (hdist) (hdst) (t3i g3)
    (hFc : ∀ u, ∃ X F C, det C_{u.1} ≠ 0 ∧ det C_{nxt u.1} ≠ 0 ∧
      span (基底 u.1) ⊔ span (基底 nxt u.1) = ⊤)
    (hcc : ∀ g, ∃ X F C z, (∀ u, dst u = g → det ≠ 0 ∧ det ≠ 0 ∧ 基底 u.1 が一次独立) ∧
      span (recvSet … (yC X F C) z (fun u => WspC (yC X F C) (X u.1) u.1) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (card 点)
```
変数に第三ベクトルの成分を加え（`ZVar`）、受け手の条件を多項式を使わない具体的な条件に書き換えた。
受け手ごとに交わりの基底 `X`、自由なベクトル `F`、係数行列 `C`、第三ベクトル `z` を別々に選んでよく、
`J` の列の係数は「番号 `u.1` に台をもち、第二ベクトルの結合が `span X_{u.1}` に入る係数」全体（`WspC`）を使える。
`group_matrix` は、組の点の係数行列の組の部分を正則に取りつつ、補題8.5 の係数の空間をこの条件に収める道具である。

## 成果26：受け手の条件を第二ベクトルそのもので述べる（IntBasisVec.lean、第23区切り）
```lean
def BlockOK (y : 点 → ℂ^b) (X : (i : Fin a) → Fin (d i) → ℂ^b) : Prop :=
  ∀ i, LinearIndependent ℂ (y|番号 i) ∧ LinearIndependent ℂ (Sum.elim (X i) (X (prv i))) ∧
    (∀ r, X i r ∈ U_i) ∧ (∀ r, X (prv i) r ∈ U_i)          -- U_i = span (y|番号 i)
theorem intbasis_vectors (hN : 2 ≤ N) (hc : 0 < c) (hpn) (lc uo vsc dst) (hdist) (hdst) (t3i g3)
    (hFv : ∀ u, ∃ y X, BlockOK y X ∧ U_{u.1} ⊔ U_{nxt u.1} = ⊤)
    (hcv : ∀ g, ∃ y X z, BlockOK y X ∧
      span (recvSet Sigma.fst nxt lc uo vsc dst y z (fun u => WspC y (X u.1) u.1) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (card 点)
```
自由なベクトル `F_i` は `U_i` での基底の延長（`block_basis`、`extend_li`）、係数行列 `C_i` は `y_t` の座標として作れ、
`y_t` が独立なので正則（`concrete_of_vectors`）。これで受け手ごとの条件は、第二ベクトル `y`、第三ベクトル `z`、
交わりの基底 `X`（各番号で独立かつ `U_i` に入る）の選び方だけの問題になった。

## 成果27：補題8.5 の列族を受け手の商に埋め込む（GroupEmbed.lean、第24区切り）
```lean
theorem group_embed (hp : p ≤ Pn) … (e : Fin Pn → ι) (he : Injective e) (s vv cc Y ζ W)
    (hlc : ∀ h h', lc (e h) = lc (e h')) (hs : ∀ h, uo (e h) = s h) (hv : ∀ h, vsc (e h) = vv h)
    (hY : ∀ h, P *ᵥ y (e h) = Y h) (hz : ∀ h, Q *ᵥ z (e h) = ζ h) (hd : ∀ h, dst (e h) = g)
    (ht3 : ∀ h, ∃ k', g3 k' = g ∧ t3i k' = e h) (hW : ∀ w0 ∈ W, ∀ h, wext hp e w0 ∈ Wsp (e h)) :
    span (family69 hp s vv cc Y ζ W) ≤ span (受け手 g の商での通常列 ∪ J の列)
theorem group_lower … (hm : m ≤ finrank (span (family69 …))) : m ≤ finrank (span (受け手の列))
```
同じ番号・同じ `lc` の組を補題8.5 のデータに合わせて置けば、(69) の列族は受け手の商の列で張れる。
`J` の列には対角項がないが、差は通常列 `Y_h ⊗ ζ_h` の倍なので吸収される（`P_jvec_group`）。

## 成果28：係数を番号全体に延ばした埋め込みと、補充で全体に達する条件（GroupEmbed2.lean、第25区切り）
```lean
theorem jvec_congr (h : ∀ t, lc t = lc u → w t = w' t) : jvec lc uo vsc y u w = jvec lc uo vsc y u w'
theorem group_embed' … (hW : ∀ w0 ∈ W, ∀ h, ∃ w ∈ Wsp (e h), ∀ t, lc t = lc (e h) → w t = wext hp e w0 t) :
    span (family69 hp s vv cc Y ζ W) ≤ span (受け手 g の商での列)
theorem fill_top (S0 : Submodule ℂ E) (D : A → Set E) (hD : ∀ α, (D α).Nonempty) (e : ℕ)
    (hcond : ∀ I, I.card ≤ finrank ((⨆ α ∈ I, span (D α)).map S0.mkQ) + e)
    (htot : finrank E + e ≤ finrank S0 + card A) :
    ∃ dd, (∀ α, dd α ∈ D α) ∧ S0 ⊔ span (range dd) = ⊤
```
第8.45節の核 `(T_A w, T_B w, 0)` のように、係数が同じ番号の別の組（`lc` が違う点）に値をもってもよい。
`fill_top` は補題8.9 の証明の最後の段（補助空間を足して補題6.24 で代表を取る）を、全体を張る形で述べたもの。

## 成果29：(69) の列族の行列表示・切り詰め・多項式化（Fam85.lean、Fam85P.lean、第26区切り）
```lean
theorem span_famCols … : span (range (famCols hp s vv Y z Wb)) = span (family69 hp s vv cc Y z (span (range Wb)))
theorem rank_famMat … : (famMat hp s vv Y z Wb).rank = finrank (span (family69 hp s vv cc Y z (span (range Wb))))
theorem famMat_trunc … : famMat (Y, z を初めの x, m 座標に切り詰め) = (famMat …).submatrix (castLE × castLE) id
theorem eval_famColsP … (hs : 傾きが相異なる) :
    eval x (famColsP … col ab) = colScale s col * famCols … col ab.1 ab.2
theorem exists_eval_ne_zero_finset, minor_of_genericRankGE
```
対角の値は張る空間を変えず、補充方向・追加点の直線で割ることは座標の切り詰め（行の部分行列）になる。
分母を払った多項式の列は、傾きが相異なる点でもとの列の非零倍。**未完**：二つの組について切り詰めた階数の条件を
一般の点で同時に課す定理 `fam_generic_two`（第8.58〜8.59節の `J(x,l)`、`J(x,l-1)`、`J(x,l-2)` 用）は設計のみで、
作業メモに記した。

## U2 の残余との関係（逆算）
- 残余 `secondPort1113 (after1326 S)`（S = trim1112 (tail1098 bounds1086 region1086 further1094)）のうち
  b≥25000 の無限域は a=5〜8 の高欠損中央域（第6段 README）で、論文では第8章補遺〜補遺九・定理X.2 による。
- それらの証明は、最終的に補題8.5（一成分の階数）と補題8.7（二つの行き先への分割）に帰着する。
  補題8.7 の証明も補題8.5 を各所で呼ぶ（V24 の該当行 4772, 4785, 4974, 5127, 5193）。
- 補題8.5 の証明（第8.37〜8.43節）は ①射影前の次元計算、②差商区間と補間（第8.38節）、
  ③傾きを三乗根に近づける ε 退化（第8.40節）、④巡回行列と η 退化（第8.41節）、
  ⑤区間ごとの入出力（第8.42節）、⑥消滅空間の次元（第8.43節）から成る。
  今回、③④の「極限から戻す」部分の一般枠組みと、⑤の線形代数の核心部分を Lean 化した。

## 未解決（正確に）
1. 補題8.5 は第二主張（下界）まで完成（成果11・15）。第一主張の下界は成果4（一点）。上界（`min(Pn, Kl)` を超えないこと）は
   次元の数え上げで自明。なお (70) は論文どおり `min(K, ⌈Pn/l⌉) + 3 ≤ p` を仮定している（P ≥ 2l では +2 で足りる）。
2. 受け手ごとの張り。第13〜24区切りで、`S_r`（`ComplexSpanD`）は次の二つの**具体的な線形代数の条件**から従うところまで示した
   （`intbasis_vectors`、成果26）：
   * 各点 `u`：各番号の第二ベクトルが独立で交わりの基底 `X` を含み（`BlockOK`）、`U_{u.1} + U_{nxt u.1} = ℂ^b`。
   * 各受け手 `g`：同じ条件の `y, X` と第三ベクトル `z` で、受け手の集合（`recvSet`、`J` の係数は結合が `span X_{u.1}` に入る係数全体）が全体を張る。
   受け手ごとに `y, z, X` を別々に選んでよい。受け手の商（`recv_of_quot`）では、一つの組の補題8.5 の列族がそのまま入る
   （`group_embed`、成果27）。**残っているのは、受け手 `g` で二つの送り手の組（第8.46〜8.47節）と残りの通常列を同時に置き、
   補題8.9 の (84)（`J`・`H` の下界と補題6.24 による補充、成果19〜21 の `Abound`・`jsplit_realized`・`fill_slots`）で
   全体を張ることを示す部分**、およびその前提を与える補題8.10・8.11 と定理X.2（第24版補遺）。
3. 第8.36〜8.70節の整数範囲の分割と、付録 T・U・V の整数検査（論文自身で a=25〜163 だけで約6.9億点）を、
   単調性・周期性による一括証明に置き換えること。
4. 上を GridSpan の形に直し、JoinedClaudeD の上で範囲から外して `secondPort1113 (after1326 S)` を縮めること。
   U2 の olean 環境（第1段 ENVIRONMENT.ja.md の small／main 系統）の復元は今回行っていない。
5. a=5, d=b−2 の対角に必要な第6.110節（Claude 担当）は対象外。

## 再現
1. Lean 4.33.1 を https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst から展開し、
   `elan toolchain link leanprover/lean4:v4.33.1 <展開先>`。
2. `lean/` で `lake update` 後（キャッシュ取得は失敗してよい）、
   `lake build Mathlib.LinearAlgebra.Lagrange Mathlib.LinearAlgebra.Vandermonde Mathlib.LinearAlgebra.Matrix.Rank Mathlib.Algebra.Polynomial.Roots Mathlib.Data.Complex.Basic Mathlib.LinearAlgebra.Matrix.Nondegenerate Mathlib.LinearAlgebra.Matrix.ToLinearEquiv Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.Algebra.MvPolynomial.Funext Mathlib.LinearAlgebra.Matrix.Adjugate Mathlib.RingTheory.Coprime.Lemmas Mathlib.RingTheory.RootsOfUnity.Complex`（合わせて約1時間）
   （4コアで約40分）。
3. `bash ../tools/check.sh`（lean/ で実行）。記録は records/、所要は records/check.times。

## SHA-256（olean は手元ビルド）
```
5b451cd01d10cfc622c7737a26de4af11d619f5f4e0b890be13bf4dea64c3a24  lean/DuetU2/ABound.lean
383f6f16798b8b27cbf1c2a394c2536f4d80035347252333c852916f5b91e10e  lean/DuetU2/Annihilator.lean
406f9eca3ec2dd5cfbf2bc62436202286bc378dfd3dc133a6fb8370bc25b065d  lean/DuetU2/Arith85S.lean
8d6d464d29fd115c81c026e832262dc5ab06ab2eff244f5706d6067443628c3c  lean/DuetU2/Basis72.lean
cdf9f82449d3b3946fb8fdb4ea8ce7b0750abb45dbf550168a190d0f76d5e23b  lean/DuetU2/Coloring72.lean
59d51307f40809ef8d84a28f19e90616de91cc96a3bd9ffb5b0b919de22f1928  lean/DuetU2/Combin85.lean
a031999dbb5c2b255c39ce105010670be6bb282aae24f81d328ce329fb71dee1  lean/DuetU2/Conc72.lean
e0da77f55e7f797ac0d6a9613ad22b87e5a4e9e2cee2bd500aeef2b5aa4cd488  lean/DuetU2/Count72.lean
3afd72abead7f47e7e8bc85d403ba1923b5b7a7312582ca5455f8a550e6b1d73  lean/DuetU2/Degeneration.lean
2b14a41f3c2f0a8b9f26f9d9b8cec30263f8d3912d502963c19bd865b56f3ec3  lean/DuetU2/DivDiff828.lean
ff0c436044292d3a3c589e89e26d2cd95d59224e101b3edcb12aa652ee857de2  lean/DuetU2/Eigen72.lean
bd4f58efa9b0ddc9d8f304d551bed4f04821bbf83249fa6e09b6d77eca8316e5  lean/DuetU2/EigenConc72.lean
8029307297a237eb6d19f57c9f1f55c76df2082942b5a4b0f00f703019109ca8  lean/DuetU2/Eta72.lean
faa79a956a91762e112446889897492ced4f9271b94768b25668fd613bcc4c11  lean/DuetU2/Factorization.lean
b2bcbc6ef6cce4f41703ccfe3ad106b6a65c6d1a87251cc7e67dd514e929db26  lean/DuetU2/Fam85.lean
2cc5c8fc126cfe619121965ff523f4347dde5b7aa47541dc905331b15e3ab533  lean/DuetU2/Fam85P.lean
d43e4df8ea4a5c5fccbd61186daff53c316713bb71f3ca3170d74ca5e2864893  lean/DuetU2/Fill.lean
f30addc995ec60dfb7c394d394a63989b787d6da4ca2c34b9e88790232afc653  lean/DuetU2/Generic.lean
0d12380932932a4d428509836c8eb35e2f07ea7cb763cf61d4d48280995a9fec  lean/DuetU2/GenericReceiver.lean
97b54d475531d346c16252a3607f91db46b98515806c5e5f8c48e23c53093a2e  lean/DuetU2/GenericReceiver2.lean
95f0085b3f4cdf49209d58d81c98ff86bd2c3afd9ac9c2eadb9256554408f9cb  lean/DuetU2/GoodBeta.lean
4f3feb72cb6b28d57f8574139c0eb7ff946eb4dc2aeb40b04f7338362dcbcbdc  lean/DuetU2/GroupEmbed.lean
a07d41eee813a50ef6da9919b30fc9bbc3783a056f02ca82919c156086f43ce0  lean/DuetU2/GroupEmbed2.lean
012061337821daf19e38a6cb99f35eb4481b4a2dace212250cac69a45a6fc03b  lean/DuetU2/GroupLimit.lean
b7df47bc8c9b2fe661f9012cc917fa5d583ceb690503f9fb8457da312188f794  lean/DuetU2/GroupMatrix.lean
91b56de1eb954a8c63c424eae0e82915fec8da7152a1b77c93f92cccd8b5a7ed  lean/DuetU2/IntBasis.lean
afc9b59b03f074d79ef6e8b1fe4066b2bb871c962eec3d9c75e02a476052c270  lean/DuetU2/IntBasisPoint.lean
3a5089041d55ce33f1d826c44f7ae4144969e34b4c575624f620f9f997c7e8b5  lean/DuetU2/IntBasisVec.lean
64ac8c41127d2be7e196e7c5fa72f0598e886063853f2474479b73f1a646c1e0  lean/DuetU2/IntBasisZ.lean
f31666be2133c706cfdf5d951e12f39ce3f0144429831cf1bf37ff9a95886375  lean/DuetU2/Interp828.lean
06eaec2f2347ef6703c72474ee2b4fc560fbd9b03b89dc1251a3e8ef7256df89  lean/DuetU2/Interpolation.lean
ae4f698cf731eed23a4a101152f2110a6b8027dbb7bc6aa75aaee325dc2e7c59  lean/DuetU2/JBound.lean
7e07cd68a6350a964f5f657f36728bdc047c06dc0edcc25d094a35ee79d65f4b  lean/DuetU2/Large85A.lean
3aa4efa56eb5942a7676b3afad69ce23bfdacd15dac96da4a404589601b50d53  lean/DuetU2/Large85B.lean
008d0754dc2d5399dd95fea873693f65710ca9f7b75e796da83be50fb6a039df  lean/DuetU2/LeadingDegree.lean
02a1e81ee54fa75fc106826482c17a1ddc862f98c8c96e1311b8be34ff3a0ccb  lean/DuetU2/Lemma733.lean
e473da876a653fc545bb32d305dc03b737b5ff4b5c4586f26039e404a7c14ff8  lean/DuetU2/Lemma733Q.lean
6938d9aa59302d5c213136c5d0b7b817296c79730ba0fb69fc327203cd2a3721  lean/DuetU2/Lemma85.lean
37c3926b856c2a1dc35cc9bd8fc1d3e20b98cc98435a28f632c12d46495b38f4  lean/DuetU2/Lemma85First.lean
8630fd3aab75d62ab5286a57562ec11a010cbe179d1b034f03bd7b7476ec64ee  lean/DuetU2/Lemma85Large.lean
b3f1f9dd4d8d9b959f458327d1b04985d272ea5b1a4f7c9bd8379922ac6ef262  lean/DuetU2/Lemma85Small.lean
3e9f5b3ab087c06c73e538f7f11d4bd16bc62e823465e46e72782d6d9586b2ad  lean/DuetU2/Local72.lean
398cff73959f02d76bbca5d3215d0c6a8af03d79a59c1460b9534a126f3ff297  lean/DuetU2/Main72.lean
e4c0c9ccea944708a7bcf8b511bfa15d4c60808b18720227b823cc66f7349f04  lean/DuetU2/Orbit.lean
e3d4e04f76cb88e05264732bf40a7fdc8d3b95ce64f19f1e9644e3278353687d  lean/DuetU2/Rado.lean
973e0bd0450244d8f9b0263072cfa15fbcf07cf95e1c904540e439195b99fd3a  lean/DuetU2/Receiver.lean
48626e9c3908be3d13549a6d75a56203b64c8d0cec2b9a62ee601e9a607d177d  lean/DuetU2/ReceiverQuot.lean
d563de2f45769a2b05a6cdf3688df0e2af75c49d6fffa7b9eda7004ce60d2d63  lean/DuetU2/ReceiverYZ.lean
6bb6985ee3cf9eafa38e40db5c208dd8b3139a650f5add8b58b3dbd4ddfc5f13  lean/DuetU2/Reindex72.lean
769b00744053d841223ecdd76eba3d1488decdf5818a5800a38e555483f6e549  lean/DuetU2/ShiftBasis.lean
f3219764f5bf49519fa5527a3eeac3f32211eb34487632ddb5a58bb37f916525  lean/DuetU2/SmallA.lean
b4ffddb8a43dc030ffa25f4c10b0f20b9a8fb8887e4344980269fad326471fae  lean/DuetU2/SmallB.lean
e75bb9a5c657fa5a3f450611fa3a5db35c78769f5469746970a1a3b69c017e7f  lean/DuetU2/SmallC.lean
639e25d253747a95aefe93cb26c28685536eb36b4196fc4e0e17d1011e38cd71  lean/DuetU2/SmallCore.lean
0b32662ca8e214fade62bbbfbaf2dc8cca7b87186078e7539381fe0e0b7ccde7  lean/DuetU2/SmallD.lean
a97bbf0283cd7e611b33e1815413131f86c03c212e27974b07b4af6ba61a3ae1  lean/DuetU2/SmallPos.lean
95c74f69a29f9bf6af269ce33c30072bfc1dd00a957b6d0b609b6180feac260a  lean/DuetU2/SpanLimit.lean
3842fec707ed6a7c2c8dc66ac4daa42463b71d3c0a935df693b5a5bba90a5604  lean/DuetU2/Strip.lean
6cccbf88e2cc0344e58bba319d137beda4efc0fb4f984197be0d5e556680ec52  lean/DuetU2/StripCarry.lean
fac7cc9f66c5fab42653020eb0d20123053cc2c4de83536c01798fdc353be4fa  lean/DuetU2/StripDet.lean
0455a0b6b4829558348179ca717cbfd4aca7f3e79d61b07b4b4bb49a39ef184b  lean/DuetU2/Sys72.lean
715dddcf815c127317065a5a2708c7d2b131a56e0a243c69d0b9aba473db8504  lean/DuetU2/TangentLimit.lean
6dc8121d5feee9da3a845b31a4d336ee3f9d5fa89bf2a30392918892e46a1f1f  lean/DuetU2/Verify.lean
7f809cd11f6c3f4f0d885297a42ed2dfc91c305cc2e25ad451ce11f79563e8a3  lean/DuetU2.lean
```
