# G7: 同一の元配置に対する全前置区間の有理ドメイン

原証明：7487cd23cd5cc3c6a92f77f9b2be95b98531665f の
`Friedland/Workstreams/RECT-H3/2026-12-15/parity-free-star-routing/PROOF.md` §1。
旧387・Wing・個別端点・既受理1732/1759は再走しない。

- `g7_literal_prefix_rank_accounting`：同じ元レシピの両方の
  実前置行列 `g7PrefixL`、`g7PrefixR` の階数を、元ラベルを持つ
  選択中心の独立な増分の有限和に結び付ける。右は実Vから作る同じ行列の転置。
- `g7_all_literal_prefix_domains`：実際の対角・双方向星方程式と
  元のrank chart上の同じ実配置に対し、両側の旧中心ピボットと左stacked
  ピボットの合理式評価を確認し、全prefixに一つの累積分母を構成する。
- `g7_literal_path_input_from_raw`：元の有理raw代表 N,X,Y から、
  上記前置区間の有理L,Rを実際の元のrankピボットと実行列積として構成し、
  両者が同じ元配置の物理有効座標へ評価されることを証明する。評価後の
  各旧中心積も零。抽象hL/hRは要求しない。
- `g7_rational_representative_readback`：選ばれた文字通りの
  ピボットと元ラベルの補集合座標での有理逆積から、元の実代表全体を回収。
- `g7_paired_prefix_domains`：旧中心 U/V を左側のものから変更せず、
  同じ選択済みの双方のピボットを使って右stackedピボットを選び、
  両側4ピボットを同じ累積分母で同時に可逆化する。
- `g7_actual_paired_path_input`：上記2つを同じrawデータ上で実消費する。

## まだ供給していない厳密な出口

今回の `N,X,Y` は一つの有理チャートの既知の元代表であり、
全ての悪い元配置が**有限の固定された有理チャート族**に入る証明とは異なる。
元の射影rank chartから始め、全元ラベルを順に進めて実補集合の追加変数だけ
を配布し、枝固有の対角係数を旧中心／左右stacked行列と同じ経路に入れる
全経路の帰納が要る。G8の共有橋の控除は同じチャートと受信先で一度だけ
計上し、全離散経路の自由変数総数がその物理受信変数数より真に小さい
ことを証明する。G2の実微分と上記条件を同じ元配置で同時に成立させ、
次の既存実入力を与える必要がある：
`hzero : Function.Surjective ((g9LiteralStarMatrix x y base extra order picks).map
(eval (fun _ => 0))).mulVec`。
受理済み局所定理はこれらを仮定のまま無条件GridSpanと主張しない。

## 検証

### 未充足の型（既存消費定理を基準）

`donor_common_avoids_finite_charts` への実入力は有限型 C、
`m : C → Nat`、`d : ∀ c, MvPolynomial (Fin (m c)) K`、
`f : ∀ c, Fin n → Localization.Away (d c)` と
`hm : ∀ c, m c < n`、`hd : ∀ c, d c ≠ 0`。
加えて次の **被覆** が無い：
```lean
∀ p : Fin n → K, BadLiteralRoster p →
  ∃ (c : C) (t : Fin (m c) → K) (ht : eval t (d c) ≠ 0),
    (fun i => g7PathEval (d c) t ht (f c i)) = p
```
ここで `BadLiteralRoster` は未定義の便宜名で、実商上に残る非零の
余法線と `ThirdG9ActualIncidence1248.actualBlockIncidence` の元台帳の
全寄付ブロック条件、および正規化された共有橋テストを一つの実配置で
満たす命題を指す。各悪い実配置別に定数体へ置くだけでは固定有限族 C
にならない。各有理係数を離散チャート符号だけで固定する必要がある。

`actual_projection_budget_neg` に必要な実ファイバー入力は
`hblock : ∀ b, loss b ≤ allowance b`、
`hmargin : (∑ b, allowance b) + bridge ≤ gap`。
`bridge` は既存対応の共有ラベルに一度だけ載せる。個々の実行全射性
から全共通チャートの自由次元を結論してはならない。

G2で最後に供給する既存の正確な型（元標点を変えない）：
```lean
(x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
(base extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
(picks : S → G9LiteralStarPick x y base order)
(hzero : Function.Surjective
  ((g9LiteralStarMatrix x y base extra order picks).map
    (eval (fun _ => 0))).mulVec)
```
G2のradial/cross極限等式は既受理。残余線を消す実橋の条件、
全受信先で同じ元配置、全零化の排除まで未証明。
