# Eleven 上側枝: Gale変分〜実接触旗の下界

公式全域証明でも Eleven 全域証明でもない。既存研究を変更しない一時検証。

- `ElevenActualArc.lean / checked_eleven_actual_lift_arc`:
  `a=11` の実コノーマル `C` と同じ実標点 `m`。実ヤコビ行列の最大性、第三軸の基点ピボット、raw chart の最大ピボット・階数上界が入力。605 の返した同一の `seed` について、実 Gale 行列の最大性を 351 から得て、294 で任意の支持行 `v` を持ち上げ、持ち上げた `g` のまま 605 へ戻す。一つの基点で実 x/y を固定し、元の実コノーマルと候補の一次微分を読む。支持固定版の全射性は主張しない。
- `ElevenCharge.lean / eleven_same_gram_motion_charge_checked`:
  `same_gram_motion_charge558` を同じ次元・標点で特殊化する。558 内部で 550 (=297 の exact rank と 549 の共変座標への読み替え) を same seed に適用する。局所入力は実最大支持、全支持または `P=Z` の枝、全ラベルの一様交差幅、実 border の最大性。結論は同じ基点の `dZ` について `1+r*w ≤ finrank (range dZ)+c*finrank Z`。605 と同じ物理曲線成分を持つ 549 を使うが、別々の `∃ seed` の証人を同一視する必要はない。共通化するなら実基底の各ラベルで係数表示が単射なので、両者とも `pairValues=C*Zthird` を満たす seed は唯一。
- `ElevenGenericCharge.lean / eleven_generic_charge_checked`:
  `generic_same_gram_motion_charge561` を `a=11` に特殊化する。負の `ComplexSpan`、正の b,r、`L 11 b+2≤c`、raw pivot 多項式の非零、全域の階数上界、同じ列ピボットの単射を渡す。全支持・部分支持は既存 561 が処理。元の放射商における上の移動下界を principal open 上で受け取る。個別係数の再実装を避ける本命入口。
- 残り: ELEVEN の six-plane/core と scalar reserve の同時記録を 561 と同じ実商座標・基点に接続し、低/高接触に応じたファイバー上界を比較、HIGHER の数値不等式で欠損排除、`SpanAt`。このハンドオフではこれらの成立や検証を主張しない。
- `ElevenSeedUnique.lean / actual_seed_same_at_eleven`: 同じ実 `m,C,ρ` では `pairValues B f=C*literalThird343 ρ m` を満たすフレーム係数は一意。これで `ElevenActualArc` と `ElevenCharge` が別個の存在量化で返す seed を厳密に一致させられる。 `seedCoeffWord_inj350` だけを再利用する。
- 注意: 既存 `higher_canonical_joint_seed614` は `13≤a≤24,600≤b` の CORE_FANS 専用で、Eleven の joint record witness には使えない。Eleven 用の `adjacent_joint_tangent_witness` と scalar reserve 側の接続を独立に確認する必要がある。
