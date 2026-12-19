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

## ELEVEN §2 数値端点と共同記録

- `ElevenNumerical.lean / eleven_actual_critical_upper` は実 `Strict 11 b c`、`2*L 11 b≤c+5` から `E*(3*(b+9)-5)≤11*b*(b+9)` を導く。臨界欠損 E を別仮定に置かない。標準公理のみ、strict・独立カーネル成功。
- `ElevenFlexibleSlotDensity.eleven_flexible_dense_prescriptions` は三つの予備行、47 個、4-slot の **ELEVEN 専用**密度。CORE_FANS の `higherJointReserve369` (6 marks で 5 slots) で置換しない。 `eleven_scalar_lift_identity`, `reserve_kernel_generators` は実積と核の再利用口。 `eleven_record_witness_of_prescriptions` は同じパラメータ系の稠密性を結ぶ抽象出口。これらの組み合わせが `561` と同じ raw quotient で実 joint record を与える定理はまだ確認していない。
- 最小の次の義務: 係数 `w,g`、実接触旗 `Z`、選んだ6標点の実記録を同じ点に置いた上で、小接触は `6*(L-w)*g+max(0,1+r*w-c*(w+g))≤(w+g)*(E-(w+g))`、大接触は最初の項を `6*(L-w-5)*g` に置換する。自然数の max は差の切り捨てに同値。小接触には `EXACT_CONTACT_FLAG` の cut、 大接触には `(b-10)/(b-5)` 割引を渡して既存 HIGHER 数値矛盾を適用する。ここは独立証拠がない配置間を混ぜない。
- `ElevenNumericalPacket.lean / eleven_actual_upper_scalar_packet` は上記の臨界不等式を公開原稿の `upper_scalar_package` に渡す。入力は `Strict 11 b c,70≤b,2L≤c+5,3b<E` のみ。実 `B=b−6`, `E=deficit` に対して `3B≤E−13≤4B`、小接触上限、大接触の単調性用不等式、割引後の厳密比較を返す。strict 3.067s / 3,058,616 KiB、独立カーネル 2.936s / 2,631,664 KiB（標準公理）。公開枝の Bounds/Scalar/Interface は証明本体を変更せず、scratch で狭い import に置換して検証した。幾何から数値端点を発火する実ファイバー上界は別作業。
