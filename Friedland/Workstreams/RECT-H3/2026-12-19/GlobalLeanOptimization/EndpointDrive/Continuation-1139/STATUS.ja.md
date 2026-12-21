# 長方形H3：11:39 指示からの継続

基準 `7394aafccbcf02e1f36fe018663db9f9ce351ae0`。
唯一の公式起点は
`RectangularH3.Backwards107.official_after_a17_fifth_d9_and_d7_1104 :
H3Exact ↔ Ends scopeAfterA17FifthD9AndD71104`。今回は新規公式除外なし。
D2、D9、D7、A17第五群、SIX_ONE、387、Matching、Pencil/Spare、第4版、統合稿は変更・再検証なし。
Lean4.33.1 `-j1 -M3350 -DwarningAsError=true`、独立 `leanchecker -v`。
合格宣言の公理は propext、Classical.choice、Quot.sound の範囲。公式提出なし。

## D8：原実座標を保った窓ごとの証明

- `case3aD8_visible_old_slice1139`：lag=0、非初期窓の旧可視スライスは高々1個で直前の窓で導入されたもの。
  `case3aD8Test_of_local_read1139`：61窓の実方程式は同一の対核基底、fresh基底、直前の核行列だけを
  読む局所式と一致。Strict 2.896秒・独立3.063秒。
  保存される解空間から退役スライスを捨てない。これらの局所係数を証明する際に
  持ち越し全履歴のLean展開は不要になった。
- `case3aD8_coordX_fast1139`、`case3aD8_coordY_fast1139`：
  実X/Yを元のPark–Miller状態と同じ値を持つ最大15回の二進モジュラー計算に置換。
  Strict 2.857秒・独立3.042秒。
  `case3aD8_bandWeight_fast1139`：原オフセットを保った実窓重み（最大16回）。
  Strict 2.303秒・独立3.017秒。
- `RectangularH3.Backwards107.case3a_d8_rank_iff_1139 (c : ℕ) :
  expected 13 38 c = 437 ↔ 369 ≤ c ∧ c ≤ 375`。
  Strict 2.313秒・独立3.000秒。同一階数の算術だけで無条件GridSpanではない。
- `D8WidePair1139.pairBasis` を同じ保存対核から1つの明示行列として固定。
  `pairBasisWord_checked` はマスクで正しさを検査する際の桁復元と上界を供給し、
  (0,0)語の具体的なチェックも両検証に合格（core: 3.112秒・3.490秒）。
  全行インライン展開と、全体のマスク／積を単一モジュールにまとめる案は、
  それぞれ厳格Leanのinterpreterメモリ失敗。独立未実施。確定した基底を変えず
  物理行・列帯に分けて供給する。
- 437ピボットの逆行列、`P*[P⁻¹ | N_top]=[I | −A_free]` の元行列での整数比較は新しい**数値入力のみ**。
  既存のANとピボット完全性を一緒に検査できる形式。LeanのhPairを供給したとは数えない。
- 終端は実重み348/801・元標点436の実X/Yと、保存因子 `selectedArm * V = minor` まで検証。
  条件付き `D8Terminal.terminal_step_of_readback` も両検証に合格。
  残る実入力は、単一Nからの実対列の完備性、375スライスの実完備性と
  62窓の局所因子の実行列等式。終端は11×11保存逆行列を再計算せず、
  直前B60の8×3・fresh373/374・元Nの実読戻しを消費。無条件D8も公式接続もまだない。

## 高欠損Case 3a

既合格Validの実宣言依存を監査。主要な有効importはSchubertの代数的従属
`polynomial_image_proper_of_card_lt`、スペクトルresultant、実固有基底Charpoly。
単純なwrapper／旧rootの並べ替えでは消えない。再編候補・サイズと既知OOMは `Replay/HighComposition`。
11:04のD9＋高欠損の失敗3,472,372 KiBと、D7で追加された静的依存は区別。
同じ閉包のOOMを再走せず、今回は全高欠損消費の新しいStrict/K認定なし。
別のD10候補 `(13,42,406;483)` は既存BANDの独立有限体計算だけで終端核0、
seed1/lag0・77窓、最大62列、壁時計4.857秒。現Scope/Capと実GridSpanを
Leanで受理させたわけではない。巨大traceはSHAと再生成器で固定。

## BAND pilot

D8とは別。hAは以前の330/720、残390を固定。
実hPairについて `pair_actual_AN_of_blocks1139` が元の1成分を15語×9の正確な整数小計に分解。
新しい行0・列1～3を実行列上で消し、厳格3.046秒・独立3.382秒。
旧行0・列0を再検証せず、残ANは4,586成分、先頭135列の実単射性と実hKは別。
無条件carry/端点除外なし。

## HIGHER/FIVECOREと一般G9

原来の静的平方根・無割引枝に限定し、動くZと運動量課金は再導入しない。
同じ保持配列に各マークの指定接平面・法線を入れる構成と、
実純積接写像の同じradial商への読戻しがStrict/K。
hU、同一実最大normal点、Schubertと真正接触を全て結合した無条件GridSpanは未達。
G2の非根基4行の実微分全射性と、G9の同一の共有中心を重複しないタグ付き実配置の接続も両検証。
一般G9の原ロスター供給と特殊ファイバー全射性は別で未供給。

## G29：456→488受理

22/22のstrict＋independentで
`first_four_hundred_eighty_eight_actual_joined`、
`packed_prefix488_physical` の両方合格。同一実行列・境界・Padé位置は488。
生成0.211秒、合格単位のstrict合算120.372秒・独立102.702秒、
共有guard待機352.473秒、保持254.293秒。時間区分を重複計上しない。
ピーク3,301,620 / 2,847,464 KiB。三回の初期watchdog中断は
厳格だけの記録を受理とせず、未受理行のみ個別フォールバック。
第一残差に残る1,594モーメント（32刻み50窓）、第一非特異性と
全38ブロックの合成は別、34/38を維持。
保存物は `Replay/G29/488-22sealed.tar.gz.part*` を名前順連結し検証。

D8の実対行列では、全Nのインライン／全ワード一括試験に加えて
実第1行の38列および4列の部分和試験もinterpreter memory exception。
積の証明そのもの、hPairは未受理。巨大定数を展開したまま
細分化して再投入する方式を停止。まず局所語を独立の小型リテラルとして
元表の対応位置に結ぶ検証を分離し、受理済みの桁復元を使う。
別の有限体ピボット数値証拠はこれらの失敗を代用しない。

520は488の受理ハッシュを照合して生成だけ実施（0.244秒）。
ソースmanifest `6301bac59322013cc0a379aa684ddecf22514a6ceb631dc5e7a607a394c547f3`、
生成パック `ece72895e5c80bedd5b66929097d45287ff34a10c493c6698e506ed05aa4b831`。
検証は開始しておらず、次窓とも両方受理するまで488を進捗位置とする。

HIGHERの5つの実装は `Verified/Higher` に分けて保存。特に
`higher_retained_schubert_polynomial1139` は、同じ保持セル配列上で
非零になるSchubertテスト多項式を構成（Strict 2.652秒・独立2.897秒）。
真正な原純積配置がその開集合を実際に打つことは未供給。
G2の右根基の別候補は heartbeat で止まり、独立未実施。
`Pending/ThirdG9` は二つの合格宣言とは区別する。

最後に `RectangularH3.LowDeficit.BAND.D8Terminal.terminal_step_of_exact_factors1147`
もStrict 3.625秒／独立3.054秒、標準3公理で合格。
必要な `hArm` は同じNの実 (C_{436}) の選択11行、
`hOld,hNew` は実fresh373/374、`hB` は直前B60の同一8行、
`h61` はcarryの3列。既合格の保存11×11の零核を消費し、これらの
読戻しから最終窓を条件付きで解く。全過去窓は読み直さない。
必要な等号そのものは未供給。実Nからの全 `hArm` の一括チェックは
メモリ失敗で、未検証と分離した。
