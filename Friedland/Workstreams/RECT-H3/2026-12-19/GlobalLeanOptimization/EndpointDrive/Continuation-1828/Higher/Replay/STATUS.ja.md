# HIGHER 18:28継続

前回受理済みソース・ログ・依存は固定。Lean 4.33.1、厳格 -j1 -M3350 -DwarningAsError=true（22秒）、独立 leanchecker -v（40秒）、共有flock・MemAvailable下限4,450,000KiB。

## 受理
- `RectangularH3.LowDeficit.higher_actual_original_slots1759` R9。R8の未使用タクティク1行だけを除去。物理所有者の元ラベル、印、各予備行の三つの物理座標、元の固定スカラー基底を同じ行写像上で読戻す。厳格7.990秒 / 3,366,824KiB、独立5.532秒 / 2,955,880KiB、標準3公理。Verifiedソース・オブジェクト・原ログを参照。
- higher_actual_positive_support1828 R1。元の選択された正常行列の核・左標点の全域span・最大normal階数と同じ点からw>0を証明。厳格4.643秒 / 3,137,196KiB、独立4.945秒 / 2,698,288KiB。
- higher_static_grid_of_actual_raw_open1759 R4。同点でのw>0を独立モジュールから供給し、旧R2のNat L 等式へ Strict.first を加えた。既受理Schubert、実局所次元、実根基、選択normalの最大性、outside小行列式、実νとslackから、actual_case3a_formula4_at_native_point を実際に消費。仮定である全非零Qに対する物理rawOpenと算術反対不等式の下でのみGridSpan。厳格11.175秒 / 3,471,996KiB、独立7.034秒 / 2,912,696KiB。標準3公理のみ。計算上限の変更なし。旧メモリ失敗を同一ソースで再走していない。

## 接続候補
- R1の全域T0RawOpenは未実装の数学条件ではなく、同じ型に表示された2箇所の関数評価とFintypeのstyle（厳格5.420秒 / 3,396,336KiB、独立未実施）。R2で元係数の成分等式を明示。ここが通れば与えられたQごとに実rawOpenが供給される。
- NativeInputs分割はFormula4のimportを構成側から除去し、同じ実xyz点、normal、局所・外側条件、Schubert評価を既存型に対応する一つのパケットに保存する。最終consumerはパケットを消費し既合格のFormula4を呼ぶ。R1はstructureの多重フィールド構文だけ拒否、R2では正しい個別フィールドを使う。R4直結受理とは別の小型化案。

## 実rawOpenと数値入力の受理
- higher_actual_t0_raw_open1759 R2：原の保持多項式・元三所有者core・元ラベルと三連スロット・同じFの非零繊維・GS/GDを直接合成。厳格4.649秒 / 3,420,544KiB、独立5.230秒 / 2,985,620KiB。hFibre・hRead・局所階数を仮定しない。§3の数値条件と与えたQ≠0だけ。
- higher_sqrt_core_budget1759 R3：b≥350の元の平方根枝における三所有者・容量・幅・余裕の正確なNat境界。厳格5.760秒 / 1,807,128KiB、独立4.290秒 / 1,500,140KiB。
- higher_actual_wide_sqrt_inputs1828 R1：臨界階数のceil定義から厳密なc側の境界を導き、既合格のproper supportと算術の反対側まで実際に供給。厳格6.333秒 / 3,077,248KiB、独立5.835秒 / 2,632,376KiB。
- higher_static_native_inputs_of_raw_open1828 R3：Formula4をimportしない構成側。同じ最大normal点のw>0、局所・外側行、共通radical、Schubert入力を一つの実パケットへ。全非零Qの実rawOpenはこの構成側単体の仮定。厳格10.050秒 / 3,452,976KiB、独立6.369秒 / 2,908,944KiB。

## 公式形に向けた実合成
- 旧直接消費 HigherActualT0Grid1759 R1 は通常Leanの interpreter メモリ例外（2.775秒 / 3,671,344KiB）。同じ二つの独立合格を一つの依存閉包で使用できたとは言えない。独立検証未実施。
- ソースに基づく推移依存censusで、rawOpen側の HigherReserveActualSlots が使う唯一の追加タクティクは omega なのに umbrella Mathlib.Tactic をimportしていたことを確認。このumbrellaを切断し得るrawOpen側のみの611ヘッダ計210,420,344バイトは静的な削減上限であってRSSではない。実際の影響経路だけを新しい Light1828 モジュールにコピーし、同じ証明・同じラベル・同じ対象を通常Lean/独立で検証する。旧成果のソース・オブジェクトは変更しない。slot-light.py・共有ガード付き replay-slot-light.sh・closure-census.log を参照。

## 軽量importの実測と安全隔離
- 旧 HigherActualT0SlotPlacement1331 strict の3,349,036KiB・2.751秒に対し、新 HigherActualT0SlotPlacement1331Light1828 R1 は1,546,064KiB・1.660秒、独立も合格。同じ本文・定義・型で参照先のimportだけを変更した実測。
- 一本目のMathlib.Tacticは HigherReserveActualSlots の omega に対する過剰import。二本目は HigherZeroScalarBasis の abel に対する過剰import。後者の原lean/oleanは固定SHAの sealed 原本を使い、公式とは別の Light1828 に移す。前者→Lean.Elab.Tactic.Omega、後者→Mathlib.Tactic.Abel。双方と全必要な子孫を更新する。旧Monolithicのは再走しない。
- SlotRecord R1は未改修の兄弟から旧定数を二重ロードすると分かった。DAGログから実際の兄弟を列挙した。ZeroScalar R2はまだ旧basisをロードした診断で、実行付近で新候補ソースを書き換えたためログと最新ソースを同一試行と見なさず、Diagnosticに隔離した。新しいR3だけで、fixedソース→strict→Kを検証する。
- 旧合成OOMに対する軽量化の正否・新公式除外は、最終T0Grid・WideSqrtGridの通常strict/Kでのみ判断する。

## 無条件の領域定理・最終受理
```lean
RectangularH3.LowDeficit.higher_actual_wide_sqrt_grid1759
    {a b c : ℕ} (hs : Strict a b c) (hb : 350 ≤ b)
    (hE : 2*b < deficit a b c) (hQ : 4*deficit a b c < 5*L a b)
    (hGap : let f : ℚ := (deficit a b c - L a b : ℕ); (L a b:ℚ) < f^2-2*f) :
    GridSpan a b c (expected a b c)
```
幾何的仮定、追加公理、hRead/実rawOpen、条件付きFormula4を残さない。HIGHER原証明のうち広幅・平方根・無割引の枝に限る。旧有限区間・割引付き枝・全支持枝の完成を意味しない。現行公式根に対する切断はこの作業では未実施・未受理。

- 最終宣言：Verified/HigherActualWideSqrtGridNarrow1828Light1828.lean。厳格3.264秒 / 3,328,264KiB、独立5.135秒 / 2,901,820KiB、標準3公理。
- 実rawOpen→Formula4の合成：Verified/HigherActualT0Grid1759Light1828.lean。厳格3.775秒 / 3,334,492KiB、独立5.554秒 / 2,900,656KiB。旧合成のinterpreter OOMは3,671,344KiB。ソースの巨大併合の再実行ではなく、実際のimport鎖を11個のLight論理モジュールと二つの到達定理に整理した。メモリ上限は変更なし。
- 軽量化した同じ実rawOpen：Verified/HigherActualT0RawOpen1759Light1828.lean。厳格4.536秒 / 2,832,444KiB、独立4.948秒 / 2,463,844KiB。従来の同宣言 3,420,544KiB から588,100KiB削減。
- HigherZeroScalarBasisLight R3 に不足したのは Pi.basisFun の直接 import。R4では Mathlib.LinearAlgebra.StdBasis のみを補い、abelの個別importを維持した。依存原因と先の有効な証明は混同しない。
- 重複の旧モジュールはVerifiedに残っていても、同名定数を定義するLightと同時にimportしてはいけない。最終利用経路は HigherActualWideSqrtGridNarrow1828Light1828 → HigherActualT0Grid1759Light1828 → HigherActualT0RawOpen1759Light1828。レシートに対応するファイル名を使用する。
