# G9 — 02:45 継続（通常の有限チャート経路）

基準: 1a117c2175bf24c9810007e0c5c6b8d45762aa87。先行0203の9件、P37のG29/D2公式除外を固定。
既合格版の再実行や G9 既合格有限端点の再検査はしていない。

## 今回の消費側と正確な境界

目標の実受理条件は
`Function.Surjective (g9PhysicalZeroMatrix2342 x y base extra order picks).mulVec`。
`grid_of_g9_weighted_literal2342` をこの実際の hzero に適用する。局所 chart の成立だけでは hzero ではない。

今回の `g9_actual_special_bridge_occupied_budget0245` は、一つの normalized bridge を含む
特別受信先 q∈[1,t−2] の全 rank r≥2 で、原ラベル由来の選択列、同じ正規化行列の実
`G8GuardedLedger2342`、残り radial 数 N−3 と実 cross 数 D−1 を消費する。
基礎の数値条件は N+D=A·B、D=q(A+B−q−1)、t≥6、t+q+1≤A≤B。
`hOrd` と `hLoss` は仮定から除去した。なお
`hSpecial : min 4 (r+1) ≤ special`、
`hJoin : Σ_i cost i + special ≤ actualCodim` は未供給の同一点幾何である。
`g9_actual_special_bridge_occupied_pay0245` は、この不等式を
`g9_joined_occupied_projector0245` の正確な `hPay` に渡す（費用は自然数）。
ここでは `special = min 4 (r+1)` と `actualCodim = Σcost + min 4 (r+1)`
なので二仮定は反射律だが、この `actualCodim` が真の結合チャートの
座標数を制御することは、別レーンの幾何学的な有限被覆の役割である。
橋の共有分は一回だけ加算し、rank 2 を費用4と数えない。原ロスターの
所有者・eligible fibre の配置と、軸全体の同一 raw hzero も別義務である。

Rank 1 は実フラグ列に依存せず各 radial を正確に一回課金する。(s≥N−3) のとき
(A+B−2<s) を示すので特別な橋の課金は不要。過去の Vandermonde 型の階数1
排除の再検証ではない。単独の通常受信先については flat rank の実フラグに
依存する受理済み費用下界があり、`g9_actual_singleton_flat_occupied0245` は
その費用を同一点の chart へ接続する。非flat の一般部分星群の総費用をここから
無条件に推論しない。

## 既合格の元ラベル読み戻し
`g8_original_star_selector_iff0245`, `g8_original_star_shape_flags0245`
は、原 fibre の `g8FibreOrder0134` で指定した一箇所を、同じ original
labels の選択述語に忠実に戻す。各 fibre の DP 列は未選択なら全 false、
選択位置 i なら `false^i ++ [true] ++ false^(m-i-1)` となる。
`g9_original_special_placement0245` は特別源の `ceil(D/2)` 星次数を
相異なる元 donor fibre に配置し、奇数の橋付きでは
`g9_original_special_bridge_placement0245` が **floor** の星次数を作る。
ceil 版の奇数余剰を実配置の使用可能な方向とはみなさない。
後者は元の橋方向を1回だけ使うため ordinary の有向数が厳密に
`D−1` となる（偶数の配置や ceil の余分な2方向を代用しない）。
`g9_actual_special_bridge_slots_pay0245` はこの floor 配置を、元の gap
等式 `R + t*(L−t+1)=ab`、所有者数 `t−q` の実寸法、元 label fibre に
直接つなぎ、同じ `slot` で全 `2≤r≤A`・全占有 pivot の `hPay` を供給する。
選択を M や rank に応じて作り直していない。
ここで必要な入力は `eligible : Fin v ↪ C` と各原 fibre の長さ ≥t、
`(L−t+1)/2 ≤ v` であり、実物理配置の全群についてこれらを無仮定としない。

受信先 P の ordinary graph では橋の重複ラベル、相手所有者 β、交差ラベル k
を抜いて、P の特別スロットに `x_β,dx,x_k;y_β,y_k` が入る。
Q 側は転置して α と dy を使う。各受信先でこの3ラベルが相異なる非所有者
であることを物理 roster から供給するまでは、重複変数への非零引き戻しを主張しない。

## 未完了
- 実際の全受信先について original quotient/physical owner 配置を供給し、星の実使用を検証する。
- actual bridge 一方/両方根基の同一 raw chart 拡張、自由スロット次元から hSpecial/hJoin。
- 通常受信先の非flat rank と原片側部分星の費用を同時に適用すること。
- 上記を全受信先で消費した射影多項式の同時非零性、weighted hzero、GridSpan、公式同値。
- 今回の当レーンからの新規公式除外: なし。

検証単位・実測・公理は `acceptance.tsv` と各 `*.strict.log`、`*.kernel.log`、
`*.accepted` を参照。草稿は `DRAFT-SOURCES.txt` に分離。

## 橋なしの特別受信先
`g9_actual_special_pure_strict_budget0245` は正確な元 radial 数 s と
その one-star placement が与える有向数下界を仮定し、全正 rank で
厳格な射影予算を供給する。元ロスターの実装を超過する ceil の方向を
無条件に使ってよいとする定理ではない。
`ThirdG9ActualPureCommon0245` はこの予算を単一 raw 環上の全階数非零積
へ運ぶ宣言であり、その合否は個別 receipt にのみ従う。

## 再開と資源
既合格の原ラベル・床配置・費用は再検証しない。今回の shared flock 待機は
ラベル読戻し93秒、床配置125秒、結合 hPay107秒（別リース）。Strict/独立の
処理時間には加算していない。70秒待機で起動に達しない試行1件は証明失敗ではない。

PureCommon の修正版は最後の27秒 guard 待機で起動に至らず未検証。
Affine/nonflat の後続草稿は当期は再検証していない。公式除外はなし。
