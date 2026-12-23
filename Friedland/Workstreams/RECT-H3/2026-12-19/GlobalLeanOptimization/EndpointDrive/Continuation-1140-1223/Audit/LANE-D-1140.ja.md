# 2026-12-23 11:40継続 / Early担当D
旧P46の実全剰余定理・t1..8外側・a7 seamを固定。既受理物の再検証なし。研究ブランチのGit操作は親担当。新作業先は既存の12/22同名ディレクトリを上書きしない h3-early-1140-1223。単一dispatcher h3-dispatch-2159、指定資源制約維持。

## 新しい無条件領域定理（11:50 paired受理）
RectangularH3.Backwards107.variable_balanced_exact_grid1140 {a m p t : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t)
    (hm : 4*((a+t)*(a+t))≤m)
    (hr : expected a (2*m+p) (2*m+p+a-2+t)=a*m+(a*(2*p+t)+3)/4) :
    GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t))
def balancedExactHit1140 : Scope := fun a b c =>
  ∃ m p t : ℕ, 7≤a ∧ p≤1 ∧ 6≤t ∧ b=2*m+p ∧ c=b+a-2+t ∧
    4*((a+t)*(a+t))≤m ∧ expected a b c=a*m+(a*(2*p+t)+3)/4
RectangularH3.Backwards107.valid_balanced_exact1140 : Valid balancedExactHit1140

旧P46の幅仮定 m≥a*t*(2*a-4+t)+4a² は丸めを保証する強い十分条件だった。実packの供給に必要な4(a+t)²と実際のrank条件を分離し、旧4個 *_grid_of_rank1059 のみ消費した。新幾何の重複構築なし。ソース BalancedExact1140.lean SHA b67b5335db1e79252aa2e7541eb208023327a5143e5ae9587cbb3072b426fefe、olean 4b5b5f6a63108e78e4f9f3090d30031f0470e1aafaef88ebc7dd4042592f92a5、strict 2.242s/2794836 KiB、audit1.824s/2765284、独立K3.389s/2456432、標準3公理。P47に対する公式cut実合成は親担当。候補 (7,93312,93418;326769), m=46656,p=0,t=101 は算術的rank-top、新Hit成立、旧P46幅78673未満。旧P47の全110Hit非所属とCapを別証跡で構築中（8群と最終合成、未受理）。候補が真Scopeに残ることはまだ宣言しない。

## OUTER t9丸めの重要訂正
旧報告のr0+1は誤り。early_rounding_exact0058 が証明する 4Dr0=4abc+cost+uD から、D≤cost<5Dかつδ=1なら真 r=r0−1 である。t=9でa=43,45,47の三合同候補（a=43/47はb奇、a=45はb偶）。a=45,b=18000なら実数値 r=405101,r0=405102。a43,b17201／a47,b18801も差−1。旧hPayを全受信行で加えれば 4K−2ap≥at が必要だがこのrankでは4K−2ap=at−1。従って旧ロスターに1標点を増減すれば機械的に閉じるという案は不正。真の別幾何、交差補償が必要。EarlyRoundingDropOne1140/P46NinthDrop1140で正確なrankと合同縮約を実形式化中（未受理）。

## c<L幅帰納の実装経路
V24 §5.1–5.4,5.8の余裕枝の正確な最終予定型：
RectangularH3.WidthStep.width_step_margin1140 {a b c r : ℕ}
    (ha : 4≤a) (hbc : b≤c) (hc : c≤b+a-2)
    (hmargin : b+c-2*(2*r/a)≤a-2)
    (old : GridSpan a b c r) :
    GridSpan a (b+2) (c+2) (r+a).
実装は旧のGridSpan証人を辺特殊化に固定しない。① actual edge labels f(e)=2e mod a,g(e)=(2e+1) mod a の次数下界 floor(2r/a)；②各rowのB, C旧隣接辺に割当、残る正部分dim+1を特定の外国中心へ割当、実rowMatrixに単位ベクトル前像（最後の角の項は専用中心で相殺）；③同一WidthRaw上で各rowの右逆det非零の有限積；④元拡大座標のliteral tangent、旧・新のSum座標、旧arm零延長、実rowの旧端点2式消去、外国中心の二差分から本文(2)を厳密復元、rowMatrix全射から実stress零、quotient全射；⑤旧Sの真のdetと④のquotient detを同じFullRawで選択；⑥新商を先に充填した後旧armで旧部分のみ補正；⑦有限添字を元Finへ戻しgrid_of_complex。5.5の一方向不足はこの定理から除外し、確保辺の一次補償式(3)は別証明義務として未証明。余裕枝は全宣言source drafted/queuedだがまだ厳格・独立未受理。旧S点と新商点の独立存在を単純に足さず同じrawの多項式積を使う。

11:53 親担当の公式root P48: RectangularH3.Backwards107.official_after_balanced_exact1140 : H3Exact ↔ Ends scopeAfterBalancedExact1140 は native strict/audit/Kとfresh selectionとも同一 SHA 3280e24bc3c10037735c408635fcd3b7b2ff4ef5f8eefa72555db6de9b9cb231で受理。最新P47(5,5,10)も祖先に含む。新候補の非空性証明はP47の110Hit否定＋P48の新Hit所属・P48非所属までに更新し、scope-onlyで投入。真非空性はまだ未受理。

11:56 正確な丸め低下定理をpaired受理：
RectangularH3.early_rounding_drop_one1140 {a b t : Nat} (ha : 4≤a) (hab : a≤b) (ht : 1≤t) :
  expected a b (a+b-2+t) = (a*(2*b+t)+3)/4-1 ↔
    let D:=a+b+(a+b-2+t)-2
    let δ:=4-(4*((a*(2*b+t)+3)/4)-a*(2*b+t))
    δ*D≤a*t*(2*a-4+t) ∧ a*t*(2*a-4+t)<(δ+4)*D.
source b729b1426bb9111b63befcf4504556db49ef7af3d9ff8689efb83bb277119826、olean 8e8fcbb28019d1db6f9def10f00565d86d5966a2a8edaeac209b409fa9a81c90。これにより旧t9例のr0−1は厳密な一般式。P46 t9の合同/幅区間定理はこの上で待機中。

## 12:00 P47→P48の真非空性をpaired受理
RectangularH3.Backwards107.exact_candidate_no_all_p471140 :
  ∀ H ∈ p47ActualCutList1059, ¬ H 7 93312 93418
RectangularH3.Backwards107.exact_candidate_live_p47_1140 :
    Strict 7 93312 93418 ∧ expected 7 93312 93418=326769 ∧
    93418=smallRankHigh0225 7 93312 (expected 7 93312 93418) ∧
    scopeAfterFive5101059 7 93312 93418 ∧
    Cap scopeAfterFive5101059 7 93312 93418 ∧
    balancedExactHit1140 7 93312 93418 ∧
    ¬scopeAfterBalancedExact1140 7 93312 93418
8群すべて受理し、旧108Hit→P46 balancedVariableHit否定→P47 five510Hit否定の110実祖先、真rank-top Cap、新Hit所属、P48実非所属まで閉じた。旧P46幅の未成立をLeanで否定。元Scope点が実存するのでP48の新規公式切断は真に非空である。Live/ExactLiveFinal1140.lean source SHA acd4d3eb1b878635d70fc6e3acc5cf3e0438fd56091ff0c80a9a848cafd4c520、olean c9b466dd5c1b91a15d3f1d5e647b1d926450d81bfd00480946e3247787fc3528、strict2.792s/2593296 KiB、audit1.699s/2555172、K2.784s/2255292KiB、許容3公理。旧P47に対する証人でありP49のa4別切断とは区別。

## 12:05–12:06 角帯商の共通原raw定理をpaired受理
RectangularH3.WidthStep.common_surjective1140 {K V : Type*} [Fintype K] {I J : K → Type*}
    [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec) :
    ∃ x : V → ℂ, ∀ k, Function.Surjective ((M k).map (eval x)).mulVec
各真証人から定数右逆B_kを選びdet(M_k C(B_k))の評価=1、各det非零、同一Vの多項式積非零、既存Grid.nonvanishingで同じ評価点、全行列のmulVec全射を実供給。old S と新商は同一FullRawで選ぶために消費する。まだ新商自身の実証人は未受理なのでGridSpan拡大定理とは数えない。source 6e91c6e654d361f47f63316379a2521c794a5ec596dab71f33b6b1b8966d0469、olean 2647a36e652d751260c27165c641f62eedbbb06339bb29fe0ec08ee46b07f89f、strict2.089s/2578024KiB audit1.725s/2545976、K3.028s/2247216KiB 実受理、標準3公理。
WidthRowActual1140初回は右逆のMatrix.mulのchange、Pi.singleの型、Sum矛盾補題、unusedSimpArgsの型失敗。WidthTangentLift1140初回はliftOld1140の一引数match最後のパターン数とold matchの簡約で型失敗。いずれも具体修正r1投入済み。旧ソース/失敗ログ/各チケットはDiagnosticsに保持。数学上の反例・GridSpan合格とは扱わない。その他のWidthRowCard/WidthPhysicalConormal/WidthRowReadback/WidthOldEdgeRead/WidthRowZero/WidthQuotientActual/WidthGlueExit/WidthGridStep/WidthBalancedEdgesは最終消費に直接使用する実装草稿、検証待ちである。

12:07:41 WidthRowActual1140 r1は修正後、両宣言の証明項が許容3公理のみで elaboration 完了したものの、unusedSimpArgs のPi.single_apply 1警告で warningAsError により不受理。strict8.675s/2593340 KiB exit1、独立未実施。不要simp引数だけを除いたr2を12:07:45までに投入。これ以降新規投入停止。受理票実生成までは合格と扱わない。

12:08:13 WidthTangentLift1140 r1 paired受理。元の拡大座標を Sum で厳密定義、tangent_map1140/tangent_action1140、liftOld_action1140（旧arm速度の零延長が旧tensorの文字通りの係数となり新商の全成分0）、quotient_action1140、full_actual_of_old_quotient1140 を受理。
RectangularH3.WidthStep.full_actual_of_old_quotient1140
  (s : A→ℂ) (v : FullRaw E A B C→ℂ)
  (hO : Function.Surjective (oldTangent1140.map (eval v)).mulVec)
  (hN : Function.Surjective ((quotientTangent1140 s).map (eval v)).mulVec) :
  Function.Surjective ((fullTangent1140 s).map (eval v)).mulVec.
これは同一rawで新商を先に生成し旧arm速度のみで旧tensor残差を補正する実元行列の合成。二つ別配置の貼付を排除する。source1191808a5138eff39c5943a21d2841e23ed661094351f10fe37aeec5f8089577、olean62a49fe427894f4eeee9be7410ea6121b8187030f02c35bfde2a6b001310a1a0、strict3.634s/2596204KiB audit1.979s/2547696 K3.210s/2248684、標準3公理。hO/hNは明示仮定でありGridSpan幅帰納の完成ではない。

## 最終集計（12:08:50、親への引渡し）
新規の公式除外はP48 BalancedExactの1領域、旧P47に真live (7,93312,93418;326769) を実供給し非空性も受理。親担当による実公式同値・fresh replayも受理。P49その他の親・他担当cutとは区別する。OUTER t9は r0-1 の正確なrank式を新規受理したが、合同・幅区間のScope定理P46NinthDrop1140と実領域GridSpanは未受理。t≥10を含むBalancedExact一般化は完成したが全OUTERを閉じたとは言わない。
角帯商は旧・新の共通原変数上の有限非零積、旧arm零延長の物理係数、同一点旧S+商→実元全射を受理。WidthRowActual r1は証明項自体に標準3公理以外がないことを確認したがwarningAsErrorで不受理、r2（不要simp引数一個を削除）は12:07:45投入済みでこの記録時点未起動。WidthTangentLift r1はpaired受理。幅帰納の最短次工程はrow actual r2受理→WidthRowCard + WidthRowZero、WidthPhysicalConormal + WidthRowReadback → WidthOldEdgeRead → WidthQuotientActual → WidthGlueExit/WidthGridStep → WidthBalancedEdges。原V24 §5.5–5.7の一方向不足枝（低高対応、確保辺、omega、一次成分(3)）は別途未証明。今回の13receiptはいずれも等しい4ファイルSHAを照合済み、ACCEPTANCE.tsvに実strict/audit/K時間・RSSとSHA。PENDING.tsvの未起動・不受理と受理票を明確に区別。失敗ログはDiagnostics、未提出Scope/P48ExactResidual1140草稿は次回候補。12:08以後新規投入なし。親の共有dispatcherは停止せず、既投入r2の結果がこの引渡し以後到着する可能性を明示する。Git操作・公式提出なし。
