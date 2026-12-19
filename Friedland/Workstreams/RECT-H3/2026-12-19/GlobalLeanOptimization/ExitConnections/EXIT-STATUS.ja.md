# 第4版の出口接続：検証結果と残り

第4版および既存の検証結果は変更しない。以下は試験と引継ぎ資料。公式提出・担当変更なし。

## 狭幅3欄、Middle、child
- `MidSplitPermCases.lean` の原本は未回収。旧 SHA-256 は `0fee6b3f72b9a8c573c067350ce09d72e27aa5c4f02c242c3c28ad7f1d657a93`。代替候補は4 import、514バイト。 `Strict.ordered₂` で 0<c。 `Or` の各枝を同じ `grid_list` と `verified0/1` に渡す。独立の切出し型試験は厳格Leanで通ったが、実4 importの置換ファイルの再生とは区別する。
- 置換自体の推移依存は94モジュール（置換を含む）。93ソースすべてが旧ハッシュと一致し、既存オブジェクトで再利用できる4件は再利用。別に、Middle一式は旧manifestの893ソース（平文361、tar 366、gzip 166）を回収した。歴史的な894全体を実装し直すのでなく、既存ソースを再生する。元の `PaperOrder126` 単体静的走査でも第三ギャップ群を含む約424モジュールに達したため、統合の型試験をそこから分離した。
- `ParametricMiddleRoutesProbe`、`ParametricLiteralProbe`、`ParametricPaperOrderProbe`、`ParametricChildMiddleProbe` は、既存の分岐・量化・子の4除外・右端圧縮を保ち、第三ギャップの処理だけ `hThird` として分離。厳格Lean・独立カーネル済み。条件付き出口は `reference_child_of_narrow_and_residual_probe`。狭幅3欄はここでは引数、残る10欄は `PaperRows tail child`、第三ギャップの例外述語は `tail`。したがって子を無条件に証明したことや、元の `PaperOrder126` を実 import したことにはならない。
- 既存側へ戻す最小版は `ExactMiddleChild.draft.lean.txt`。入口は `PaperOrder126`、`MidLowerResult`、`NarrowFinal28`、`U35Final`。各 `SpanAt` の供給元を余分な型変換なしで Middle に渡す。第三ギャップ供給元は固定 `third_gap_except_tail107`、残る仮定は `PaperRows child` だけ。この元の import での新規合格は未確認。

## PROJECTIVE
- `capacityP_max_exact`: 三つのcutは各容量に単調。各枠で `δ_max=a-max d ((k-q_j)*(d-1)+1)` が最大。局所加法上限を保持するので、負の上限が自然数差で0になることを有効な枠と取り違えない。
- `maxCapacityP_iff_quotas`: 既存 `QuotasP` との必要十分性も厳格Lean・独立カーネル済み。逆は `δ=p+u`、二つの需要と有限和の単調性。これで既存の割当条件から新しい `CapacityP` に渡る不足を解消し、最適なδの探索も不要。未回収の旧 `CapacityP` 定義と同じだという主張ではない。原稿の算術表から各cutを全PROJECTIVEで出す処理は別。
- `ProjectiveActualFormatProbe` は厳密な許容形式 (25,100,1437)、E=197、k=3、d=2、q_j=2 で全100除外添字のcutを実際に供給。実数上の108の `ProjectiveDescended` と142の密度・枠同値の入口まで厳格Lean＋独立検証。142の `MarkedState141`、同じ基点のrank/余法線、143の微分・費用はこの結論に含まない。
- 142で原本未回収の `ProjectiveNormalizedFrame142` の最小候補は、公開の `ProjectiveClearedRecordOpen142` と現存する `ProjectiveAlignedRecordWitness142` を再利用する。den = δ·det N, num = δ²·adj(N)·section、δは二つのnormalizerのdetの積。評価と積・adjugate・detを交換する。全依存での142・143再生は別。旧 `ProjectiveNumerical` の置換および108の既存成果は保持した。

## ElevenCore、CORE_FANS
- Elevenの詳細は独立した [ELEVEN-ACTUAL-HANDOFF.ja.md](ELEVEN-ACTUAL-HANDOFF.ja.md)。605の基点と、558から辿る550（297・549）の基点で、同じ `m,C,ρ` の係数が一意であることを厳格Lean＋独立検証。実曲線・一般局所切断を再実装しない。561のa=11版を共同記録への入口とし、同一実商での Eleven 固有のファイバー上界と最後の費用矛盾だけを残す。CORE_FANSの幅仮定がある614を流用しない。
- `CoreFanReadSectionsActualProbe` は実558と629で同じseed、Q、dZからhRead、hSections、移動下界を同時に供給し、厳格Lean＋独立カーネル済み。値域への所属を新規の入力にしない。径方向の包含から双対写像の像に入ることを示し、629の `none` owner で物理残差を読む。実基点のrank/max、支え、交差幅、hFlag等は引数。595の同じ実フレームの座標化と、596の所有セルの変分の構成は別。

## BRAIDとその他
- BRAIDの `BraidActualConnectors` の4補題は厳格Lean＋独立カーネル。固定射影、埋込み容量、実速度の普通行で全線形和に戻す操作、異なる第三スロットでの単射を分割した。別の数値再計算では (25,100,185) は全25受信先で分離型（CUBEROOTを必要としない局所形）、(25,102,180) はq=1型、(25,248,357) はparkingを伴うq≥2型。これにより全ケースをq=1理論へ送らない。CUBEROOTとG52Bの難しい局所階数、物理J/Cと正規化後の (hrows,hzero) は未証明の入力として残る。
- UPPER47：前回のHIGHER費用の算術接続を維持。今回のEleven/COREの同じ実点での微分下界は、HIGHERにそのまま全域輸送したとはしない。MARKED、INTEGER_CONTACT、CONCENTRATIONは別。
- largeFirst：corrected stationary、`FourierActualWord132` の同一配置入口を維持。閾値だけで actual profile を供給できたとはしない。
- early・firstAxes：`ThirdPhysicalTable105` Checked版固定、第三ギャップの既存通過域を再利用。今回の `hThird` を条件にした試験は新規被覆でない。SIX_ONE の物理receiverは別。
- smallDeficit：`SmallDeficit87.exact_split` の短軸・低欠損を優先。LongSecond/Third は元の幾何の入口に接続する。今回その全域は再生していない。
- smallWide・outer：従来の wide/divisibility と `OuterNearReceiverFrame59` の実射影を維持し、数値安全域・接触費用を物理入力と区別。今回この二欄の出口を新しく閉じたわけではない。

## 再現と完了基準
Lean 4.33.1。元の固定依存を `LEAN_PATH` に置き、単一ジョブで `lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean`、続いて `leanchecker -v MODULE`。 `#print axioms` で `sorryAx` 等なしを確認。配布した試験ソースの拡張子は、研究の本番モジュールに自動追加されないよう .lean.txt。試験成功と全13欄、歴史的ログと新規カーネル検証、主張の条件付きと既知入力での具体化を分ける。公式の時間・サイズ上限への適合は未測定。

## CENTERED の実形式再生
- 代表 (25,77,159; r=1182) の原典 `centered.py` を固定し、同じ25個の mask と tail、および4種類の順列配列を生成した。生成器は信頼しない。Leanが `rowPass` と demand を各受信先ごとに検査する。元の `Plan` の chart と全受信先の数値guardは厳格Lean・独立カーネル済み。受信先0の容量・支払いも両方済み。
- 25受信先を一括計算する試験は同じメモリ上限で失敗した。1受信先1モジュールに分割した。とくに受信先0は strict 4.429秒、peak 2,037,512 KiB、独立 5.624秒、peak 1,804,912 KiB。これは28,335形式の測定値でも、完成時間の見積でもない。
- `CenteredPlanG0BridgeAudit` は供給済みの受信先0の証明を実 `Plan.paint` に結び、残24件を条件とする出口の試験。 `CenteredPlanBridgeAudit` は全cap、demandを供給する案で、 `grid_of_numerical_masks` の実import再生を待つ。コピーされた raw 式の一致は実Plan bridgeの等式に依存し、全 `GridSpan` の合格を主張しない。

## この版で新たに通った二つの接続
- `ProjectiveNormalizedSurvivorProbe` を再確認：評価インターフェースの公開宣言を明示的に写した分離試験で、実際にコンパイル済みの108をimport。代替の分母消去と、本文を変えていない既存 `aligned_normalizedRecord_recovers142`、`concrete_descended_record_witness142` が厳格Lean・独立カーネル済み。元の142の実標点・実商の証人まで。分離試験は同名の宣言を持つため、実141と一緒にimportする成果物ではない。 `ProjectiveDescendedContact142` に向けた41モジュールの元のimportの再生は別。
- `CoreFanFactorActualProbe`：558/629で実際に供給したhRead/hSectionsから `VerticalExactProbe` を通し、物理商への因子上で同じ移動階数と費用下界を得た。 `Matrix.mulVecLin_apply` と `Matrix.toLin'_apply` で実行列と線形写像を揃える。581を丸ごとimportする最初の試験はメモリ上限で停止した。 `VerticalFactorSurjProbe` は同じ双対同型をmathlibの `range_dualMap_eq_dualAnnihilator_ker` で作る薄い入口（因子本体の再実装なし）。分割後、厳格Lean 5.595秒、3,342,532 KiB、独立カーネル 3.098秒、2,887,088 KiBで合格。595のsplit frameの実供給と596のhVertは未合格。
