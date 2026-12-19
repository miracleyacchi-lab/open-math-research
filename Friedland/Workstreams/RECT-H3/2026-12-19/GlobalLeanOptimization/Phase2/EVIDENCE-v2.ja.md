# 第2版の証拠索引・未照合表

## 照合範囲
公開6版の6,260 Lean blob を Git オブジェクトとして重複排除して読み、署名候補を抽出。1,056 blob が GridSpan / SpanAt / H3Exact の文字列による候補に入った。これは宣言の正確な結果型をパースした件数でも独立K合格件数でもない。`evidence-anchors.tsv` は主要候補に対し exact Git blob＋SHA256＋版とパスを記録。`REVIEWED-TYPES-v2.ja.md` はそこから実際に追加確認した主な定理ヘッダ・source/log SHA・リンクを抽出。字面の一致のみのログは候補欄に留める。過去コミットは depth を増やして Wave36 系22、Eleven の直近8を確認、他に item4 計画枝と main から主要履歴を参照した。`selected-history.tsv` は RECT-H3 に限定して取得できたログであり、全公開枝の祖先の完全な列挙ではない。

### V₂ に追加できる K の入口
- **全域への選択ゲート**：`WideFinal29.integral_middle`（b∣r）、`WideBackFinal30.integral_third`（c∣r）、`WideAllRates36.arbitrary_rate`、`all_rates`、`rate_progression`、`WideCriticalRates36.canonical_cutoff`／`window_grid`、`WideHighRates36.high_rates`。数学条件は別々の exact 型で審査。generic divisibility は local tangent rank とは異なり GridSpan を返す。Canonical cut と High rate は同じ既約分母から計算できるが、幅条件は置換しない。
- **低欠損**：全域 `Boundary.strict_terminal_grid` は第1版の既知と同一。`LowDeficitLift127.actual_grid_through_penultimate` は E≤L+1。E≤L+6 の `Early45Terminal.strict_through_sixth` は当該直接の独立ログ未照合なので L の候補。次のターンで K* の usage/pin と別ログを合わせる。
- **early**： 第3ギャップの `ThirdThinRemainder109.third_gap_thin_remainder_grid109`（`ThirdThin107` と (r mod c)L≤r(L+c)−abc）、`ThirdFiveGapComplete106`、`SixAllGapThree105`、`EightAllGapThree104` の各 a 固定全幅。既存有限カタログとの重複は加算しない。
- **large**：`PencilGrid39.pencil_grid39`（25.09s/2,270,568KiB の replay）、`MixedTerminal40.balanced_grid40/tall_layers40`（同一の terminal 39.59s/2,009,816KiB replay）、`FlagBand34.strip_grid34/ratio_grid34`（3.76s/2,637,624KiB replay）。`PaidTerminal35.paid_grid35` の追加条件は CubicWindow33 と支払いの不等式、近縁 near_clean の一部は horizon と重複するので単純加算しない。
- **追加端点候補 L/K***：`UniformGlobal.long_of_either_divides` の a∣r 側、`WideAllThird35.denominator_le_four` の全域終端、`Boundary.Matching.grid_of_matching_budget`、`ShortPencil.Wide.grid_budget`。区間算術では候補を含めるが、固定提出 pin の独立再生前に全体を K と表現しない。
- **条件付き geometry で V₂ の点には入れない**：`CenteredPairedCounts151`（strict 2.443s/3,060,068KiB、独立 2.638s/2,660,524KiB の記録）、`CenteredBudget149`、`CenteredAcceptedPlan`、`Split186`、`CoreFanGridTerminal206`、`ProjectiveDescendedContact142`。`CenteredAcceptedPlan` は Draft blob `65deffe118a1adc4bf4846856acb7dec006d6080` と Checked blob `1880dd8c17733089c2bede9a203195ad6a5265a1` が異なる。チェックログを Draft の証拠として流用しない。
 
`upper47_census.py` の対象は a=25..47, a≤b<4a, c≥2L−5, c<Upper, E>3b。r の連続区間ごとに最大の既知 d を記録し、d 以下をすべて射影で被覆する。その前後の個数は暫定の4ゲートの**部分和に対する厳密計数**であり他の出口を含まない。BRAID の既存再生は 993,694 区間、13,092の単純 group shape、16,137組の return tuple。CENTERED paired の再生は983,129 packet 呼出・7,145形状（yを除く）。型付き reader の再利用幅であって、形状を数えただけでは被覆証明にならない。

## 取得・独立照合できなかったもの
| 対象 | 確認済み | 欠落・今後必要 |
|---|---|---|
| `ElevenUpperFlankStepB1.lean` | 別チャットにコード本文あり。`markMatrix_generic_full_rank`, `exists_dualGaleMatrix`, `generic_dualGale_of_markMatrix` の狙いを確認。 | 公開 ElevenCore tip 44444ad2… にはない。統合コンパイルとKなし。公開版への転記は行わない。 |
| `ElevenGaleRestrictedDifferential.lean` / `ElevenGaleSupportDifferential.lean` | 別チャットの SupportDifferential 案と指摘を確認。 | RestrictedDifferential の固定完全 source と両者の連続する依存 pin/K を回収できていない。SupportDifferential の出力は途切れ、制限像の包含・実 rank 近傍ガードに修正が必要。 |
| `ElevenUpperFlankStepB2Completion.lean` 相当の草稿／`ElevenGaleCorrectedKernelCurve.lean` | 草稿と別チャットの audit の記述。 | 対象を w=0 にしてしまう仮定を除いた実降下、`hX_compat` を前提にしない結果、固定 source と K が必要。具体名に揺れのある B2 草稿は関数名 `dualGale_liftToP_surjective_of_rightInverse` で照合。 |
| CORE_FANS の `CoreFanOfficialAllRows346`、619/625 系統 | ソース／最新の局所部分の公開入口。 | 同じ pin の全列 semantic readback の K、h=q/q+1 で同じ実商の条件を閉じた terminal が未取得。メモリ例外草稿を V₂ に入れない。 |
| PROJECTIVE、UPPER47、largeFirst の残り | 実接触恒等式、有限算術表、いくつかの terminal。 | 142 の hDense を満たす無条件の compiled proof、実集中・交差 charge、actual-profile の全枝 K は未確認。数値表のログはそれらのログではない。 |
| 旧・別環境の全履歴 | public branch 主要 HEAD と取得した浅い祖先、公開アーカイブ blob、別チャットで確認可能な本文。 | 公開されていないローカル履歴やログ、全6,260 blob の formal statement＋transitive import＋K の照合はまだない。無いことは断定しない。 |

別チャットのリンクや本文、環境固有の情報は公開しない。この索引は公開リポジトリ上での再現可能性の境界を示す。
