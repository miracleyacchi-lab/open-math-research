# 正方H2：既存証明の忠実なLean化・提出を最優先する方針

ユーザー明示指示（2026-12-10/11 JST）。対象は `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2`（SQUARE-H2）。長方形H2/H3とは別。以下は正方H2の形式化・提出期間中に適用し、他問題の研究方針を変更しない。

## 最優先事項
- 既存の数学的証明原稿を正式な設計図として扱い、その実際の定義・仮定・論証・有限証明書・参照補題を忠実にLeanに移植する。ゼロから証明を考え直さない。原稿の正しさは独立監査とカーネル検証を経て判定する。
- 先に全体の証明コードを書く。個別CIを待つために他の独立な移植を止めない。検証失敗は実際のエラーを読み、対応箇所のみ修正する。
- 既存の係数、局所ブロック、核基底、行列証明書、算術スケジュール、格子構成、上流受理済み補題を再利用する。新係数の探索、全行列による再計算、同じ証明の別構成、不要な新規研究を原則禁止。保存済み係数しかない場合は、既存の検証アルゴリズムで必要な証明データを機械的に抽出してよい。再計算はLeanの証明証拠に必須、または確認された数学的欠陥の修正に必要な範囲に限定し、理由を記録する。
- 大規模証明書では元の局所分解と共有因子の整合性を維持し、必要な計算のみカーネルで検証する。計算が遅いことだけを理由に別証明を探索しない。既に検証された汎用チェックを再利用する。
- 実際に証明された範囲と形式化済み範囲を区別する。未検証原稿を受理済みと呼ばない。sorry、admit、追加公理、外部計算の結果を公理化する手法、検証条件の弱体化は禁止。
- 通常チャットの直接作業を続け、自動研究の実行に代替・委任しない。既存の自動研究もこの方針を読んで重複を避ける。スケジュール変更は行わない。
- 完了条件は、公式H2の正確な量化・係数上界を保持した無条件Lean証明の完成、厳密ビルド・カーネル再検証・公理監査、公式チェッカー成功、適切な公式提出。既存PR #227367 は保護し重複提出を避ける。

## 正準となる原稿と移植順序
| 範囲 | 原稿・根拠 | 形式化の入口 |
| --- | --- | --- |
| a=3,4 | 上流既証明と既存 ThreeSliceAllWidths / FourSliceReused | SquareH2Endpoint |
| 全偶数軸 | ../../Research/2026-12-09/even-grouped-closure/PROOF.md (blob fcffd906d85e795792037511c0d6faa8acfc74cc) | EvenAnalyticClosure, 既存の算術・局所証明 |
| 小奇数軸 a=9,11,13 | ../../Research/2026-12-07/odd-hyperplane-eleven-thirteen-closure/README.md およびそこから参照される旧原本 | SmallOddAnchorDispatch, SmallOddGridAnchors、HeadCoreFiniteKernel、DistinguishedGrid |
| 奇数 a>=15 全幅 | ../../Research/2026-12-09/odd-axis-complete-rank-strata/PROOF.md (blob b4599651be74c44b1c81be732c967e5feb382652) | OddFiniteIntegration, OddHeadScheduleIntegration, 既存のPair/Triple geometry, SatelliteRawIntegration |
| 一般幅2成長 | ../../Research/2026-12-07/assigned-square-parent-universal-border/PROOF.md (blob 8a13ad2749218954d25d2368d71983664490c57e) | UniversalSquareGrowth |
| 最終命題 | 公式 merged R1.H2.R2.H1.R1.H2.R1 (blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc) | SquareH2Endpoint, H2AnchorEquivalence |

最新main、検証ログ、正準原稿、個別の保存証明書の実データを照合する。古い原稿にある条件付き主張は明示的に追跡し、既に解消されたものを再研究しない。優先順位は、全体の無条件エンドポイントに残る前提（小奇数49基底の残り、11例外、大奇数のfar/nearの解析的不等式、各依存モジュールの実エラー）の消去。8/49等の件数はあくまで有限部分のソース候補数であり、H2全体の完成率ではない。新規記録は分類済みパッケージに保存し、競合防止・ストレージ・公式提出規約を維持する。
