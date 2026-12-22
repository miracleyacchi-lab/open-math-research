# GitHub Actions：原証明の最小パイロット
対象は研究ブランチのみ。公開リポジトリ、標準ubuntu-24.04の計算が無料であることを公式資料で確認。可視性はAPIの実測がpublic。該当研究ブランチの既存実行履歴は照会時0。既存 lean-check.yml は提出用集約をビルドし Actions cache を書くため、本件の限定試験には流用しない。mainにも研究基準コミットにも rect-h3-foundations.yml の現行ファイルはなかった（Actions一覧の登録履歴はactive）。
設定APIの未認証アクセスは401。接続アカウントのリポジトリ上の役割adminと、接続トークンのActions設定参照・起動権限は別。CLIの認証情報はなし。組織のActions許可、利用枠・課金防止を実測できておらず、実行を起動していない。ACTIVATE-Aを作ることもしていない。
 
## A：既受理原本1件の移植だけ
ThirdG8RankDP0027のソース・原受理票・厳格/独立原ログをそのまま保存した。研究依存なし。Lean公式配布物のSHA-256、Mathlib Git SHA・依存manifestとlean-toolchainのSHA、2103標準モジュール・6309オブジェクトの正確なSHAを照合してから原ソースを厳格22秒・名前付き公理監査22秒・独立17秒で検証する。ローカルでこの受付済み定理は再証明しない。独立カーネルと公理一覧が正常でもCI受理とローカル受理は別。生成物を自動採用しない。
workflow.review.yml は内容審査用の同じYAML。配置先 .github/workflows/rect-h3-replay-pilot-a.yml は研究ブランチのみ。専用 ACTIVATE-A の追加pushにだけ反応する。GitHubのworkflow_dispatchはdefault branchに同ファイルが必要なため不使用。登録・実行・課金は区別する。設定管理者がポリシーと予算を確認できた場合に限り、配置済みの研究ブランチに ACTIVATE-A（内容は基準SHAだけ）を追加すればAを1回起動できる。main・PR・既存workflowに触れない。
標準runner以外は選ばない。contents read、checkout v4.2.2 の固定コミット、トークン永続化なし、GitHub Actionsのartifact/cache書込なし。公式のLean・Mathlibはダウンロードのみ。run/attempt/commit・各相・RSS・df/du・ハッシュを標準ログへ出す。jobのGitHubページで準備待ちと実行時間を分ける。ランナー容量は実起動まで未測定。
 
## B：G9の未受理原本（A受理後のみ）
資料は ThirdG9StepBEvenWidePure1034（厳格OOM、3,447,668 KiB、独立未起動）と、同じ特殊費用を狙う細分版 ThirdG9NativeWideSpecialActualPay1034（whnf 200,000 heartbeats、21.493s、2,538,808 KiB、独立未起動）。ソースは無変更で保存。後者は既受理R4の再走ではない。
細分版の同一LeAN_PATHからヘッダで選択を展開した pilot-B.closure.tsv は研究125点、標準境界38点。研究119点には選択バイトと対応する現地原受理票があり、旧1312の6点は現地で原受理票との一致を未確認。これは6数学的欠落という意味ではない。原アーカイブ・ログとの対応が確定するまではBを起動しない。重複した47,450,464バイトの研究オブジェクトはここに複製していない。A実受理・B正確な原閉包確認後にだけ、CI別プロファイルを記録した上でBへ進む。
 
## 一次資料
- https://docs.github.com/en/actions/concepts/billing-and-usage
- https://docs.github.com/en/actions/reference/runners/github-hosted-runners
- https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#workflow_dispatch
