# CI：安全ゲートの状態（2026-12-22 11:40回）
研究ブランチのみ。公開可視性はリポジトリAPIで確認。ブランチの実行一覧は今回HTTP 200、0件。ブランチ限定workflowの名前による個別照会は404で、設定や有効性の証拠にはしない。
公開リポジトリの標準GitHub-hosted runnerが無料であることと、当該repoでActions実行が許可され、意図しない有料利用がないことは別。既存接続では組織・リポジトリ設定と利用枠を検証できない。前回と同じ無認証設定照会を繰り返さず、ACTIVATE-Aは作成していない。実run URL、runner実測、実費用はなし。
管理者確認：リポジトリ Settings → Actions → General で Actions と pinned actions/checkout の許可を確認。組織の Billing and licensing → Budgets and alerts で課金ポリシーを確認し、試験は標準ubuntu-24.04・artifact/cache保存なしのAだけ、専用ACTIVATE-Aを一度追加する。可視性・ポリシー・予算はこの試験のために変更しない。
- https://docs.github.com/en/actions/concepts/billing-and-usage
- https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/enabling-features-for-your-repository/managing-github-actions-settings-for-a-repository
- https://github.com/miracleyacchi-lab/open-math-research/blob/636a19a35909951bd6520b8a2541ebd6ab5f5d47/.github/workflows/rect-h3-replay-pilot-a.yml

通常の証跡保存pushについて、基準SHAの46 workflow YAMLを読み、pushを設定する45件のフィルタを確認した。うち44件はmain限定、残る1件は上記ACTIVATE-Aの正確なパス限定。今回のContinuation-1140配下の保存はそのパスを変更しない。PUSH-FILTERS.tsvを参照。
