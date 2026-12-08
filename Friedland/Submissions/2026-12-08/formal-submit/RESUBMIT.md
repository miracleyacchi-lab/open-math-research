# 再送用パッチ

9本の提出候補（4 reductions・5 proofs）を、`BATCH_MANIFEST.json` と同じ内容で復元するためのパッチです。**用途に合う一方だけ**を使用してください。両方を続けて適用するものではありません。

| パッチ | 適用先の基準 commit | 内容 |
|---|---|---|
| `against-main-71976a34.patch` | 公式 main `71976a34d7f9b77a3047a4973f67e497d3a0f2fd` | 9ファイル追加。新しく提出用 branch を用意する場合 |
| `against-pr-169348-8d17c3c1.patch` | 既存 PR #169348 の旧 head `8d17c3c15051e77a943e28d1aa026e2736fbb73d` | 8ファイル追加。既存の root reduction は同一内容のため変更しない |

適用先 branch の基準 commit と作業ツリーを確認してから、選んだパッチを `git apply --check --index <patch>` で確認し、`git apply --index <patch>` で適用します。実際の branch が既に更新されている場合は、先に9ファイルの有無とハッシュを確認してください。パッチには Lean ソースだけが含まれ、PR本文・タイトル・認証情報・個人設定・送信処理は含まれません。

## 確認済みの範囲

両パッチを、それぞれ正確な基準 commit を用いた別々の一時 Git repository に適用しました。`--check --index` と実際の `--index` 適用が成功し、適用後の**全9ファイル**の byte数・SHA-256・Git blob が元の `submit/evidence/BATCH_MANIFEST.json` と一致しました。既存 PR 用では、変更しない root reduction も含めて照合済みです。詳細とパッチ自体のハッシュは `RESUBMIT_VERIFICATION.json` にあります。

この検証では外部 API・ネットワーク・Lean を実行していません。個人の Git 設定を無効にした一時環境で検証し、認証情報を読取り・保存していません。

## 提出・受理状況

- 準備 commit `2798b6e7d162f7cd2a2a6a6f8cc101b94bb85b70` はローカル準備物です。9ファイルを含む head の正式提出先への反映は未確認のため、**未送信として扱います**。既存 PR のメタデータ変更だけでは9ファイルの提出になりません。
- [PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) は、2026-12-08 15:30 JST の確認で元のタイトル・本文・旧 head の1ファイルに戻り、open です。CLI 認証は完了しましたが、GitHub の server error・timeout・429 により新9ファイルの送信は完了しませんでした。再送前に最新の状態・head・変更ファイルを確認し、既存 PR を重複なく更新してください。最終記録は `PUBLICATION.json` を参照してください。
- 全9候補の静的 lint は合格しています。新しい公式ローカル検査は既存祖先の build fault で候補本体へ到達しておらず、**正式受理は未完**です。
- b85 の全文 standalone 実行は1,800秒で timeout しました。全文の検証成功、最終公理監査、独立 kernel replay は得られていません。個別の header・係数・support 補題の成功とは区別します。

実際の再送後も、GitHub 上の新 head と9ファイルの反映確認、公式 CI の受理結果をそれぞれ記録してください。パッチ適用とハッシュ一致だけで Lean の証明受理を主張することはできません。
