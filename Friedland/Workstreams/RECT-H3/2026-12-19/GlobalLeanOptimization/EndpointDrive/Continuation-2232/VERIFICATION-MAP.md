# 読出し順（再計算不要）
1. `STATUS.ja.md` と `Audit/RESIDUAL-MAP.ja.md` が現行根・新しい公式切断と残存義務を示す。紙面は `Audit/V18-DEPENDENCIES.ja.md`。数値検算はその節の明記した用途以外に使わない。
2. `ACCEPTANCE.tsv` は今回の両相受理のソース・oleanのSHA-256、純時間、ピーク、印字された公理を集約。各receiptから厳格と独立原ログが同じソースとobjに対応することを `audit-checkpoint.py` で読み取りのみ照合。旧受理済みファイルの再実行はしない。
3. `ARCHIVE-SHA256SUMS` は各完全アーカイブを拘束。GitHub上に .partNN がある場合は番号順にバイト結合し、元のSHA-256と一致してから展開。ソース生成-only・厳格失敗・独立未実施のファイルは受理台帳に含めない。
4. 将来の通常再開: 各担当の再生手順と既受理オブジェクトのハッシュに従う。Lean4.33.1, -j1 -M3350, warningAsError, strict22秒・独立17秒、同一guard/4450000 KiB。ステージと公式統合は同じ受理品を使う。GitHub研究ブランチのみ、公式提出・PRなし。
