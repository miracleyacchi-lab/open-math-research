# Friedland: H1 candidate submission and verification record

## 現在の状態

- 最終確認: 2026-12-08 18:31 JST
- 根の還元: [PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) はマージ済み。
- 今回の候補: 96 ファイル（還元25、証明候補71）。公式 static lint は全件合格。
- 公開 fork: [49a648823fd1aa9cb66de8886ac7da590f8af5f1](https://github.com/miracleyacchi-lab/open-math-agents/tree/49a648823fd1aa9cb66de8886ac7da590f8af5f1)、branch `submission/friedland-eight-candidates-20261208`。
- source-set SHA-256: `047ddc5b274bcf1ab0baa71cf62b115bdb8153fca86c3a542503d3ef60be0e8e`。
- 今回の upstream PR: 未作成（最終 readback で該当 PR を確認できていない）。
- 公式受理: 新候補0件、H1の正式受理は未完。H2の4子命題は未証明。
- b85 の選択された検査結果: `full_standalone_passed`。詳細は VERIFICATION.json の範囲付き記録。

## H1の意味と今回の成果

対象の H1 は全ての `m >= 7` に対する `7 × m × m` の有界整数因子による
複素接空間の全射性である。`r = ceil(7*m*m/(7+m+m-2))` と
`D = 2*(7*m*m)+1` を元の定義のまま使い、因子はテンソルに先立って固定する。
有限入力 s7/s8/s9/s10、b10、b28、s28、b85 の各対象に候補となる完全な依存鎖を
用意した。s28 は同じ固定因子の GF(2) 上の5,488基底行を64葉へ分割し、全行を
集めてから親で複素数体へ移す。部分的なGF(2)逆像から複素逆像を主張していない。

候補源の存在、厳密なPython計算、局所Lean成功、公式受理を区別する。
H1全体は必要な候補が公式検査を通った場合に限り閉じる。非seven領域のH2に
残した4子命題の証明は含まれず、Friedlandの全予想を解いたとは主張しない。

## 保存物と検証

96候補の全ファイル名・型・byte数・SHA-256・Git blob・公開URLは
`BATCH_MANIFEST.json`、全依存関係と検証記録は `VERIFICATION.json` に保存した。
H1_STATUS_AUDIT の全文と構造化版、一般の体移行、b10/b28の条件付き代数検査、
s28の数値・Lean部分検査、選択されたb85の結果も、実際の範囲を保持して埋め込んだ。
bridge単独の成功や一部の行の成功を、64葉・親還元・H1全体の成功へ拡張しない。

`files/` にある旧9源は不変の歴史資料であり、今回の96源と同一ではない。
今回の源は上記forkの確定commitで公開保存されているため、研究repoへ二重コピー
しない。旧8版・旧9版の記録は各JSONの `historical`、旧Markdown全文は
`PROVENANCE.json` の `historical_document_snapshots` に明示的に保存した。
RESEARCH_CI.json と RESEARCH_PREFLIGHT.json は以前の研究moduleの検査であり、
今回の提出への正式受理ではない。

提出本文は `PR_BODY.md`、題名は `PR_TITLE.txt`、再開方法は `RESUBMIT.md` を参照。
この記録を準備するスクリプトは外部投稿も研究LEDGERの追記も行わない。
LEDGER_ENTRY.md は根担当が最新LEDGERの既存prefixを保って追記するための本文である。

## 一次資料

- [Left to Solve join protocol](https://lefttosolve.com/join)
- [CONTRIBUTING.md](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md)
- [VERIFY.md](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)
- [元の研究源1025738f](https://github.com/miracleyacchi-lab/open-math-research/tree/1025738f3b29c3ba53e7357279ec0fe02ca19f83/Friedland)

7×9×9の既存証明は @kaceymon の PR #53827 / #53549 / #53400 / #53183 と
親還元 #36794 の成果を帰属付きで再利用する。詳細なリンクと出典は提出本文にある。
