#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python - <<'PY'
from pathlib import Path
import hashlib,json
o=Path.cwd(); a={p.stem:p for p in (o/'log').glob('*.accepted')}
for p in a.values():
 for l in p.read_text().splitlines():
  h,f=l.split(None,1); assert hashlib.sha256((o/f).read_bytes()).hexdigest()==h
def fmt(n):
 if n not in a:return '未受理'
 x,y=[json.loads((o/'log'/f'{n}.{k}').read_text().splitlines()[-1]) for k in ('strict','kernel')]
 return f'厳格{x["wallSeconds"]:.3f}秒 / 独立{y["wallSeconds"]:.3f}秒；RSS {x["peakChildKiB"]:,} / {y["peakChildKiB"]:,} KiB'
base='RectangularH3.Backwards107.official_after_higher_static_budget_2018 : H3Exact ↔ Ends scopeAfterHigherStaticBudget2018'
last=max((p for p in [5,6] if f'OfficialA17Next{p}2018' in a),default=None)
new=(f'RectangularH3.Backwards107.official_after_a17_next{last}_2018 : H3Exact ↔ Ends scopeAfterA17Next{last}2018') if last else '追加公式切断なし'
(o/'STATUS.ja.md').write_text(f'''# A17 第三ギャップ、現行根への直接接続

- 起点: `{base}`。19:20のCase3a高欠損、広幅平方根と既存の閉包を維持。今回の起点にt=0まで実消費。
- b=58–60, c=b+18（R=503,512,520）の旧19:20実Scope/Cap: {fmt("A17NextLive52018")}。既存割当の実接行列GridSpan: {fmt("ThirdWingThinA17Part05")}。t=0非交差と公式切断: {fmt("OfficialA17Next52018")}。
- b=61–63, c=b+18（R=529,538,546）の旧19:20実Scope/Cap: {fmt("A17NextLive62018")}。既存割当の実接行列GridSpan: {fmt("ThirdWingThinA17Part06")}。t=0非交差と公式切断: {fmt("OfficialA17Next62018")}。
- 公式同値: `{new}`。公式合成に通った幅だけを除外し、scopeの生存・未合格ソース・実GridSpanを区別。
- t=0との非交差は `deficit ≤ 2*L` を利用。初回live論理は未展開の `Decidable` エラー（診断保存）、数学的却下ではない。既存の有効式・データは変更していない。
- `Cap full` を最初の `afterHit` が保持するので、現在残存する点を同じ幅のより大きい c から同一階数のみで新たに切ることはできない。新しい幾何の `Valid` を直接消費。既存CENTERED7幅・bandCheapは公式根祖先から重複適用しない。
- 公理は各厳格ログ。Lean4.33.1・M3350・厳格22秒・独立17秒・共有guard floor維持。公式提出なし。
''')
PY
{
 sha256sum STATUS.ja.md INPUT-PINS IMPORT-SUMMARY.md replay.sh seal.sh
 find Source -name '*.lean' -type f | sort | xargs -r sha256sum
 find log -name '*.accepted' -type f | sort | while read -r f; do cat "$f"; sha256sum "$f"; done
 find log -type f \( -name '*.diagnostic' -o -name '*.guard.tsv' \) |sort |xargs -r sha256sum
} > SHA256SUMS
sha256sum SHA256SUMS
