#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python - <<'PY'
from pathlib import Path
import json,hashlib
d=Path.cwd()
accepted={p.stem:p for p in (d/'log').glob('*.accepted')}
for p in accepted.values():
 for j in p.read_text().splitlines():
  h,f=j.split(None,1)
  assert hashlib.sha256((d/f).read_bytes()).hexdigest()==h, f
def facts(n):
 if n not in accepted:return '未受理'
 s,k=[json.loads((d/'log'/f'{n}.{a}').read_text().splitlines()[-1]) for a in ('strict','kernel')]
 assert s['exit']==k['exit']==0
 g=[]
 for p in sorted((d/'log').glob(f'{n}.*.guard.tsv')):
  data={a:float(t) for a,t in (l.split('\t') for l in p.read_text().splitlines())}
  if set(data)=={'queued','acquired','released'}:
   g.append(f'{data["acquired"]-data["queued"]:.3f} / {data["released"]-data["acquired"]:.3f}')
 return f'厳格{s["wallSeconds"]:.3f}秒・独立{k["wallSeconds"]:.3f}秒、RSS {s["peakChildKiB"]:,} / {k["peakChildKiB"]:,} KiB。guard待・保持（秒）: '+', '.join(g)
target='OfficialA17Next62018'
result='RectangularH3.Backwards107.official_after_a17_next6_2018 : H3Exact ↔ Ends scopeAfterA17Next62018' if target in accepted else '新しい公式切断は未受理'
(d/'STATUS.ja.md').write_text(f'''# 21:23: P21の直接消費・A17 Part06
- 起点は受理済みの `RectangularH3.Backwards107.official_after_a17_next5_2018 : H3Exact ↔ Ends scopeAfterA17Next52018`。
- 19:20祖先上の現行形 `Scope/Cap` の端点 (17,61,79;529)、(17,62,80;538)、(17,63,81;546): {facts("A17NextLive62018")}。
- 元の固定割当の実接行列 `GridSpan` 供給（`ThirdWingThinA17Part06`）: {facts("ThirdWingThinA17Part06")}。
- P21実Scope/Cap・既存3固定点の搬送・累積公式同値（同じ検証単位）: {facts(target)}。
- 結果 `{result}`。候補hitは `a=17 ∧ 61≤b ∧ b≤63 ∧ c=b+18` のみ。祖先のCase 3a・広幅平方根・t=0・先行A17切断も保持。一般G9・b=64・他の有限点への拡大なし。
- 既受理のP21合成か以前の実接行列は再検証しない。新しい具体的な3端点以外の検証は追加しない。別の一般出口の型と既存切断との重複は `GENERAL-EXIT-AUDIT.md`。
- 標準3公理、-j1 -M3350、warningAsError、厳格22秒／独立17秒・同guard。公式提出なし。
''')
PY
{
 sha256sum STATUS.ja.md INPUT-PINS GENERAL-EXIT-AUDIT.md replay.sh seal.sh
 find Source -name '*.lean' |sort|xargs -r sha256sum
 find log -name '*.accepted' |sort|while read -r f; do cat "$f"; sha256sum "$f"; done
 find log -type f \( -name '*.guard.tsv' -o -name '*.diagnostic' \) |sort|xargs -r sha256sum
} > SHA256SUMS
sha256sum SHA256SUMS
