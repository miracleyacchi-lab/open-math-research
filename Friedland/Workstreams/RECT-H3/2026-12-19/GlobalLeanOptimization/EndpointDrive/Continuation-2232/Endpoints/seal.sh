#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python - <<'PY'
from pathlib import Path
import json,hashlib
d=Path.cwd(); a={p.stem:p for p in (d/'log').glob('*.accepted')}
for p in a.values():
 for j in p.read_text().splitlines():
  h,f=j.split(None,1); assert hashlib.sha256((d/f).read_bytes()).hexdigest()==h
def rec(n):
 if n not in a:return '未受理'
 s,k=[json.loads((d/'log'/f'{n}.{x}').read_text().splitlines()[-1]) for x in ('strict','kernel')]
 assert s['exit']==k['exit']==0
 return f'厳格{s["wallSeconds"]:.3f}秒・独立{k["wallSeconds"]:.3f}秒、RSS {s["peakChildKiB"]:,}/{k["peakChildKiB"]:,} KiB'
result='RectangularH3.Backwards107.official_after_a17_last_2232 : H3Exact ↔ Ends scopeAfterA17Last2232' if 'OfficialA17Last2232' in a else '新規公式切断なし'
(d/'STATUS.ja.md').write_text(f'''# 22:32 公式残存域: P22からの適用
- 固定P22 : `H3Exact ↔ Ends scopeAfterA17Next62018`。過去のP21からやり直さない。
- (17,64,82;555) の厳密な P22 Scope + Cap: {rec('A17LastLive2232')}。
- 同じ旧割当の実接行列供給 `GridSpan 17 64 82 (expected 17 64 82)`: {rec('ThirdWingThinA17Part07')}。
- 現物理グリッドでの Valid の供給、累積根と3固定点のScope/Capの保持: {rec('OfficialA17Last2232')}。
- 結果 `{result}`。hitは a=17、b=64、c=82 のみ。
- 一般G9や補足の一般予算枝は別担当が検証。先行切断を再走せず、今回の有限作業を一般枝の代用にしない。監査は GENERAL-EXIT-AUDIT.md。
- 厳格M3350/22秒・独立17秒、warningAsError、同一guard、標準3公理。公式提出なし。
''')
PY
{
 sha256sum STATUS.ja.md INPUT-PINS GENERAL-EXIT-AUDIT.md replay.sh seal.sh
 find Source -name '*.lean' | sort | xargs -r sha256sum
 find log -name '*.accepted' | sort | while read -r f; do cat "$f"; sha256sum "$f"; done
 find log -type f \( -name '*.guard.tsv' -o -name '*.diagnostic' \) | sort | xargs -r sha256sum
} > SHA256SUMS
sha256sum SHA256SUMS
