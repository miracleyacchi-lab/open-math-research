import json,re,sys
from pathlib import Path
d=Path(sys.argv[1])
rec={}
for p in sorted((d/'log').glob('*.accepted')):
 n=p.stem
 logs=[]
 for k in ('strict','kernel'):
  log=(p.parent/(n+'.'+k)).read_text()
  ms=re.findall(r'^\{.*\}$',log,re.M)
  j=json.loads(ms[-1]); assert j['exit']==0
  logs.append(j)
 rec[n]=logs
def indices(t): return [i for i in range(11) if 'D8TerminalLocal'+t+str(i) in rec]
aa=indices('Arm'); cc=indices('Check'); ww=indices('Words')
print('# D8端点・終端選択腕の検証記録')
print()
print(f'- 元の実接行列 \x60case3aD8C1104 pairBasis mark436\x60 と選択腕 \x60selectedArm\x60 が一致した行: {aa}（{len(aa)}/11行、{57*len(aa)}係数）。')
print(f'- 小型の数値パック、マスク、桁境界を合格した行: {cc}。')
print(f'- 元のLean表から小型の局所表への文字通りの読み戻しが合格した行: {ww}。')
print('- 全11行の hArm: '+('厳格Lean・独立カーネル合格。' if 'D8TerminalLocalAllArms' in rec else '未完成。'))
print('- D8全体・公式除外: 未完成。fresh373/fresh374、B60の終端尾部、dim61=3と全先行物理carryをこの成果は供給しない。')
print()
print('各合格宣言の公理監査は propext, Classical.choice, Quot.sound のみ。')
print('以下の秒数は各検証プロセスの実測で、共有ガード待ちを含まない。')
print()
print('| モジュール | Strict s | Strict RSS KiB | K s | K RSS KiB |')
print('|---|---:|---:|---:|---:|')
for k, (ls,lk) in rec.items():
 print(f"| {k} | {ls['wallSeconds']} | {ls['peakChildKiB']} | {lk['wallSeconds']} | {lk['peakChildKiB']} |")
