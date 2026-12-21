import pathlib,json,subprocess
s=pathlib.Path(__file__).resolve().parent.parent
a=json.loads(subprocess.check_output(['python3',str(s/'tools/accepted.py')]))
n=a['physical_cells']-6840
x=a['physical_modules']; c=a['canonical_rows']; rows=a['lower_rows']
allp={}
for m in x:
 for r in range(*m['rows']):
  allp.setdefault(r,set()).update(range(*m['marks']))
rn=next(i for i in range(66,120,2) if i not in c)
mn=next((j for j in range(12) if j not in allp.get(rn,set())),None)
where=f'行{rn}–{rn+1}の印{mn}からの未受理区分' if mn is not None else f'行{rn}–{rn+1}の成立済み成分を固定Uの行定理へ結合'
t0=sum(m['strict'] for m in x); t1=sum(m['independent'] for m in x)
(s/'STATUS.ja.md').write_text(f"""# BAND 20:18 継続（基準 5e6a34c）

固定実行列 U×R の三角条件だけを継続した。新規 {n:,} 物理成分を厳格 Lean・独立カーネルで受理し、累計 {a['physical_cells']:,}/14,400。完全行の定理は {len(c)}/120、必要な下三角の行定理は {len(rows)}/120（0–{max(rows)}）。必要な下三角成分は {a['lower_cells']:,}/7,260、残 {a['lower_unaccepted']:,}。以前スキップした上側1,080成分の再検証なし。次は{where}。物理成分の受理と固定Uの行定理の受理は別。GridSpan 13 13 95 135 と公式除外は未達。

66–67行前半の未受理6印区分の strict が22秒監視で終了したので、同一の実係数・テープを3印ずつに分けた。既受理の算術・係数は再走していない。新規物理成分のStrict合計 {t0:.3f}秒、独立K合計 {t1:.3f}秒（基礎算術と物理Entry、共有待ち・行結合を除く）。Lean 4.33.1、-j1 -M3350、既存41秒共有ガード、標準公理のみを維持。定理型・各計測はソースと log/、再開位置は AUDIT.json を参照。

M.2ルートは完成経路の計測短縮を示せていないため切り替えなかった。以前の既知メモリ超過は再試行しなかった。
""")
