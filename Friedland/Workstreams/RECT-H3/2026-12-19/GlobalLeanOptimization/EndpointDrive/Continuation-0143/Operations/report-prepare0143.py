from pathlib import Path
import json,datetime
R=Path.cwd();P=R/'h3-publish-0143';O=P/'Operations'
d=json.loads((R/'h3-root-0143/REPORT-INPUT.json').read_text())
jst=datetime.timezone(datetime.timedelta(hours=9))
def ts(s):
 try:return datetime.datetime.fromisoformat(s).astimezone(jst).strftime('%Y-%m-%d %H:%M:%S JST')
 except:return str(s)
out=['長方形H3 Lean化 2026-12-23 01:43 継続・報告全文（UTF-8）','【直前の指示からの全発言】']
h=d['hist']
for m in [h['message'],*h['after']]:
 out.append(ts(m['sent_at'])+'　'+('ユーザー' if m['author']=='user' else 'dot')+'\n'+m['content'].get('text',''))
out.append('dot 最終報告\n'+d['final'])
if d.get('instruction'):out.append('【ユーザー添付指示全文】\n'+d['instruction'])
out+=['【実行記録・詳細】','基準SHA '+d['base'],'保存SHA '+d['sha'],'固定資料 '+d['url']]
for f in [P/'STATUS.ja.md',P/'OfficialReplay/NEXT.ja.md',*sorted((P/'OfficialReplay').glob('P*-RESULT.md')),O/'MEASURED-SUMMARY.txt',P/'Audit/CANONICAL-13-LATEST.ja.md',P/'Audit/REDUCED-LEAF-TYPES.lean',P/'Audit/BAND-COMPACT-MEASURED.tsv',P/'Audit/COMPACT-KERNEL-AUDIT.ja.md',P/'Audit/DECLARATION-TYPES.txt']:
 if f.exists():out.append('【'+str(f.relative_to(P))+'】\n'+f.read_text())
out.append('【受理票・時間・SHA（正確な全行）】\n'+(P/'METRICS.tsv').read_text())
out.append('【遠隔保存】\n'+d['url']+'/FINAL-SAVED-SHA256SUMS\n'+d['url']+'/METRICS.tsv\n'+d['url']+'/Operations/TICKET-STATUS-0143.json\n'+d['url']+'/OfficialReplay/NEW-OFFICIAL-ROOT.lean\nソース/olean/strict/audit/Kの原票と入力SHAは各封印・現selected closure archive・過去固定archiveのcustody表に収録。')
if d.get('checks'):
 out.append('【最終コミット遠隔読戻し】\n'+d['checks'])
path=R/'長方形H3_20261223_0143_報告全文.txt'
path.write_text('\n\n'.join(out)+'\n',encoding='utf-8')
print(path,path.stat().st_size)
