from pathlib import Path
import json,datetime
R=Path.cwd(); P=R/'h3-publish-0058'; O=P/'Operations'
d=json.loads((R/'h3-root-0058/REPORT-INPUT.json').read_text())
jst=datetime.timezone(datetime.timedelta(hours=9))
def ts(s):
 try:return datetime.datetime.fromisoformat(s).astimezone(jst).strftime('%Y-%m-%d %H:%M:%S JST')
 except:return str(s)
out=['長方形H3 Lean化 2026-12-23 00:58 継続・報告全文（UTF-8）','【直前の指示からの全発言】']
h=d['hist']
for m in [h['message'],*h['after']]:
 out.append(ts(m['sent_at'])+'　'+('ユーザー' if m['author']=='user' else 'dot')+'\n'+m['content'].get('text',''))
out.append('dot 最終報告\n'+d['final'])
if d.get('instruction'):out.append('【ユーザー添付指示全文】\n'+d['instruction'])
out += ['【実行記録・詳細】','基準SHA '+d['base'],'保存SHA '+d['sha'],'固定資料 '+d['url']]
for f in [P/'STATUS.ja.md',P/'OfficialReplay/NEXT.ja.md',*sorted((P/'OfficialReplay').glob('P*-RESULT.md')),O/'MEASURED-SUMMARY.txt',P/'Audit/RESIDUAL-13-LATEST.ja.md',P/'Audit/CANONICAL-13-LATEST.ja.md',P/'Audit/DECLARATION-TYPES.txt',P/'Audit/BAND-COMPACT-MEASURED.tsv',P/'Audit/BAND-COMPACT-P24-STATIC.tsv']:
 if f.exists():out.append('【'+str(f.relative_to(P))+'】\n'+f.read_text())
for f in ['h3-scope-2159/STATUS-2333.ja.md','h3-link-2159/STATUS-2333.ja.md','h3-common-2159/STATUS-2333.ja.md','h3-g9-2333/STATUS-2333.ja.md','h3-g9-0013/STATUS-0013.ja.md','h3-link-0013/Band91Integration/STATUS-0013.ja.md','h3-common-2159/STATUS-0013.ja.md','h3-scope-2159/STATUS-0013.ja.md','h3-hall-2159/STATUS-0013.ja.md','h3-scope-0058/STATUS-0058.ja.md','h3-g9-0058/STATUS-0058.ja.md','h3-common-2159/STATUS-0058.ja.md']:
 p=R/f
 if p.exists():out.append('【担当別原記録】\n'+p.read_text())
out.append('【受理票・時間・SHA（正確な全行）】\n'+(P/'METRICS.tsv').read_text())
out.append('【遠隔保存】\n'+d['url']+'/FINAL-SAVED-SHA256SUMS\n'+d['url']+'/METRICS.tsv\n'+d['url']+'/Operations/TICKET-STATUS-0058.json\n'+d['url']+'/OfficialReplay/NEW-OFFICIAL-ROOT.lean\nソース/olean/strict/audit/Kの原票と入力SHAは各封印・exact deltaに収録。')
path=R/'長方形H3_20261223_0058_報告全文.txt'
path.write_text('\n\n'.join(out)+'\n',encoding='utf-8')
print(path,path.stat().st_size)
