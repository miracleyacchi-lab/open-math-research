from pathlib import Path
import csv,hashlib,json,re
R=Path.cwd();P=R/'h3-publish-0143';B=R/'h3-root-0058/BandCompactRail';S=B/'Stage';F=R/'h3-root-0143/FreshBandP25'
rows=list(csv.DictReader((B/'PLAN.tsv').open(),delimiter='\t'))
full=[];old=new=ndecl=nold=0
for r in rows:
 m=r['module'];parts=sorted(S.glob(m+'*.accepted'))
 if (S/(m+'.accepted')).exists():
  nb=sum(x.with_suffix('.olean').stat().st_size for x in parts)
  full.append([m,r['old_modules'],r['new_declarations'],r['old_raw_bytes'],str(nb),','.join(x.stem for x in parts)])
  old+=int(r['old_raw_bytes']);new+=nb;ndecl+=int(r['new_declarations']);nold+=int(r['old_modules'])
pending=[r['module'] for r in rows if not (S/(r['module']+'.accepted')).exists()]
partial=[x.stem for x in S.glob('*.accepted') if x.stem.split('Part')[0] in pending]
(P/'Audit/BAND-COMPACT-MEASURED.tsv').write_text('group\told_modules\treplayed_declarations\told_raw_bytes\tnew_raw_bytes\tactual_paired_modules\n'+'\n'.join('\t'.join(r) for r in full)+'\n')
planmod=len(list(S.glob('BandCompact0058G*.lean')))
def readp(p):return p.read_text() if p.is_file() else ''
latest='P24';scope='scopeAfterEvenSmallShort0058';theorem='RectangularH3.Backwards107.official_after_even_small_short0058';rootsha='3e329f297bff6a80096e8a0a33cd6f4a7c076bfcb175c85e8309f4e2040dcf18';cuts=0
p25=(P/'OfficialReplay/P25-RESULT.md').is_file()
if p25:
 latest='P25';scope='scopeAfterBand91P240058';theorem='RectangularH3.Backwards107.official_after_band91_p24_compact0058';rootsha=json.loads((P/'OfficialReplay/P25-PARENT.json').read_text())['root_object_sha256'];cuts=1
# Optional subsequent official root is only recorded by explicit accepted/fresh stable receipt.
if (P/'OfficialReplay/P26-RESULT.md').exists():
 j=json.loads((P/'OfficialReplay/P26-PARENT.json').read_text());latest=j.get('label','P26');scope=j['scope'];theorem=j['theorem'];rootsha=j['root_object_sha256'];cuts=2 if p25 else 1
p26=(P/'OfficialReplay/P26-RESULT.md').is_file()
earlyroot=(P/'OfficialReplay/P25-EARLY-RESULT.md').is_file()
if earlyroot:
 j=json.loads((P/'OfficialReplay/P25-EARLY-PARENT.json').read_text())
 latest='P25';scope=j['scope'];theorem=j['theorem'];rootsha=j['root_object_sha256'];cuts=1

res=f"""# 01:43 継続・確定報告
基準SHA 30d09c64ddbb37979ed92f1d99c34d07d08299ed。P24保存370ファイル全部SHA一致、固定遠隔読戻し5/5、実P24 object一致。BANDの以前受理16群(28新carrier)をSHAだけで保全。研究ブランチのみ、旧第4版・統合稿・V24・既受理原本を固定。Lean4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit22s、K17s、4450000KiB床、単一dispatcher、標準3公理のみ。公式提出・PR・CI/課金・上限変更なし。

## 最新公式根
{latest} {theorem} : H3Exact ↔ Ends {scope}
object {rootsha}
今回公式切断 {cuts}、13葉全域閉鎖0、H3Exact全域未完成。
前P23/P24は上書き・再検証なし。P24 official_p24_reduced0058 のQ=P24∧Cap P24と全祖先Capを保持。afterHitはP∧Cap P∧¬hit。
"""
if p25:res+='\n'+(P/'OfficialReplay/P25-RESULT.md').read_text()
else:res+='\nBANDによる公式更新は未成立。P24実生存 band91_live_p24_0058（13,13,91;134）と無条件物理GridSpanを固定、公式切断は未受理。\n'
if p26:res+='\n'+(P/'OfficialReplay/P26-RESULT.md').read_text()
if earlyroot:res+='\n'+(P/'OfficialReplay/P25-EARLY-RESULT.md').read_text()+'\nBAND Aは実nativeでメモリ停止したため、代替の一般偶所有者t2実公式切断をP25として受理した。BAND91自体の公式除外は0。\n'
res+=f"""
## BAND91 候補A・実再構成
固定物理42/42窓、4/4零終端、RectangularH3.LowDeficit.BAND.band91_grid2333 : GridSpan 13 13 91 134、band91_singleton_grid_supply0013、band91_live_p24_0058。元物理証明を再計算しない。
元845物理・消費側ヘッダ=保持102 + 実再構成入力742 + 到達不要1 (Band91BlockTapeR21858, 4定数全て実証明依存外)。前回の概数743でなく実PLAN/INPUT/REACHの742。旧742原objectの全SHA、保持集合3764全SHA照合。元742の実archive receiptを292封印・632分割片で照合、復元マップ OfficialReplay/BAND-742-REPLAY-INPUT-CUSTODY.tsv （分割片とSHA）、SHA c5347c043becf93a9da86317a5ce5c552c95105910782028046d8670a89a1ec5。これは新規proof carrier再生成用の入力であり、compiled proofのruntime importではない。旧原source絶対パスを変更する場合は別新規source SHAと再受理必須。
前回16/31完結。**今回最終 {len(full)}/31完結（追加{len(full)-16}群）、実paired carrier {sum(1 for f in S.glob('*.accepted') if f.stem.startswith('BandCompact0058G'))}本、旧{nold}本体の{ndecl}宣言、旧raw {old:,} B→新raw {new:,} B、削減 {old-new:,} B**。部分のみ {', '.join(partial) or 'なし'}。未完結 {', '.join(pending) or 'なし'}。各Gの全型・universe・値・kind一致をLean.addDeclで新規実kernel検査、guardのstrict/audit/K合格のみ受理。静的ソース監査 COMPACT-KERNEL-AUDIT.ja.md、独立Kは別プロセスの同Lean kernel replay（別実装検証器ではない）。G16A strict22s停止・G18A K17s停止の実ログを保存し証明項を変更せず追加分割、watcherは実資源停止のみ。既受理の原物理証明・carrierは再走なし。計画carrier {planmod}本（追加分割を含む）。raw容量はRSS保証ではない。
"""
pre=F/'PRE-NATIVE-RESULT.json'
if pre.exists():res+='\n実compact＋P24 import union（native結合の前に実headerと各SHA照合）: '+pre.read_text()+'\n'
native=R/'h3-root-0058/BandCompactFinal'
for f in sorted(native.glob('Band91CompactCutP240058.*log')):res+='\n【実native '+f.name+'】\n'+f.read_text()
if (F/'FreshFinal').exists():
 for f in sorted((F/'FreshFinal').glob('Band91CompactCutP240058.*log')):res+='\n【実fresh '+f.name+'】\n'+f.read_text()
res+='\n候補BはAの実native資源停止後にのみ隔離再開。'+readp(R/'h3-root-0143/B-CANDIDATE-PLAN.ja.md')+'\n'
alt=R/'h3-scope-0058/AltCanonical';altpaired=sorted(x.stem for x in alt.glob('*.accepted')); altsrc=sorted(x.stem for x in alt.glob('*.lean'))
res+=f'候補Bの実受理 {len(altpaired)}/{len(altsrc)}（先行2件を含む）、残り {len(altsrc)-len(altpaired)}。今回Bの旧原本は無変更、元P24/P25本流に混在させず。受理: '+', '.join(altpaired)+'。未受理: '+', '.join(x for x in altsrc if x not in altpaired)+'。B最終結合未実施。最新根は実早期P25なので、BのP24再構成後、早期P25の真正な証明を同じ隔離依存で再消費し、その上でBAND singletonを消費する。\n'
res+='全compactのraw入力102,098,872 B→出力30,613,488 B、実union 7041本体/11715付属、旧P24 6878＋163（保持102/新61）＝7041、40,375,304追加raw B、frontier 0。実root前の一提供元overlayはLP163→11dirs、全7041提供元SHA同一。実native strict2.130秒/RSS3442260 KiB/exit134 interpreter memory exception、audit/K未実施。BAND official cut 0。A全実carriersは受理済み固定。A実union・全163新main custody archive H3-BAND-A-0143-CompleteCarriers-UNACCEPTEDNative.tar.gz SHA fc169bdc66da718d4b5f58eb184dd86609938e8c9452084599a51c95ba3fac35、102旧保持+28旧carrier pointers+33新carrier receipts。未受理nativeの原ログ明示。旧巨大結合の再走禁止。\n'

# Include final central / early / scope records if available.
res+='\n## 中央X.2\n前回5 paired短枝の真正H0/Next/Outは固定。新規jの同一ambient物理slot供給 x2_actual_starless_j_slots0143 と実物理finrank→mixed native raw階数 x2_mixed_H0_finrank_to_raw0143 は実受理（全実型はDECLARATION-TYPES.txt）。ReceiverThirdOnRawは固定受け手の第三方向を保つ実構成であり混在全体を主張しない。加えて x2_receiver_on_ambient_raw0143（R3, strict2.576s/audit2.087s/K8.713s）と x2_mixed_receiver_third_on_raw0143（R2, strict3.371s/audit2.042s/K4.203s）が、同じ固定raw x/GOのg targetおよび実mixed chart j=Noneにおけるg/p SZ-top・z_i/z_jの同じ正規化商と既存y/W/W′/WCの保存を受理。異なる存在点を貼合わせない。加えて x2_paper_ambient_receiver0143（R4）と x2_anchored_marked_i_slots0143（R3）が独立受理、同一物理平面と実g.Outの全6範囲、実marked-iの同じWのfinrankからLIを供給。直接ShortAmbient合成はimportの旧X2CommonOutgoing77_0330 vs X2JointSource770245同名宣言衝突でstrict1.868s/K未実施、条件付き部品の同一配置全面合成を意味しない。真正全ownerからの同一評価点供給とmixed raw全Hall/h0/hReadは別義務、中央GridSpan/Valid/公式切断は未成立。'
for f in sorted((R/'h3-common-2159').glob('*0143*STATUS*'))+sorted((R/'h3-common-2159').glob('STATUS-0143*')):
 if f.is_file():res+='\n'+readp(f)
res+='\n## early/smallDeficit\nRectangularH3.EarlyTransport46.grid_even_owner_two_alt0058 は真の偶所有者 alternating roster で a=2h, b=2m,c=2m+2h, h≥2,m≥7, GridSpan at rank (2h)*m+h。今回実strict/K受理。RectangularH3.Backwards107.first_axis_41418_p24_live0143 : Strict 4 14 18 ∧ scopeAfterEvenSmallShort0058 4 14 18 ∧ Cap scopeAfterEvenSmallShort0058 4 14 18 は真の現残存。一般階数条件 RectangularH3.even_owner_two_rank_gate0143 hh hm hab : expected (2*h) (2*m) (2*m+2*h) = (2*h)*m+h ↔ (2*h-1)*(2*h-2)<4*m （hh:2≤h,hm:7≤m,hab:2h≤2m）をpaired、RectangularH3.Backwards107.valid_even_owner_two_alt0143 : Valid evenOwnerTwoAltHit0143 をstrict1.916s/K2.408sで実受理。Hit := ∃ h m : ℕ, 2≤h ∧ 7≤m ∧ a=2*h ∧ b=2*m ∧ c=2*m+2*h ∧ (2*h-1)*(2*h-2)<4*m。実公式cutは実受理結果のみ数える。P24先行の早期切断と第2欠損全域は固定。smallDeficit：RectangularH3.small_deficit_residual_interval0143 (ha : 4≤a) (hb : a≤b) : (Strict a b c ∧ deficit a b c ≤ 3*b ∧ Q a b c) ↔ max (b+1) (smallDeficitStart0143 a b) ≤ c ∧ c ≤ Upper a b−1 ∧ Q a b c。smallDeficitStart := (((a−3)*b−1)*L a b)/(3*b+1)+1。真の整数区間と同じcのScope/Capを維持、Qの単調性は仮定しない。small_deficit_monotone_on_strict0143もpaired。OUTER t=1..3空性固定、outer_t4_even_numbers0058算術の受理と真の物理全域を区別。\n'
for folder in ('h3-g9-0143','h3-scope-0143'):
 for f in sorted((R/folder).glob('*STATUS*.md')):
  res+='\n【担当確定記録 '+str(f.relative_to(R))+'】\n'+readp(f)
res+='\n## 13葉と終了条件\n全13葉閉鎖0。最新のguardは最新Scope∧最新Cap、全祖先Capを保持。P24の実ReducedLeafInputs0013は旧predecessorの真の同値であり、全13フィールドの実供給が必要。最新消費が別受理ならその型を下記に記録。13葉の正確な型はAudit/REDUCED-LEAF-TYPES.lean、最新照合表はAudit/CANONICAL-13-LATEST.ja.md。今回の実行票件数を証明率に換算しない。\n'
red=R/'h3-root-0143/ReducedP25/OfficialP25Reduced0143.accepted'
if red.exists():res+='RectangularH3.Backwards107.official_p25_reduced0143 : H3Exact ↔ ReducedLeafInputs0013 p25Guard0143。実paired、新guardはP25∧Cap P25。\n'
if (R/'h3-root-0143/ReducedP25Early/OfficialP25EarlyReduced0143.accepted').exists():res+='RectangularH3.Backwards107.official_p25_early_reduced0143 : H3Exact ↔ ReducedLeafInputs0013 p25EarlyGuard0143。実paired。\n'
if (R/'h3-root-0143/BandLiveP25EarlyR2/Band91LiveP25Early0143.accepted').exists():res+='RectangularH3.Backwards107.band91_live_p25_early0143 : Strict 13 13 91 ∧ scopeAfterEvenOwnerTwoAlt0143 13 13 91 ∧ Cap scopeAfterEvenOwnerTwoAlt0143 13 13 91。実paired、奇数aで新even t2 Hitを否定。\n'
(P/'STATUS.ja.md').write_text(res)
o=(P/'Audit/P24-13-PARENT.ja.md').read_text()
if p25:
 o=o.replace('P24の正準13葉監査（00:58最終）',latest+'の正準13葉監査（01:43最終）').replace('P = scopeAfterEvenSmallShort0058、RectangularH3.Backwards107.official_after_even_small_short0058',f'P = {scope}、{theorem}').replace('P24で真に',latest+'で真に').replace('P24実生存、42/42・4/4物理GridSpan済み、公式未統合。','P24実生存からP25公式除外済み、42/42・4/4物理GridSpan固定。').replace('BAND未cut。','BAND91実cut。')
if earlyroot:
 o=o.replace('P24の正準13葉監査（00:58最終）','P25の正準13葉監査（01:43最終）').replace('P = scopeAfterEvenSmallShort0058、RectangularH3.Backwards107.official_after_even_small_short0058',f'P = {scope}、{theorem}')
 o+='\nP25早期偶所有者t2を実cut。BAND91は未cutで最新P25の実liveを別receipt確認。旧記述P24に対する最新追記を優先。\n'
o+='\n\n01:43確定差分: 最新'+latest+'、今回cut '+str(cuts)+'。全13葉閉鎖0。新j slot/実H0 native rank adapterは条件付き実幾何、全同時配置・全Hall/h0/hRead未供給。偶所有者t2の一般配置と(4,14,18;30)の旧P24実生存を保存。最新根に対する実消費のみcut計上。\n'
if red.exists():o+='P25実縮約 official_p25_reduced0143 を受理。\n'
(P/'Audit/CANONICAL-13-LATEST.ja.md').write_text(o)
(P/'Audit/RESIDUAL-13-LATEST.ja.md').write_text(o)
(P/'OfficialReplay/NEXT.ja.md').write_text(f"""# 最新{latest}の再開
公式根 {theorem} : H3Exact ↔ Ends {scope}、object {rootsha}。旧root/P24固定、実acceptance+selected graphの記録を参照。BAND91物理証明/61新carrierを再走しない。A完結{len(full)}/31、部分{', '.join(partial) or 'なし'}、次{pending[0] if pending else 'Aの実native資源停止を保存し、隔離Bの未受理provider→P24→最新早期P25→BAND実消費'}。実新根が未受理なら旧P24を維持し、A失敗の実測を基に隔離Bを検討。同名providerを混ぜない。742入力の元archive/member/SHAと130旧proof carrier custody（root archive参照）、新paired各Seals、RESUME-0143にsource/tickets/失敗ログと再開スクリプト。単一dispatcher、現在STOP、再開時は一次だけrunnerを起動。中央：星なし短枝の実j・H0 rank native adapter固定、g/pと全mixed rawの実証人、全Hall/h0/hRead、長枝が残る。Early: alternating even t2の正確な実条件とP24実live、実Valid/切断の有無はSTATUS最終。SmallDeficit一般境界・OUTER t4の実消費、他13葉の全入力。全域閉鎖0、公式提出なし。
""")
print('STATUS',latest,'cut',cuts,'groups',len(full),old,new,'partial',partial)
