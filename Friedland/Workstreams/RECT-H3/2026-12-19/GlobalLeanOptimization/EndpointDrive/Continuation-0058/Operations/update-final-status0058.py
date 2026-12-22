from pathlib import Path
import csv,hashlib,json,datetime,collections
R=Path.cwd();P=R/'h3-publish-0058';Q=R/'h3-dispatch-2159';B=R/'h3-root-0058/BandCompactRail';S=B/'Stage'
rows=list(csv.DictReader((B/'PLAN.tsv').open(),delimiter='\t'))
accepted=[];old=new=ndecl=nold=0
for r in rows:
 m=r['module'];parts=sorted(S.glob(m+'*.accepted'))
 if (S/(m+'.accepted')).exists():
  nb=sum(x.with_suffix('.olean').stat().st_size for x in parts)
  accepted.append([m,r['old_modules'],r['new_declarations'],r['old_raw_bytes'],str(nb),','.join(x.stem for x in parts)])
  old+=int(r['old_raw_bytes']);new+=nb;ndecl+=int(r['new_declarations']);nold+=int(r['old_modules'])
pending=[r['module'] for r in rows if not (S/(r['module']+'.accepted')).exists()]
partial=[str(x.stem) for x in S.glob('*.accepted') if x.stem.split('Part')[0] in pending]
(P/'Audit/BAND-COMPACT-MEASURED.tsv').write_text('group\told_modules\treplayed_declarations\told_raw_bytes\tnew_raw_bytes\tactual_paired_modules\n'+'\n'.join('\t'.join(r) for r in accepted)+'\n')
def logs(p,m):
 vals=[]
 for suf in ('strict.log','kernel.log'):
  f=p/(m+'.'+suf)
  if f.exists():vals.append(f.read_text().strip().replace('\n',' / '))
 return '\n'.join(vals)
central=(R/'h3-common-2159/STATUS-0058.ja.md').read_text()
alt=(R/'h3-scope-0058/STATUS-0058.ja.md').read_text()
res= f'''# 00:58継続・最終状態（2026-12-23 JST）
基準SHA 068988c19a9a1a4a22983d6061f30efae176631e。P22原本と基準291保存ファイルをSHA照合。研究ブランチのみ、既受理第4版・統合稿・V24・原証拠は固定。公式提出・PR・CI/課金変更なし。Lean4.33.1、Mathlib固定、-j1 -M3350、warningAsError、strict/audit22s、K17s、単一dispatcher、4450000KiB床、標準3公理のみ。

## 1. 実公式根の新規2切断
P23: RectangularH3.Backwards107.official_after_first_axis_557_0058 : H3Exact ↔ Ends scopeAfterFirstAxis5570058。Hit=(5,5,7)；expected=12。元P22のStrict/Scope/Cap実生存を証明し、実mod5行列→標数0 GridSpan 5 5 7 12→Valid→実afterHitを閉じた。P23 native/fresh同一SHA baf6c824004562f243f9be87d77715da2b06fe4524f5f14fc712f7c002007b42、6868本体/11715付属、frontier 0。
**最新P24**: RectangularH3.Backwards107.official_after_even_small_short0058 : H3Exact ↔ Ends scopeAfterEvenSmallShort0058。scopeAfterEvenSmallShort0058 := afterHit scopeAfterFirstAxis5570058 evenSmallShortHit0058。Hit := ∃ m : Nat, b=2*m ∧ ((a=5 ∧ 9≤m ∧ c=2*m+4) ∨ (a=6 ∧ 7≤m ∧ c=2*m+5))。R=am+2。同一元 cyclic roster の実配置。元P23で真に残る(5,18,22;47)を実除外し、a6側について別の生存点を主張しない。native/fresh同一SHA 3e329f297bff6a80096e8a0a33cd6f4a7c076bfcb175c85e8309f4e2040dcf18、6878本体/11715付属、frontier 0。fresh strict2.703s/3448616KiB、audit2.527s/3411136KiB、K2.589s/3093492KiB、全exit0、標準3公理。P23/P24の実差分、元閉包、完全SHAと受理票はOfficialReplay/P23-RESULT.md、P24-RESULT.mdおよび連結archive。空選択から同じ既設ツールチェーンで再生。別機械のツールチェーン新規構築は未実施。
'''
if (R/'h3-root-0058/ReducedP24/OfficialP24Reduced0058.accepted').exists():
 res+='''
全域への実入力は RectangularH3.Backwards107.official_p24_reduced0058 : H3Exact ↔ ReducedLeafInputs0013 p24Guard0058、p24Guard0058 a b c := scopeAfterEvenSmallShort0058 a b c ∧ Cap scopeAfterEvenSmallShort0058 a b c。既受理の重複縮約を現在根で直接消費、strict2.802s/3447736KiB、audit2.758s/3410716、K4.163s/3093576、標準3。13フィールド全域閉鎖0。
'''
res+=f'''
## 2. BAND91最優先の進捗と残り
固定物理証明42/42窓・4/4終端、band91_grid2333 : GridSpan 13 13 91 134 と band91_singleton_grid_supply0013 を再検証せず保存。旧native P22結合のstrictメモリ失敗3432512KiB/K未実施は再走していない。
P24での真の生存:
'''
if (R/'h3-root-0058/BandLiveP24/Band91LiveP240058.accepted').exists():
 res+='RectangularH3.Backwards107.band91_live_p24_0058 : Strict 13 13 91 ∧ scopeAfterEvenSmallShort0058 13 13 91 ∧ Cap scopeAfterEvenSmallShort0058 13 13 91。厳格3.000s/3450540KiB、監査2.414s/3413108、独立9.724s/3101084、全exit0・標準3公理。P24の両新Hitを直接除外した。\n'
else:res+='未受理、P22生存は固定。\n'
res+=f'''
候補A：実証明項の依存に沿った新規正規再構成。実845/845研究バイナリのヘッダと実宣言9437記録(9435名)、真の到達8825名を監査。旧P22追加843、元旧研究843＋Grid/singleton=845。共通標準の追加は原因と仮定しない。kernelチェック済の元 proof/definition value を Lean.readModuleData で入力として読むが、宣言をコピーしただけでは受理しない。Lean.addDecl で各項を再度カーネル検査し、型・universe・value・kind一致を確認、未知種別・公理・unsafe・未定義名は拒否。Elab.async false、-M3350、厳格・独立・公理監査。R1では旧局所proof名不足で不受理、R2では5宣言を実kernelで再構成し双方合格。元オブジェクトは変更なし。生成IRやコンパイラメタデータをそのまま持ち込む必要のない証明専用providerを構築する。共通BandNormalizedKernelBridge1200, PackedMatMul1312、既受理Band91InitialThreeState1818を固定して帰納型/constructorは再定義しない。保持102本体/9,761,816 raw bytes、新規累積対象743本体の102,098,872 raw bytes・8178必要宣言、31順序群。G04/G05の22秒停止を保存し、証明項内容を弱めず12旧本体程度ごとの分割と事前topological orderで受理。 
**本回実受理：完結群 {len(accepted)}/31、{nold}旧本体・{ndecl}実宣言、旧raw {old:,} B→新paired raw {new:,} B、削減 {old-new:,} B。** 部分受理のみ {', '.join(partial) or 'なし'}。未完結 {', '.join(pending) or 'なし'}。部分合格を全体合格としない。行・型・証明項・実拡張の監査はBAND-COMPACT-0058-PLAN-AND-INPUTS（SHA dde547b812b3f5632b9d2859c220ff08eb598863a9f85888cac69d0498a008f7）、各入力SHAと実receipt、BAND-COMPACT-MEASURED.tsvを参照。P24実閉包6878と保持3764の共通3662本体でSHA不一致0、保持の新規102本体、計画再構成58本体（分割を含む、追加分割時は変動）。現計画の静的和集合7038本体＋公式消費1。旧物理側の845モジュールをそのまま加える方式とは異なる。BAND-COMPACT-P24-STATIC/SHARED/EXTRA.tsv参照。これは実最終import/RSSの受理ではない。raw容量の削減は最終RSSの保証ではない。全31群→singletonの全実証明→P24同一環境で実afterHit→strict/audit/K→fresh同一SHA が未完遂。**BAND91の公式cutは0**。途中の再構成証明を物理再証明完了数や公式cutとしない。

候補B（隔離）：P22の生存診断と公式定理を分離する実import再編。元2941研究本体→2870の見込み、71本体・19,826,624 raw bytes減は静的候補。変更20providerのうち受理済みの範囲は別レールの原記録参照。変更元の旧票を利用しない。P24本流には混入せず、全影響閉包・P23/P24の再消費前に合成しない。
候補C：P24のReducedLeafInputs実同値は上記で受理したが、仮定つき合成でBANDを公式cutとはしない。

## 3. 中央X.2
'''
res+=central
res+='''
## 4. EARLY / smallDeficit / OUTER
early_rounding_exact0058, early_short_residual0058（paired）: a≥8,b≥14, t=1..3、P22実Scope/Capと既存cutで (4−u)D≤C の必要条件を供給。r=ceil[a(2b+t)/4]、u=4r−a(2b+t)、D=a+b+c−2、C=a*t*(2a−4+t)。元rank gate、同一量化。P24はP22子なので既cutを保持、一般earlyの全域閉鎖ではない。P22で受理済みouter_through_three_p22_0013 は25≤a≤47,400a≤b,1≤c−L≤3の空性。t4偶owner quota OuterEvenOwnerT42333 はNat減算訂正後に実paired、全t4の物理配置/消費は未供給。奇ownerの配分候補と未受理型を保存。早期のc≤L と t4 未覆域、smallDeficitの正確なgateと既cut補集合は残り。D2全域は再走しない。

## 5. 残存全域と次の義務
13葉全域閉鎖0。Endsは∀ a b c, Strict a b c → P24 a b c → Cap P24 a b c → GridSpan a b c (expected a b c)。Q=P24∧Cap P24。REDUCED-LEAF-TYPES.leanの全フィールドは固定。P23/P24実除外でfirstAxes,earlyの一部を縮小したが全域ではない。smallDeficitのBAND91は実物理証明終了・公式未統合。最新表を参照。他のlargeFirst/smallWide/smallLower/smallUpper34/35/outer/braid/projective/centered/upper47は既受理の切断の外側で実rank/共通配置を供給する。中央長枝・混在、全Hallとh0/hReadは未供給。不要な巨大列挙なし。

## 6. 保存区分と実測
旧原本復元・新規paired・partial・strict-only/K時間切れ・メモリ・未起動を個別にMETRICS/CHECKPOINTS/Operations/TICKET-STATUSに保存。旧P22/P23/P24根と正準SHAを維持。受理票数は証明率でない。全体H3Exactは未完成。今回の公式追加切断はP23/P24の2件のみ。公式提出・PRなし。
'''
res+='\n## 隔離候補B原記録\n'+alt
(P/'STATUS.ja.md').write_text(res)
orig=(P/'Audit/CANONICAL-13-LATEST.ja.md').read_text()
if not (P/'Audit/CANONICAL-13-P22-HISTORICAL.ja.md').exists():(P/'Audit/CANONICAL-13-P22-HISTORICAL.ja.md').write_text(orig)
o=(P/'Audit/CANONICAL-13-P22-HISTORICAL.ja.md').read_text()
o=o.split('\n\n\nP21に')[0]
o=o.replace('P22の正準13葉監査（00:13起点）','P24の正準13葉監査（00:58最終）').replace('P = scopeAfterOddSevenT42333、RectangularH3.Backwards107.official_after_odd_seven_t4_2333','P = scopeAfterEvenSmallShort0058、RectangularH3.Backwards107.official_after_even_small_short0058').replace('P1–P22','P1–P24').replace('P22で真に','P24で真に').replace('5,5,7は実所属待ち、a7奇幅t4 (m≥46) は実P22 cut。','(5,5,7;12) P23、a5/a6偶幅短枝 P24実cut、a7奇幅t4 (m≥46) P22固定。').replace('P6–P21短幅cut','P6–P24短幅cut').replace('P22実生存、39/42窓、終端3/4。','P24実生存、42/42・4/4物理GridSpan済み、公式未統合。').replace('正短幅t≤4の既hitによる算術範囲を実定理へ（逐次分離中。早期出口の重複でありouter全域cutではない）','正短幅t=1..3の空性受理、t4偶owner quotaのみ。早期出口の重複でouter全域cutではない').replace('中央X.2の真正H0・同一raw global hHall/hReadの実証人が未供給','中央X.2星なし短枝同一実H0を受理、全混在raw global Hall/h0/hReadの実証人未供給')
o+='\n\nP24最新実縮約 official_p24_reduced0058 : H3Exact ↔ ReducedLeafInputs0013 p24Guard0058。全13葉閉鎖0。early/smallDeficit先行、他11葉にL+5≤cと3b<E、firstAxesは7≤a≤12、projectiveにb<400a。全祖先Cap保持。P24公式除外2つの差分はP23/P24-RESULT参照。BAND未cut。\n'
(P/'Audit/CANONICAL-13-LATEST.ja.md').write_text(o)
(P/'Audit/RESIDUAL-13-LATEST.ja.md').write_text(o)
(P/'OfficialReplay/NEXT.ja.md').write_text(f'''# P24最新再開
公式根 RectangularH3.Backwards107.official_after_even_small_short0058 : H3Exact ↔ Ends scopeAfterEvenSmallShort0058。object 3e329f297bff6a80096e8a0a33cd6f4a7c076bfcb175c85e8309f4e2040dcf18、6878本体/11715付属/frontier 0 native/fresh受理。P23/P24 exact deltaと親P22をSHA照合し復元。公式根は旧バイト保全。
BAND91: 物理42/42、終端4/4、GridSpan 13 13 91 134、singleton供給、P24 liveを固定。大和集合の再走なし。候補A：完結{len(accepted)}/31群、部分{', '.join(partial) or 'なし'}、次 {pending[0] if pending else '公式合成'}。Operations/BAND-COMPACT-0058-PLAN-AND-INPUTS.tar.gz の分割と Operations/RESUME-0058.tar.gz に actual source/tickets/failed logs、各Sealsに完結proof。Stageの全変更と入力SHA、旧原本の復元が必須。各群の依存を受理後に次群。単一dispatcher前回STOP、再開時1個だけrunner開始。未受理を使わない。全31群が受理後に theorem実消費、最新P24のScope/Cap/afterHit、strict/audit/K、空選択fresh同一SHA、公式cut。候補Bは隔離別環境、原本へ混ぜない。
公式残存13葉は official_p24_reduced0058 と REDUCED-LEAF-TYPES の実入力。全域閉鎖0。中央：星なし短実H0固定、全混在相互補償と同一raw全Hall h0/hRead、長枝が残る。early/smallDeficit：P23/P24二cutを固定、early正短幅の残り、c≤L、t4の実配送、smallDeficit補集合。OUTER正短幅1〜3空性を再走しない。各葉の本当の数学的不足は最新監査表。公式提出なし、上限変更なし。
''')
print('STATUS',len(res),'groups',len(accepted),old,new,'partial',partial)
