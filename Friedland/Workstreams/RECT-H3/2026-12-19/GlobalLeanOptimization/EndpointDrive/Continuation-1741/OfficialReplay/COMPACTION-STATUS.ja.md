# 17:41 42566の実依存縮小
P37/P38の新規切断はまだ成立扱いしない。数値データを再探索せず元の有限体証人を保存する。

- 正準42566 Gridの9条件は同一。調査範囲に別の保存済み無条件出口なし。P37元ソースでの実消費は GridSpan 4 25 66 (expected 4 25 66) の一箇所。元レール不変。
- Lean4.33.1公開/非公開module案は不採用。実TargetとGF5のisModule=false、Environment.leanは新moduleから旧moduleを直接importすると拒否。旧moduleからのimportは全推移を読む。試験を実行前に撤回。
- 元の9モジュールの2,533リテラルTreeは11形状。元のleaf数・順・値を固定幅Natの桁列に符号化し、fork形状・ラベル・宣言名・型不変。その他の宣言は原文不変。原・新ソースのSHAと個数は compact/SOURCE-TRANSLATION.tsv。
- codec-r2の11元形状sampleはStrict/K合格。r1の指数閾値警告（w>256）は制限変更でなくNat shiftに変更。strict0.483s/499,708KiB、audit0.365s/477,532、K2.078s/467,284、object fcf5b34f8e89e49b54e3f843c2cf9d43381af822899fb1afcd5a25a09e5a4590。
- 実Part0は9,254,056→1,445,848 B（84.38%）、実Part1は11,759,680→2,148,088 B（81.73%）。Part0変更555個は16sample+539差分、元RHS定義同値を全件別moduleでStrict/K合格。元C0先頭16行の実物理積チェックもstrict1.633s/570,012、audit0.348s/494,140、K3.485s/548,008 KiB、object a351a0e840ad213c3146c17c3cc92e97498f725993ee8042f2b1bb94f28624f2。
- sidecarは公式import外。通常leanchecker replayFromImportsはimport済み定数自体を再検証しないので、旧出力だけのKはこの用途では不足。compact/prepare-certified-grid.py は全2,533件一対一coverage、原RHS、source SHA、各sidecar実読込み位置・object SHA・strict/Kを検証し、初めて実GF5.Valid DとGridSpanの再合成を登録する。実P37は元二importの一葉だけが変わる別ステージ。
- RSSは .olean バイト削減から推論しない。次候補Odd5_4_11_25Data（11,349,400 B、同一Tree型）を42566全件合格後に処理。

### 17:56 42566全量と実消費 領域定理合格
9 compact data modulesと全2,533件の旧リテラル体に対するrflがstrict/K合格。オブジェクト計60,626,344→10,357,256 B＋共有codec142,600 B、50,126,488 B削減（約47.8 MiB）。compact/VERIFIED-DATA-ABI.tsv SHA256 09fef73c532e735397ef355fdae7eb047a6550bceb06b676a676095d3a0f1e0d。各新副証明は実Compact object先頭ピンでチェック、元ソースと元objectは受理ハッシュ照合のみ。

RectangularH3.Packed5.GF5ShardF42566.valid_compact1741 : GF5.Valid D。
RectangularH3.Packed5.GF5ShardF42566.exact_grid_compact1741 : GridSpan 4 25 66 (expected 4 25 66)。元の9実条件を消費。strict2.417s/2,582,052 KiB、audit1.943/2,564,232、K5.041/2,265,308、許容3公理。source 0d44cc5fa97393af32d7e2367b23a856274aa2243859fac08767ba51215525b3、object b7be427778c5675097158eac530d5ea5ab418aab0afd53a267616b596a7a7481、strict SHA96170eb1bcd93833b02b8e0d6444a00ff0cf5405ca7e5f7cb2cbf3412f1250b6、K SHA32e5b6d5c35bad1f2588cb203ced25d3a51e5ceb17c2364f0ecb92cbdeb17901。これは既除外の同一点の証明軽量化で新しい公式切断ではない。P37消費は許可を待つ。Odd5は元474literal、7形状再利用・2追加、actual定型consumerを同じデータpin上に予定。元GF5やG29と無条件に混ぜていない。

### 17:59 同一原ソースとOdd5実消費
GF5ShardF42566Gridの元ソースSHA78881eb2f27f362192f25d6a0ad6f95a45e6d2846e0fe82299a6da3400166f15そのままを9圧縮データ＋全2,533同値の実環境で再合成した。obj SHA b4ea6213f3c28fec9b5961d3da6cb829e934d3c4f3f3157a460199e064801ab6（旧objectとバイト同一）。strict2.157s/2,583,832KiB、audit1.883/2,563,780、K4.790/2,265,120。旧と同じ定理名と型を有する原終端実証明で、P37の原ソースを変更する必要なし。
Odd5_4_11_25Dataは元11,349,400→1,759,552 B、元の474個全てと定義同値を4sidecarでstrict/K。追加形状2つ、共有7形状を利用。実物理prG5_r0と RectangularH3.Packed5.Odd5_4_11_25.grid_compact_odd1741 : GridSpan 4 11 25 29 は同じCompact object上でstrict2.077s/2,578,964、audit1.898/2,543,492、K3.595/2,258,492、object b311ef7c66bd7014b74e13dd97c2d5bd5c09e6e5fdb454adc84341deedf85750。元のP37内既存端点の証明の軽量化で、新しい公式切断ではない。

### 18:03 三証拠の単一実P37合成と固定上限結果
9 GF5 + 25 G29 + Odd5の実圧縮データ、対応する旧RHS全件K receipt、実GF5元終端・Odd5物理/終端・CyclicLiteralReceiver90134を同じ選択で固定した。旧A17 pruningは含まない。原P37ソースSHA 45e9d78c411fcb7202966d190d740a3907c123f4da140155e21d0369890e8ec5 のまま、到達2424名、40差分名、frontierなし、実ヘッダ未捕捉なし。新codecのInit.Data.Nat.Bitwiseも同一ツールチェーン実パスでpinした。生差分オブジェクト127,320,608→12,716,176 B、−114,604,432 B。

Strict -j1 -M3350 warningAsError: interpreter memory exception exit134、2.643s、ピーク3,611,884 KiB。旧native actual 3,644,636 KiBから32,752 KiB減だが合格しない。独立K・公理監査は最終consumerについて到達せず。dispatcher2.769s、lock保持2.681s、待ち0.005s。P37原ソースの再受理・P38再試験・新規公式除外はない。P37-Overlay/ACTUAL-CLOSURE.tsv SHA7f6d50693496ac1d0f580a9a77e17afba8315e3a6435998632a67fe38c7e7e8e、SAVINGS.tsv dcc9a4876123f03f40ce223f065a1683f5812945f3d20adba6fa779dd34ffb21、strict.log e56ec9527c675d13f2729a6029073ff04f8fdc2816ada77421576d5f41e27335。生バイト削減をそのままRSS削減とは数えない。上限緩和や同一根の追加試験は行わない。

### 18:09 P37のK-onlyの区別と旧経路監査
圧縮選択下、旧固定P37 object SHA7089968… を格納した初回K-onlyはsymlinkが探索されずimport前に終了。元objectのregular hardlinkを隔離したr2は4.212s、3,321,732 KiB、exit0（P37-Compact-K-only-r2）。これは圧縮選択に対する旧objectの独立再生であり、圧縮環境で原厳格ソースが再受理されたという意味ではない。原strict失敗と初回探索失敗を別保存した。
旧0203厳格/独立の実経路と、左右の異なるD8選択、177relink rowsの分離、次の最短復旧候補はhistorical/RECOVERY-NEXT.ja.mdに記載。三証拠を合わせた実P37 source strictの追加再試験、P38実験、公式提出をこの担当で行っていない。
