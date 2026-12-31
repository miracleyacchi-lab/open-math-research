# U2 第8段（Claude、2026-12-31）

起点：debc6a2c（第7段、r1328）。

## 1. 新しい定理（追加仮定なし、公理は propext・Classical.choice・Quot.sound のみ）

| 定理 | 型 | 検査 |
|---|---|---|
| `RectangularH3.ClaudeU2.r1329` | `secondPort1113 (after1267 S) ↔ secondPort1113 (after1329 S)` | 厳格コンパイル rc=0（94秒）、leanchecker rc=0（9秒） |
| `RectangularH3.ClaudeU2.gridAuto2` | `Strict a b c → bandAuto2 a b c → GridSpan a b c (expected a b c)` | 同上 |
| `RectangularH3.ClaudeAuto.NDk/NGk`（222件）、`XDk/XGk`（489件） | 既存定理を吸収した述語と証明 | AutoN：厳格コンパイル rc=0、leanchecker rc=0（56秒） |

定義：`after1329 S := rest1160 bandAuto2 (after1328 S)`。bandAuto2 は、移送した 629 件の論理和です。

**JoinedClaudeH**（JoinedClaudeF の上に構築）
- 635 件を移送し、629 件が成功しました。所要 4027 秒です。
- スキップは 6 件です。5 件は private 名の重複で、1 件は項目ファイルの結合ミスによる不正な名前（NG222 と XG1 の2件分が未移送）です。
- MISMATCH は 5 件です（`V24Central.incoming / sendTo / Piece.main / Piece.tail / Piece.which`）。結合環境に同名の別内容の定義が既にあり、移送した定理はそちらの定義のもとで addDeclCore(doCheck=true) のカーネル検査を通っています。健全性は保たれますが、これらの名前を含む述語は結合環境側の定義で読む必要があります。
- 独立検査：leanchecker -v で rc=0（2418秒、replaying あり、禁止語なし）。

## 2. 依頼1：AutoL の222件

- AutoL（env65 を先頭に置いたパス）は leanchecker で rc=0（47秒）でした。
- 移送は env65 の別ビルドを辿るため非常に遅く、50分で14件でした。そのため中止しました。
- 代わりに、同じ 349 モジュールを main 系統のパス順（JoinedClaudeE と同じ解決順）で import し、AutoN として吸収し直しました。結果は同じ 222 件（N.items）です。
- これを JoinedClaudeH に移送し、r1329 で残余から除去しました。

## 3. 依頼2：自動変換できなかった定理

対象：結論が `GridSpan … (expected …)` の形の 1,345 件のうち、第7段で吸収できなかった 835 件。分類は tools/Scan2.lean で行い、結果は tables/na2_reasons.tsv にあります。

| 理由 | 件数 | 対応 |
|---|---|---|
| 結論の a・b・c が定数か合成項 | 595 | **AutoGen2 を新設**。`D a b c := ∃ データ, a = ea ∧ b = eb ∧ c = ec ∧ 仮定` とし、証明は Eq.ndrec で輸送。489 件を吸収し、r1329 に反映（分類2：型の変換で直接適用） |
| 理由なし（吸収可能だが、別ビルドのフォルダにあり未 import） | 233 | 大半は Reduction980・U2Sector40・SmallW など、スコープ連鎖の構成にすでに使われている定理。残りは U4 の定理（Broad331、Belt310、Packets134。E>3b 側で U2 には効かない）。移送の費用が大きいため見送り |
| 仮定が先行する証明に依存 | 10 | 未対応（小規模） |
| インスタンス引数 | 2 | 未対応 |

定数を含む結論の内訳（tables/specific.tsv）：a・b・c がすべて定数のもの 226 件、a のみ定数のもの 170 件、など。

## 4. 依頼3：12個の否定ヒットとスコープ連鎖の反映（実残余の上界）

- 定義の抽出：tables/chain_defs_after1328.txt に、after1328 から到達する 1,121 定義を Lean から書き出しました（lean/Chain.lean）。
- 計算：tools/residual_after1328.py。カーネル上の計算と同じ結果が出ることを確認しました。

| 段階 | 件数（census、b<400 (a≤11)、b<120 (a≥12)） |
|---|---|
| 第5段 census（after1326 の上界） | 204,627 |
| r1328 の3帯（paid、a≥12 second leaf、Chart） | 183,564 |
| ＋否定ヒット6個、usableStrongZ、wide1161、ready1241、paid1127 | 145,381 |
| ＋hard（pencil gate 3種の6通りの置換） | **143,894** |

**ヒットの扱い**
- 移植した6個（half, even, odd, unit, partial, freePeriod）は 0 件を除去しました。census がすでに除いた範囲と一致していることが分かりました。
- band91 と fiveGap5Seven は特定の形式で、どれも L+5 ≤ c の外にあるので空です。
- twoSlot・hybrid・arbitraryColour は d+1 ≤ b を要求するので、高欠損域 d≥b では空です。中低域では未移植のまま（上界として扱う）です。
- effectiveFloorRawPeriod は体上の存在条件で、算術では判定できないため未移植です。

**未移植の層**（したがって実際の残りは 143,894 より少ない）
- base1030 の内部（Unified93.second 以下、約120層の afterHit スコープ）
- 付録V・R の表
- at1126
- 正の制約（これを無視しても上界のまま）

**r1329 の 629 件との関係**：bandAuto2 の 629 件は Python に移植していません。この 143,894 件は r1329 の除去を含まない上界です。

**内訳**（tables/residual_by_a_zone.csv）
- 高欠損 d≥b：a=5 27,689、a=6 55,992、a=7 36,871、a=8 11,133、a=9〜11 2,568。
- 中域・低域：a ごとに数十〜数百件。

## 5. 依頼4・5：Duet への引き渡しと第24版原稿

DUET_HANDOVER.ja.md にまとめました。

- 高欠損の残余は、第24版の定理8.8（§8.56〜8.70）の中央域 5 ≤ t ≤ L−6（§8.58〜8.69、付録U.2〜U.4）にほぼ全部が入ります。
- 第24版の原稿本体（Friedland-V24.tex、13,670行）はローカルに同一の6部があり、ZIP 2種にも入っています。
- GitHub の全20ブランチには、原稿本体は置かれていません。あるのは抜粋 tex と対応表です。

## 6. 依頼6：dot への共有

DOT_SHARE_FAFB.ja.md にまとめました（ClaudeChart.grid、ClaudeGale.group/liftC、モデル供給4種、AutoGen と AutoGen2、olean 走査道具）。

## 7. 再現

1. main 系統
   - AutoGen2 → AutoN（N.items と X.items を出力）
   - 結合：`(cat N.items; echo; cat X.items) > NX.items`。行の結合に注意。
2. 移送：join/runH.sh（ClaudeJoinH.lean、targetsH.txt）→ JoinedClaudeH.olean。sha256 は records/joined_olean.sha256。
3. 結合：`python3 gen1329.py` → mk8.sh ClaudeR1329 → chk8.sh ClaudeR1329。
4. 厳格設定：`-j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000`。
