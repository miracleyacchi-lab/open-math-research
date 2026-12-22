# ThirdGridReceiptBridgeNext の受理と歴史ピンの差
凍結元ソースは Git blob 5526ca7def5bb30a9bb037cf165f53956f9e7769、
SHA-256 c03ae6f241defc04d7e066b2c6a4c137397f502a341acfd7d6c4524a6ef6f801。
今回 RectangularH3.EarlyTransport46.grid_of_allocReceipt_next が厳格Lean
2.419秒、名前付き監査2.088秒、独立カーネル4.676秒で受理された。
許容公理は propext, Classical.choice, Quot.sound。
観測 .olean fe118b1a4e22e4331d906d20f1bdbef40b1269a32d736242c12416690ee1c762 は
歴史ピン 1cdd4fb8b07f73aec0cbef2f1fae82df82845be51c739db9e1d3df60aa4e098f
とは別物。歴史ピンの選択は変更しない。P38の直接入口解消に数えない。

1920 Endpoints / ResidualScope の2つの KERNEL-SELECTED-OBJECTS.tsv と
実入力順序のハッシュ比較は BRIDGE-HISTORICAL-PINS.tsv。
直接2入力 ThirdGridGeometryNext (b35ee00b…) と
ThirdAllocationArithmeticBridgeNext (7959394d…) は両歴史ピンに一致。
EarlyCanonicalPurePhysical101, ThirdGridGeometryGlueNext, ThirdNumericAllocationPilotNext
も一致。当回共通16件のうち14件が一致、差は
EarlyPureSlotLadderMatch98 (f3d916a4… 対 5bd1a1af…) と Bridge 本体。
LadderMatch の明示直接2入力 EarlyPurePhysicalSupport98 と
EarlyActualPlanLadder97 は一致。
LadderMatch を参照する EarlyPositiveTicketOrigin99 と EarlyTicketLadderOrigin100、
およびその上の EarlyCanonicalPurePhysical101 と ThirdGridGeometryNext のバイト列も一致する。
このため LadderMatch の差だけから Bridge の差の原因とは決められない。

BRIDGE-TRANSITIVE-BOUNDARY.tsv は、実選択順で旧ヘッダまたは近接元ソースの
importをたどった観測範囲。178ノード、172歴史ピン一致、4差異、2標準名の旧ピンなし。
41標準境界で停止したため完全な標準推移閉包とは異なる。残る差は
PacketReceiver (2b894173… 対 450a0c31…, EarlyTicketLadderOrigin100 から) と
PacketFibre (4ff58cd3… 対 9de288a5…, PacketSpark から)。
現在のP38基準 FinalUnion は PacketReceiver 2b894173… を実選択済み。
1920の旧グラフを理由にこれを全域で差し替えない。
手元の PacketReceiver 元ソース写し2件は同じ blob 92a05946…。
PacketFibre の既取得元ソース2候補 a8af7c06… と b8d847b7… の差は
文書コメント1行のみだが、どの入力とオプションで歴史バイナリが生成されたかは未確定。
差を定理型の失敗や数学的反例とは扱わない。

明示された下流消費者を別に監査するまでは、当回 Bridge を歴史選択の後継としない。
もし当回 Bridge を入力に ThirdAllocationPacketDispatchNext を組み立てる場合も、
その受理はその実閉包の消費証拠のみで、既存のA17全8幅やP38の旧受理票を再発行しない。

## この組合せの明示的な下流消費
ThirdAllocationPacketDispatchNext を別stageで元ソースから直接組み立て、
Bridge fe118b1a… を実際に消費する名前付き
RectangularH3.EarlyTransport46.grid_of_verified_alloc_packs_next を監査した。
入力は ps : List ThirdVerifiedAllocationPack と
hit : ∃ p ∈ ps, p.hit a b、出力は GridSpan a b (a+b+1) (expected a b (a+b+1))。
厳格Lean2.140秒、名前付き監査1.899秒、独立K4.753秒、標準3公理。
この消費器単体の .olean は旧ピン
007f430831e84ec0de1405bcaee6d2911bc0e2f4eeecd18295b59770a84023b5 と完全一致。
元Bridgeの歴史バイナリが一致したわけではなく、隔離した実閉包における一段の
型付き消費を確認しただけ。旧幅・残387・P38の全閉包は更新しない。
受理票と原ログは Isolated/THIRD-ISOLATED-DISPATCH-1207.tar.gz。
