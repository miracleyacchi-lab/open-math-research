# P38：10:34再開位置と未起動の理由

基準4aa7f96ba5bd860ce8ea0686dc945320ca63257f。
現行公式同値は RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
H3Exact ↔ Ends scopeAfterG29D2425660203。EndsのStrict・Scope・Cap、祖先条件、
expectedの元定義を変更しない。

P38の原ソース Continuation-0857/OfficialReplay/OfficialD242772AfterP370203.lean
（SHA-256 01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2）
を変更しない。元の二入力 OfficialD2AfterG290203 と GF5ShardF42772Grid を使用する。
固定D2点の受理オブジェクト ffaf01477828a3f954206fe59ca77a85eade53b77df117e58342c23fea3670d1
は再計算しない。消費後に監査する三宣言：

    RectangularH3.Backwards107.valid_fixed_d2_42772_0203 :
      Valid fixedD242772Hit0203
    RectangularH3.Backwards107.official_after_g29_and_d2_both_0203 :
      H3Exact ↔ Ends scopeAfterG29D2Both0203
    RectangularH3.Backwards107.no_second_deficit_after_g29_and_d2_both_0203 :
      {a b c : ℕ} → Strict a b c → scopeAfterG29D2Both0203 a b c →
      deficit a b c = L a b + 2 → False

今はP38自体の厳格/K/名前付き監査を実行していない。別に実施された
ThirdOfficialAfterRestored387Endsの診断は、元の保管オブジェクトを
辿ったインポート段階で ThirdAllocationPacketDispatchNext 欠損により停止した。
P38本体・定理の数学的失敗・時間切れを意味しない。
A16の5幅が共通に依存する ThirdGridReceiptBridgeNext と、旧0115 CENTERED祖先は
いずれも必要。A16の各幅試験は優先しない。旧CENTEREDについては
../Recovery/Centered/RESUME.ja.md の原アーカイブを回収してから進める。
元オブジェクトは先にハッシュ照合し、未復旧の祖先だけ正規ソースから再構築する。
復旧済みの旧SIX_ONE/PencilWideGlobalを別版に置換しない。

ヘッダ選択の復元は Continuation-0453/P38-headers-last.tsv と
Continuation-0857/OfficialReplay/Phase5-headers.tsv および 0922/0945の正規受理物。
今回の snapshot-accepted.sh は各試行に別のローカル候補表を割り当て、
同じ表を後続試行で上書きしない。SELECTED.tsvは証跡（モジュール、SHA、ヘッダ）
であって入力パス表ではない。原アーカイブを復旧した別環境では元InspectHeader.leanで
候補入力表を再生成する。両側完全閉包が空ディレクトリで満たされた場合にのみ、
0857の run-closed.sh で元P38を検証し、新たな第2欠損層除外を記録する。

- ガード付きヘッダ再選択で、SharedSpineActualSchubertReferencePivot の原 object を
  追加した。以前の根や旧点の確認は再走せず、元P38を起動していない。
- Earlyの旧アーカイブから回収した A17 分割バイナリは、平坦版と配分データ・定理型
  が一致するだけでは元の消費側の完全なピンではない。原バイトの保管とは別に記録し、
  ここでの閉包選択には入れない。同一環境で必要な末端消費の検証前に混ぜない。

10:34の差分：
- PureRadical → NativeJ と HIGHER NoDiscountMarkRoster → IndependentNoDiscountRoster
  → IndependentRawTwoMark は元ソースの二相再構築。ソース・元SHA照合は SpineRecovery。
- P37/P38の正式な比較は FinalUnion 選択から記録。旧原点を再計算せず、依存完備前は
  公式P38の3宣言を起動しない。共有ロックの待機と未起動は証明失敗と区別。
- A18B2 split は隔離閉包で元リテラル配分との定義的等号と、元split証明から同型の
  allocReceiptNext への実消費を二相受理した。数値判定の再実行ではない。
  共通 ThirdGridReceiptBridgeNext → ThirdAllocationPacketDispatchNext が欠けているため、
  元幾何 pack/387/P38 への採用はしない。既存モジュールや消費側受理票を上書きしない。
