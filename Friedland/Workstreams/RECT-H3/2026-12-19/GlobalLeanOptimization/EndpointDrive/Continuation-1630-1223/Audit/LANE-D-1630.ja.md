# 16:30 D (early / firstAxes) — actual partial witness after environment reset
基準 d1e45efc5e4aff5beaab23bdcc9b913345866571、Continuation-1550-1223。P50固定。新公式cut 0。a=6,d=2,3既受理は再検証なし。
環境が12/14にロールバックしたため、共通Lean/Mathlibと原依存の復元から再開。単一ガード、Lean4.33.1、-j1 -M3350、22秒(strict/audit)、17秒(K)、4450000KiB床、3公理。
## 新規厳格・独立受理：実7ブロック共通raw合成
Check/PartialPencilGlue1630.lean
```lean
RectangularH3.ShortPaper1630.grid_62021_of_one_partial1630
  (v : Fin 8 → Fin 3 → ℂ)
  (h : ∃ raw : Var 6 20 56 → ℂ,
      Function.Surjective ((partialMatrix firstEight1630 v).map (eval raw)).mulVec) :
  GridSpan 6 20 21 56
```
Var a b r := Fin r × (Fin a ⊕ Fin b)。partialMatrix : rows=Fin a×Fin b×Fin t, columns=(Fin p×(Fin a⊕Fin b))⊕(Fin r×Fin t)。第一・第二腕p所有者、第三腕全r。V24 C.1 row (6,20,21;56) 3/8^7, 192。
明示的所有者8*g+j、七ブロックへのラベル置換、Contact.simultaneous_surjectiveで原x,y同時、zは実ブロックのみ、元tangentMatrixの各列の像、全ブロック直和を合成。PacketTargetの重い経路を使わず既受理ProjectedTangent/ContactOpenを実消費。厳格9.518s/2678244KiB, audit2.272s/2629240KiB, K2.407s/2368844KiB。3公理。原2回の型失敗と第3回rewrite failureはCheck/r0,r1,r2で保存。
source SHA 8544f1de9502adf10d39490be0ce7c33fe740a32b8bf9a2b54b4841ffa0febc5
object SHA 2ac50be0f7922707169a7d579b646d4aeee339d4e64c043ba3d2d0de1baf5a0e
strict SHA 22eb86f2b697d8b83009a34a28aa273d9c6609da6ad87fcff4fd15658306485f
K SHA c5e1d1e271b28d0a62f98bbf92963a15a61938e6e92a0fe976d667502011559d
## 残る実証拠一つ（数値のみ）
V24原LCG seed1、mod127、X56×6/Y56×20/Z8×3。partial B(6,20;3,8,56) 360×376、rank360、Wを決定論的右逆として取得、AB=I+127Q。maxCoeffSum5347<8257、maxQ3446<8192、maxW126。生成0.583s、Numeric/paper62021partial.json SHA 30e3cb2ad23e1fcbf7ef038ba7a15a5812da1f55a44bae5fa315d103f4facbfa。数値生成をLean受理としない。seed探索なし。
旧ShortPaperPackedDigit1520をSeals/early-01.tar.gz.part-000..002全SHA復元、source ad129f72… object 0ce3b8e9… receipt/log一致。P50 closure manifestでPacked5Core ec11199a…、Packed5WideCore 7abed972…を原sourceからstrictのみで完全SHA一致復元。旧K再走無し。Check/PartialPacked1630.leanは実mod行列→整数リフト→固定vの複素全行階数へ直接供給する試作。現状検証中。Draft/DataはW/Q分割リテラルと360行証明書、未起動。
## 幅帰納の残り
Draft/WidthSixOneEven1630.lean は b<20 rank3b−3, b≥20 rank3b−4 (a=6,c=b+1)。偶bの新ジャンプ基点(6,20,21;56)が通れば旧small seeds/既受理幅帰納から偶幅全称へ。奇bの別基点(6,21,22;59) はV24 table 22/59 (1474)、今回数値再生成禁止・原証人未回収。両パリティのGridSpanと真early Q consumerは未完成。全域H3未完成。
## 第二の新規厳格・独立受理：実partial packed健全性
Check/PartialPacked1630.lean（r0型・binder失敗はpacked-r0に固定、r1受理）
```lean
RectangularH3.ShortPaper1630.partial_surj_of_packed127_1630 {a b t r p : ℕ}
  (s : Fin p ↪ Fin r) (X Y Z W Q : Tree)
  (hW : ∀ q : Fin (p*(a+b)+r*t), goodWord (a*(b*t)) 127 (W.at q))
  (hQ : ∀ u : Fin (a*(b*t)), goodWord (a*(b*t)) 8191 (Q.at u))
  (hCoeff : ∀ u : Fin (a*(b*t)), checkPartCoeff a b t r p s X Y Z u=true)
  (hRows : ∀ u : Fin (a*(b*t)), checkPartRow a b t r p s X Y Z W Q u=true) :
  ∃ raw : Var a b r→ℂ,
    Function.Surjective ((partialMatrix (t:=t) s
      (fun u k => (factor127 Z u k:ℂ))).map (eval raw)).mulVec
```
mod127実行列の右逆、係数和<8257によるradix1048576桁独立、既受理pack不等式・digit decoder、実整数行列から複素へのdet非零移送。旧ShortPaperSparseの複雑なtangent全体出力を使わず、原固定vの真partial行列を返す型へ。
厳格6.796s/2681364KiB, audit1.889s/2629912KiB, K2.611s/2370328KiB。単一ロック待機74.845s、保持11.445s。許容3公理。
source SHA 0bd6132dc0c01063a60fd5063708b98b159d0b6ea6f61cf8a94afa3919809be7
object SHA ce9646c76a95be75dc68a423f96beb385abe685e554e7f639075d356c03f03bb
strict SHA d768f51fe1891ea16949681822eb1e78c6c0012f09238d53701038cdbeeefc1c
K SHA 6b1144bb549241e1fab2a51bd5b8f793073a0e4b3bd6e83bafa1d67b7891dbab
次の唯一の証明義務：Draft/Dataの固定W/Q/X/Y/Zを検証し、全360 hRows/hCoeff、376 hW、360 hQを供給する。GridSpan合成ソースはDraft/Data/Partial62021Grid1630.lean、未検証。原seed探索は不要。
## 原固定データと行の検証開始（16:48）
Check/Partial62021WPart01630, WPart11630, QPart01630, QPart11630, Data1630 の5件は厳格/audit/K受理。データに公理なし。各object SHA・pure logsは同ディレクトリ .accepted に記録。共通Data strict2.693s, audit2.065s, K2.362s。最初の16行をBlock0001630の四定理で実受理: Rows0/Coeff0/W0/Q0。strict5.624s/2808588KiB, audit2.026s/2632372KiB, K3.949s/2539188KiB。全360行にむけ48行ずつ検証、16:50以降新投入停止。
注：Check内の一部ソース先頭の "DRAFT" コメントは検証開始前のもの。受理の有無は .accepted, 実ログ, ACCEPTANCE.tsv で判定し、受理済みSHAを変えるためのコメント再編集はしない。
## 16:51:39 JST 最終確定：無条件基点GridSpan
```lean
RectangularH3.ShortPaper1630.grid_6_20_21_paper1630 : GridSpan 6 20 21 56
```
Check/Partial62021Grid1630.lean；全360物理行/係数和/商Qマスクと全376右逆Wマスク、零から終端まで9つの受理済みBlockを同一固定W/Q/X/Y/Zで実消費。PartialPacked1630の標数0リフト、PartialPencilGlue1630の共通raw7ブロック実合成への無条件入力を供給。strict 3.630s/2683100KiB、audit1.702s/2632332KiB、K2.667s/2373148KiB、許容3公理。
source 1a3573c8d5903378cbde1fd44a5a4e4f008b744c2dcfa4067b35b636d371ec59
object d479402925bd1dd7213bdeec4efa45367e0a9b9a6920baf1fe63792bbe7e8894
strict f268d04437435e475489d9decb563ece988e3d9e53a920819eba95349c08c0cb
K 5a448de3d8218bef6568db538d1ea12ec7060735ac58d1ef7a1a1c8347152cc2
新規無条件GridSpan 1基点、公式cut 0。早期幅帰納(偶b全域)の旧実証人を回復してDraft/WidthSixOneEven1630.leanを実消費することが次の最小義務。奇b≥21の旧基点(6,21,22;59)は別未供給。P50、既受理a6 d2/d3固定、early全葉未完成。今回の新投入は終了。全17新受理のSHA・実時間・RSS・ロック時間はCheck/ACCEPTANCE.tsv。各. accepted個別ファイルも保存（空白なしの拡張子.accepted）。原(6,20,21) partial certificate再計算禁止。
