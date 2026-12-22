# firstAxes / early 0711
対象は (7,7,17;29)。0615で元のGroupedBudget不存在と実P34所属は厳格・K受理済み。旧12回転類の再検証をしない。P35追加hitはa=5なので数学的非該当、ただし正規P35名付き所属は統合担当の増分橋待ち。
## 新しい実証人
Grouped以外の実29標点を各軸7,7,17の非零二進ベクトルから生成。Python xorshift32 seed1..122、最初の全階数833をseed122で取得（15.368秒実測、1=821、2=827、4=832）。元の接行列833×899、各列は3方向の積 y_j z_k / x_i z_k / x_i y_j。同じ元29標点で全方向を同時使用。GF(2)の厳密Gauss-Jordanから同じ行列の右逆候補899×833を生成。全833行をGF(2) XORで右逆積が単位行列に等しいことを外部確認。数値だけでGridSpanとしない。
- BinaryWitness.json SHA256 1aa36574b51f4ded17af1cf13694956e8b5c36e9a609266d6d6ba38aba2688f4。
- search.py SHA d97c024fd99fbfb2dd648b6983c1a41a988f8a80f3843e32534af4f479cad469。
- generate.py SHA 115f3df5aa8f27af238cf73077fe3a21b98e33c39663986c309dbc15e0f97439。
- 既受理 SparseTangentXor0258 object SHA 5586e0fc310532468b2f179bde2d16a0619d4751f17e265f6bc4177cee002071 = P35選択原本。判定checkRowはX,Y,Z,Bの同じTreeを読み、全binary右逆をFin索引で実接行列に還元し、grid_of_mod_tangent_of_modulus_le を経て標数0に移送する。
- Seven7717BinaryData0711、7枚の119行shard、Seven7717XorGrid0711 を単一dispatcherへ投入。目標 `RectangularH3.Seven7717Physical0711.grid_7717_0711 : GridSpan 7 7 17 29`。さらに `RectangularH3.Backwards107.valid_seven7717_0711 : Valid seven7717Hit0711` (singleton a=7,b=7,c=17) を投入。
- 認定は実際のstrict/audit/Kとreceiptの後に追記。H3Exact公式切断を統合担当が実消費するまで新規cut数0。

## 実受理結果
物理データ、一致shard 7×119=833行、最終GridSpan、Validの10モジュールをすべて正常 strict/audit/K 受理。標準3公理のみ、既受理トランスポートを使用。全receipt内の4 SHA照合完了。
- `RectangularH3.Seven7717Physical0711.grid_7717_0711 : GridSpan 7 7 17 29`：source 329e2c96eabb758e1cd09c4c778c22e19a7540307a08367655c1b649f9aa1b98、object 4e102fbe8ecc8884079feea35309afbdbe9f412e2674d4c2a60db373ddfc4714。strict2.581s/2599736KiB、audit2.108s/2569680KiB、K4.677s/2279508KiB。
- `RectangularH3.Backwards107.valid_seven7717_0711 : Valid seven7717Hit0711`、`seven7717Hit0711 : Scope := fun a b c => a=7 ∧ b=7 ∧ c=17`。source5e4de48d06a3f954296c4f0f1924bbef40b09b3da3cbfc8175223e0d6d4d2770、object137ed532f50c4402dbc53352a970027331c075aaf3382950d33e0e6a9fbeb482。strict2.062s/2808032KiB、audit1.830s/2785296KiB、K受理（METRICS参照）。
- 全証明は具体的833×899 binary接行列の右逆証人→有限体上全射→元GridSpan。以前のGrouped不存在を数学的不可能性とみなさず別構成で解決。新規公理なし。
- 正準P35に対する名付き単独live合成は統合担当で resource stop、P34真live＋一般増分橋＋a5非該当の論理を保持。P36公式cutは統合担当実消費待ち。全称early/firstAxes/smallDeficit葉閉鎖ではない：c=L+5, E=20≤3b=21なので、正規化6葉ではsmallDeficit枝に属する。
