# 原0203 strict経路の監査と再開順

## 再現可能な事実
- 旧厳格受理: h3-p37-exact-recovery/Continuation-0203/Official/log/OfficialD2AfterG290203.accepted は原source 45e9d78c411fcb7202966d190d740a3907c123f4da140155e21d0369890e8ec5 と元object 7089968be3c051e523bacae9b8e50d726ee1a954fd5fe07739e58875fe99eb73 を固定。Strict8.351s/3,323,404KiB、独立9.236s/2,878,240KiB、標準3公理。現在の廉価化source試験とは同一原文だが依存環境は異なる。
- 旧 replay-d2.sh: 0203/P36とCyclic→0113/P35→0027/BAND official→0005/P33等→2342の上流→BANDのBIO→CyclicのG29→GF5-0203の順。旧STRICTはD8 `delta-regular`、旧Kは `merged-k-regular` を含む。パス順の旧記録はあるが、現行ディスクで全部の先頭実objectをたどれる状態ではない。ディレクトリを広く足したり標準private/serverを捨てたりして旧環境扱いしない。
- D8 DELTA-REGULAR 287/287名前は現P37で到達。SHA違いはBandNormalizedKernelBridge1200のみ f7a5f2c6…→1d1b6977…。旧Git sourceはblob ff8b68bbb23a8680d629ccfc56072ae27dae6d69を0244604b74559661a5cd62201e63938354e3eab7から取得し正確に照合した。今の復元版との差はhpivへのchange文一行、importは両方BandExactNullspaceRowsだけ。旧F7 objectなし、この一行の復元はimport縮小ではない。K-ONLY-REGULARの到達11件でBandEndpointInput、BandExactNullspaceRowsのみ異なるが、K用別ルートであって厳格側へ混ぜない。両元objectは調査範囲で未回収。
- D8旧merged-K標準provenanceにはバイト数があり、2,424組で現在照合。private/serverは全てサイズ一致。baseはMathlib/Data/Fin/Tuple/Sort.oleanの103,216→103,304 Bだけが異なる。ハッシュ照合ではない、strict当時全packageの再現を保証しない。`D8-K-STANDARD-SIZE-DIFFERENCES.tsv`。現行直接境界の145は重複、6はこのD8-K台帳外。大きなpartsを意図的に削らない。

## 177行を正確に分ける
P37 partial旧監査1,558名、完全現行実検査2,420名。重複1,511、同一SHA1,510、違うのはHigherWideSqrtScope1828の1。新たに露出した909は「旧本来の余分な負荷」ではない。旧の監査は未回収祖先の下流で早期停止していたため。旧にのみ残る47は主として別ルートで置換（削除して数学を省けるという意味ではない）。
現在177行のrelink status表記中、56は別の固定SHAが判明している変更、121は比較すべき旧SHAが未知。内訳HIGHER69（既知差1）、Case3a38（既知差4）、SIX_ONE25（固定差25）、CENTERED16（固定差13）、ArchiveBinary14（差1）、Wide6（差6）、387 4（差4）、Wing/G9 4（差1）、LowLive1（差0）。RELINK-PROVIDER-ATTRIBUTION.tsvに集計。上記と『旧部分manifestの重複で差が一つ』は比較元が異なる。

## 次の依存手順（未実行）
1. 条件を増やさない旧strict選択の回収ではHIGHERが先。旧HigherWideSqrtScope1828 object 129aad0d…、旧直下HigherActualWideSqrtGridNarrow1828Light1828 object 4b1cbd2c…は保存済み。旧部分ヘッダだけで277名が判明、10 frontier unknown、現alternateは318名が実到達。旧側の文字通りのsource候補は10/10存在し、原名objectは0/10（HIGHER-ORIGINAL-FIRST-FRONTIER.tsv）。比較は現ルートだけに現れ、旧の判明部分にない69名/26.554MiBが置換候補、旧側の判明済みで現にない47名と未確定10枝も加わるため削減の確約なし。旧固定SHA・祖先の確認を先に行い、実一貫ルートだけを再試験。検証済みのalternateを破棄しない。
2. Case3aLocalAbstract0848は原source及び念入りな旧receiptがあるが、旧object 0789e005…と旧SharedSpineCase3aFinalActual（非Relink）の原名objectは未回収。現枝の置換可能と仮定した上限は94名/41.609MiB、旧構成の下流は未確定。既知のfixed-P・Schubert証明を再証明せず、原objectと元選択の回収を優先。
3. CENTERED差13の上流ではCyclicNumericの固有42名/14.131MiBが最大候補。ただし消費される実証人の枝であり、42を落とせると主張しない。現在の元OfficialAfterCenteredAndBandCheap自体は同じ旧SHAでstrict/K済み。旧source/receiptあり、親に保持済みの互換枝を比較し、元の小さな読み込みが実証されない限り広域の再計算をしない。
4. 旧A17先頭のpruned strict失敗を今回の圧縮pathで再走しない。原A17樹1315→1314名、旧live一枚932,808 Bの差で、3つのA17 pruneが現在の圧縮変更から到達するobjectは0。10 sparse案を全適用してもP37樹24名/9,217,520 B、P34/35だけ6名/2,938,136 B、D2 Liveだけ0。P34/35に見える今回変更はOdd5と2codecのみ、GF5/G29は後段。多段再コンパイルの費用に見合うかは未実証。
