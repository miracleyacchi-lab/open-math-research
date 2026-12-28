長方形 H3 の第四入力 U4　実際の結論と再検査の入口

U4 の全域は未証明。外部提出はしていない。H3_U4_Split97.zip の検査済み52本をすべて含み、旧幾何4定理と元のU4を実際に接続した検査結果を追加した。
STATUS.tsv に載せた各モジュールについて、警告をエラーとする Lean と別プロセスの leanchecker の両方を通し、ソース・実行結果・生成オブジェクトのハッシュを保存した。既存の全親をソースからビルドし直したわけではない。
ORDER.txt が検査順、RESTORE.ja.txt が再現手順、verified/ が合格した証明、pending/ が検査の完了していないソース、related/ が他の作業場所での成果。prior/README26.ja.txt は以前の段階の記録であり、現在の範囲については本ファイルを優先する。

カーネルで旧4本を代入した結果
  replay/VerifyU4.lean が、元の .olean 内から実際の証明項を取り出す。環境は Sixty と標準の Mathlib。旧定理の型だけを新しい公理に置き換える操作はない。必要な宣言を再帰的に収集し、2つの構造体では型と構成子を同時に処理する。doCheck=true の addDeclCore で1,387宣言を再検査した。指定された4本と Test、元の RootPortFourth198 と hard の定義を含む。標準の親と Mathlib は通常の import である。
  replay/VerifyU4.log に4件の kernel verified がある。下記の定理名には RectangularH3.Upper.Link. を付ける。
    allUpper　Link.joined に Bank29 の旧4定理と Test を代入した結果。最初の試行と最終試行で確認。
    actualU4Three　任意の P に対し、元の RootPortFourth198 P と、highScope P、short (groupScope P)、short (parityScope P) に制限した各 RootPortFourth198 の連言が同値。明示的に構成した型と推論した型を Kernel.isDefEq で照合。
    actualGridThrough61　Strict、48≤a、L<c、3b<E、E≤6L、61≤b で GridSpan a b c R。
    actualGridTest62　Strict、48≤a、L<c、3b<E、test62 のもとで GridSpan a b c R。test62 は E≤5L、62≤b かつ E≤6L、(s+3)²L≤ab、4abL≤(c+L)²、abL+11L(c+L)≤c(c+L) のいずれかを意味する。各条件は十分条件。
  特に上記の後二件により、U4の前提のもとでは E≤5L または b≥61 かつ E≤6L で目的の GridSpan が得られる。これらが以前の統合で除外済みの範囲とどれだけ重なるかは未集計。
  52本の通常モジュールは STATUS.tsv を参照。上記4件は実行中にカーネルが受理した定理である。検査プログラム・証明項を作る入力・結果ログを再現できる形で別に収録した。これらは追加の4モジュールとして数えない。最初に allUpper を確認した後の大きな .olean の書き出しは終了コード −9 で止まった。未完成ファイルは同梱しない。最終の検査プログラムは書き出しをせずに完了する。統合用 .olean の生成、統合用 .olean に対する別プロセスの leanchecker、pending/ の通常形式での一括ビルドは未了。U4を証明済みとして提出できる段階にはない。

公式の入力
  L=a+b−2、R=⌈abc/(L+c)⌉、E=ab−R、s=⌊E/L⌋、Y=E mod L とする。
  sources/Root269.lean の Unified269.exactH3 が H3 と U2・U4・FA・FB・FC の関係を与える。U4 の全型は evidence/Inspect309.log の RootPortFourth198 を参照。4≤a≤b<c<(a−1)(b−1) に加え、範囲 P、同じ天井ランクの第三辺の右端、L+5≤c、3b<E、48≤a、highAllNatGate0218 の否定、CurrentP71.hard が前提。結論は GridSpan a b c R。sources/TopBridge.lean の fourthAt は最後の hard 条件を任意の述語 H としたもの。
  第22・23・24版について第8.97～8.102節、第8.105～8.110節、第8.111～8.116節、付録V.3の該当抜粋の4組は、それぞれ同一のバイト列だった。sources/edition.tsv に原ファイルと各抜粋の SHA-256 を収録。論文全体の一致は主張しない。

直接証明した範囲
  verified/UpperPort.lean の doneGrid が代表。48≤a≤b、3L≤2c、3b<E のもとで Y=0 または L+11≤s(s−1)+2min(s,Y) なら GridSpan を得る。余りのある場合のより細かい条件は UpperRemainder.lean、偶奇を不要にした不等式は ParityFree.lean。高欠損の判定と両立しない範囲は UpperBand.lean と GateCriterion.lean。Results.lean の実例では (49,49,1104;2209)、(48,48,387;1854)、(58,114,335;4387) を検査した。
  SharedGrid.lean の sharedPoint、sharedEven、reuse は式（97）のうち、既存の二切片の費用条件を満たす場合を GridSpan まで証明した。たとえば (48,48,326;1789)、(48,48,327;1790)。ただし Overlap97.lean の priorBatch と oldExamples により、今回の小範囲 commonFive で共有点を二切片に割り当てられる場合は、既存の Outside.Batch.test が既に真になる。sources/Fourth268.lean と Root269.lean により本来の範囲から除外済み。追加の閉鎖件数には含めない。

旧幾何定理との照合
  検査した箇所は式（49）の切り詰めと式（89）の割当て。FiveReady.upThroughFive、PartialFunds.throughSix、Clip62、Band62、ThirdTest.thirdTail が、既存の幾何定理の適用に必要な整数条件を与える。comparison の記録は旧 .olean から抽出した実物の比較。定数名を対応させた20定義は型と本体の構文木が一致した。Accept89 を展開して Test を代入し、4定理の型の一致も検査した。
  FinishUpper.lean の Link.joined は Bank29.apply31、Bank29.Fan49.grid、Bank29.Fan49.gridPartial、Bank29.apply89 に対応する定理を引数とする。rejection は最初から4つの適用条件を否定した範囲 rejectedAll P に限定した同値。これらを単独で全域の結論と扱わない。

  Clip61.lean の mid61 は b=61 まで適用範囲を広げた。端の幅では p≥316 のとき p(E−p)≤103041 および B(p−w)≥392×263=103096 を使い、p≤315 のときは式（49）から得る制限で元の評価を回復する。Sixty.lean の smallFinal は既存の定理を代入した後、残る小さい場合を b≤60 に絞る。cap600 は commonFive と b≤60 から c≤600、R≤3009 を直接証明した。
  
残る三つの範囲
  FinishUpper.lean の remainingThree は既存の除外と数値判定を適用後の領域を次の3つに分ける。下記は説明用の必要条件。厳密な定義は Sixty.lean の finalThree と FinishUpper.lean の highScope、groupScope、parityScope にある。
  1　E>6L。特に 3L≤2c の側では s≥6、Y>0、ab<(s+3)²L、s(s−1)+2min(s,Y)≤L+10、8s≤L が必要。highNecessary にさらに二つの制限がある。これらを満たす全点の GridSpan を示す必要がある。
  2　48≤a≤b≤60、3L≤c≤600、R≤3009、5L<E<6L、Y+30<L。Whole97.lean の Shared97.exactRank で補題8.20の式（97）の全数値条件を m=1,2,3 のいずれかで確認した。組の最後の端数も含む。式（97）だけで共有点の接空間を結論することはできず、第8.106～8.110節の割当てと独立性が必要。Pairs152.lean が扱う二切片の数値確認と区別する。
  3　同じ小範囲で L≤Y+30、L と Y の少なくとも一つが奇数で、既存の偶奇を含む支払条件 covered が成立しない場合。第8.100〜8.104節の奇数需要を対にする部分、または別の既存 GridSpan 定理による解消が必要。

数値診断
  evidence/ledger97.py は 48≤a≤b≤61、5L<E≤6L について第三辺からと欠損からの二通りでランク区間の右端を列挙し、同じ10,166組を得る。余り0が100組、直接の対の条件が1,527組、共有点の判定に進んだ7,548組のうち二切片による既存判定が1,535組、偶奇側が991組。P や hard 等を適用する前の集計であり、公式のU4の残件数や進捗率は表さない。この表から Lean に証明済みとして渡した数値はない。
  evidence/capledger.py で b≤60 までに制限すると、既存の除外を行う前に8,675組。最大の第三辺は600、最大のランクは3,009で、両方とも (60,60,600) で達成する。
