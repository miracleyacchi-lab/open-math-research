# G29 0005 / Receiver0
基準：前回2342既受理の配置・Start・PhysicalStage・NativeGroup・補完0–8・receiver0実整数予算を固定。旧1192テープは実行せず、1224生成のみを維持。公式根を変更せず、旧G29の34/38成果を再検証していない。

## 両相合格（詳細はACCEPTANCE.tsv）
- ReceiverReverse: 固定gの実工夫。逆巡回で、前段で凍結した実Yを隣接商の頭とし、選択済みの全座標列をFin.appendでそのまま保持。真のN核、F=Q∘Y、次段の単射/全射を追跡し、最後に座標ごとのK本からplacedProductsの全射を実際に消費する。まだ入力は実配置用の n,m,NativeCoefPack,PackageValid。
- GroupKernel: 選択groupから評価ラベルを外した制限の独立性を、残りの補集合の列がK以下である場合に完全full-spark小行列へ拡張して証明。別のランダムな核基底を仮定しない。
- ReserveRead: original groupの実キーから予約表membershipへ、逆に予約表からnativeGroup=同じ受信先、cost=1+dへ戻す。これは実補完列と予約支持の非交差の供給に使う。
- NativeCoordinateHead: 固定した実Y_gの標準座標射影の全射と核の正確な一致。一般の標準座標頭/tail embeddingにも同じ主張（次元のみの仮定による置換ではなく、標準座標列の独立性と正確な射影を証明）。

## 実装ソースの残工程
ACCEPTANCE.tsvに無いものは未受理。便利な順序：
1. ZeroPlan（literal fill表を donor×coordinate で読戻し、同じFin Mの補完列に埋込、予約の選択）、ZeroBudget（前段数・追加数・終端Kの有限和、既受理literal g0予算を消費）、GroupSupport（60組の正確な範囲と補集合K以下）、PackageFill（予約通常列・切詰めN・異なる元補完列の独立性）、ZeroPackage（PackageValidからfreezeした実reverseを使う受信先0の座標行列）。
2. ZeroLocations/NativeZPlacement/NativeZQuotient/ZeroRawSeed（予約・補完の元Fin608ラベルの同一点からQ0の指定標準座標、およびg+prevの正確なZ頭）。RawBanksのreverse→owner familyを使用。Raw constructionはlane4のnativePointRead経路を再利用できる。
3. PhysicalTailRead と ZeroProjected の実原接列への読戻し。lane4の `cyclicProjectedCompletion0005` は普通の元第一腕も含み、tailのみの `cyclicProjectedTail0005` では不足。局所pivotだけでnative cofactor basisの全kernelを読戻し、全G29RawFrameを局所選択の前提にしない。同一t 上の受信先0の原Completion行列に使い、座標/K列証明だけをrank扱いしない。既受理ExactRoster/Headを使う。
4. g0の `receiver_zero_native_projected0005` が真に厳格/独立合格してから、gパラメータと補完表9–24を広げ、有限個非零minorを同じ原raw環に乗せ全25を同時選択しhTailとGridSpanへ。今回はこの型をソースに明記したが、receipt無しで達成ではない。

環境：以前と同じ strict22/独立17、Lean4.33.1 -j1 -M3350、共有guard、4,450,000KiB 値、標準公理のみ。共有ロックは別の正当な検証のため2分以上待ったが無断解放せず、未検証と数学的失敗を分離。診断ログを再試行結果と分けて保存。再開時は既受理に再投入せず、実際の停止箇所から。最終hTail、無条件GridSpan、公式カットを今回の検証状態に従い明示する。

現受理 `nativeZPlacement_literal` は、元ラベルの配置指定がある場合に標準座標単位ベクトルを読む。`nativeZPlacement_head_projected` は元g＋prev頭部を零へ送る。選択表との同一点照合（ZeroLocations/ZeroRawSeed）と実Completion列のspanはまだ未合成。23:42で存在していた端点0の各26座標23列という整数結論と明確に区別する。

後半診断：CompletedSpanのテンソル座標span一括は通常strict22で停止（独立未実施）。次に reverse_final_membership0005 を独立モジュールに分け、座標列のtensor読戻しを小分けで消費する。ZeroLocationsのフィルタ列分離は、List.nodup_appendの最後の述語を要素ごとの不等式に直したソースを保存（未受理）。ZeroPlanの最終修正版では Sublist 持上げの関数型を Nat×Nat に固定し Function.comp_def を明示した。いずれも受理とは区別。

終了時追記：`reserve_and_fill_independent` を両相受理。元reserveの通常係数、切詰めた核係数、元ドナー内の互いに異なる補完係数を支持分離で同時独立にする。具体的なreceiver0表の埋込み・列数別Fin同型をこれに渡す ZeroPlan/ZeroBudget/ZeroPackage は未受理。NativeZQuotientの最後の等式（頭部embedding適用と元添字）修正版は次回検査のみ。00:18:30以降は新規検証を開始しない。
