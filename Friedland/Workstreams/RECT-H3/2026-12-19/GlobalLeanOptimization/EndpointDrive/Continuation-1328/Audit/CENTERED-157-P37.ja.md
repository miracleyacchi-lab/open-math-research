# P37 CENTERED候補 (25,76,157;1166)
対象は P37 の Strict ∧ scopeAfterG29D2425660203 ∧ Cap scopeAfterG29D2425660203。上流縮約を落とさない。

## 算術と原述語試験
L=99、Upper=1800、expected(c)=1166, expected(c+1)=1169、E=734。絶対rank breakなので、任意 P について Cap P 25 76 157 が成立する。Scope所属は別。centered の全仮定（25≤25≤47, 76<100, 104≤157, 163≤198）を満たす。
Matching 3回の上限は1859, 3326, 9944で、各行の必要値1900, 3925, 11932に届かない。
Spare 2回の右辺は11792, 3866で、必要値11932, 3925に届かない。
偶数Pencilは偶幅76を第三軸にした場合だけ残るが、第一辺制限下の最大t=25では必要2*3925に届かない。
奇数Pencil主向きは2E≤tLから t≥15、78*15>1166。混合Pencil主向きは t≥15, E≤uLから u≥8、77*15+3*8=1179>1166。回転した偶c=76は奇数条件と矛盾、第3回転は2*11932≤2*1166+t*231 と t≤76 が矛盾。
出典は PencilWideGate.lean, MatchingCases.lean, MidSpareCritical.lean, PencilOddGate2320.lean, PencilMatchingGate2342.lean。
Centered157NativeGates1328 の新規受理状態は共有dispatcherのreceiptに従う。

## 公式Scopeの最小残り
P37後段の固定cut（BAND, G29, D2, D8, A17, A16）は対象の軸／寸法が相異なる。HIGHER静的予算は E≤2L に失敗、広幅平方根は b≥350に失敗、Case3aは 2E≤3b に失敗。balanced/adaptive quotaは348≤⌊b/2⌋に失敗。adaptive remainderは E−L=635 で 2*(E−L)≤L に失敗。D2は E=L+2 に失敗。同じ c+1 のrank breakはP37および各祖先 Cap に適用。
P37 Scope 源泉は h3-p37-exact-recovery/Continuation-0203/Official/OfficialD2AfterG290203.lean。同ファイルの p37_second_remaining_0203 による (4,27,72) の既合格生存証明とは異なる。Centered157ExactP37Pending1328.lean は同じ祖先列を実際に消費する候補で、完全P37原import閉包の未復元のため起動していない。簡略化した前半ScopeをP37そのものとはみなさない。

## 原幾何
RectangularH3.Centered.FloorRoster.NewBandPilot.exactGrid_25_76_157_band :
GridSpan 25 76 157 (expected 25 76 157)。
原ソースは centered-singleton-restore-and-run.tar.gz:base/CenteredPaired157Actual.lean。固定Git blob f8a489ae2ab146c37d9a5a28079547984c6f7c8c、アーカイブ SHA-256 17126acd2fc2ef047deb81a58bf1958a7159fb420f336316b540fec0c6f3bff5。受理された CenteredHistogramLabels、CenteredOverlapAudit、CenteredOverlapReceiptAudit を再走しない。次のready原モジュールは CenteredCacheAudit と別枝 CenteredUniformCapAudit、直列では CenteredPrefixAudit→CenteredPhysicalTicketRead。52件のsource-only祖先の集計は1300の CENTERED-25-76-157-FRONTIER.tsv。
既知の選択 .olean アーカイブにはこのendpointのオブジェクトがなく、元 GridSpan を現行環境で新実消費できていない。この経路はP37からの新公式除外ではない。最短で確実な現行候補は別証人の回収より既受理端点 (4,27,72;77) の P38 実消費を先に閉じること。

全58切断の原条件照合は CENTERED-157-CUT-CHAIN.tsv。Scopeの数学的入力は条件表で追えるが、Leanの exact p37 theorem 未起動と区別する。
