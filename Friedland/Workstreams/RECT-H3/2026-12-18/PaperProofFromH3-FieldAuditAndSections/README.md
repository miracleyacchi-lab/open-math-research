# 長方形H3：13項目監査と実接触のLean化

固定親 `6fcebb464769638d6e71df430fba6d4fdc4d60cd`。 [13項目別の現在地](STATUS.ja.md) は、全範囲の Lean 証明と部分補題を区別する。今回は完了項目の数を増やしたという主張ではない。

- CENTERED: `CenteredMaskChoice` は bitset の OR/shift 判定の厳密な意味を与え、配送量が到達可能なら強制分を含むマスクを得る。`CenteredMaskRoster140` はそのマスクを実際のラベル順へ写し、配送量と強制ラベルを保存する。全対象で受信容量を同時に満たすかは別。
- PROJECTIVE: `ProjectiveCoordinateNonfull139` と `ProjectiveNonfullContactSpan139` で、非満支持の実接触和を本物の放射空間で割って (S=P^\perp) を得る。動くヤコビアンの持ち上げを別仮定にしていない。一般位置の最大階数と支持の仮定は維持する。満支持側は `ProjectivePolynomialConormal140` と `ProjectiveStoppedHessian140` で多項式余法線・停止標点の局所方程式を前進させた。
- FORTYEIGHT: `FortyEightActualContactWidth140` と `FortyEightMixedWidth140` は真の接触旗から、同じ標点での外部階数費用の上界を導く。異なる標点の接触次元が等しいと仮定しない。適用するカタログ行と実際の接触寸法の全域被覆は残る。
- `LateSmallDeficit140` は a≥13 かつ E≤3b なら c≥L+5 を保証し、第3行の先行枝の条件を簡略化する。小欠損の階数定理そのものではない。

すべて厳格 Lean と独立カーネル検証のログを保存。公式チェッカーと提出は未実施。
- FORTYEIGHT: `ActualMixedTrueSections141`、`ActualMixedFreeOrbit141`、`ActualMixedInvariantSections141` で、実接触方程式を投影した Hessian の多項式行列、所定の接触ベクトルを通る多項式切断、置換で不変にする操作を接続した。実際の全選択・分岐の被覆はなお別。
- SIX_ONE: `SixOnePivotCofactor140`、`SixOnePivotChart140`、`SixOneCommonCandidate140` は共通の余因子で正規化した候補を構成し、各部分ブロックを同じ一つの非零スカラーで比較できることを示す。全受信側の同時条件は未完。
- `ProjectiveStoppedMarker140` と `ProjectiveActualStoppedMarker140`：対象標点の第一・第二因子速度をゼロに固定し、他の標点が動く場合の実 Jacobian 微分を検証した。満支持で必要なすべての右辺をこの変形で実現する結論は、この二つだけからは出ない。
- SIX_ONE の同時化について、各受信先の実全射と非零チャートが個別に証明されれば、一つの共通パラメータを取れることをLeanで検証した。元の標点を消去する多項式商の核も確認した。各実受信先で仮定を与える配置・三腕の持ち上げが未完。
- `ProjectiveFullContactStopped140` は、各 (G\in Z) が停止標点を保つ同じ実一次変分で実現できるなら、満支持側の停止標点の消滅条件を導く。`ProjectiveActualFirstOrder140` はその一次方程式を元のヤコビアンから同定する。全 (G) に実現を供給する部分はこのパケットには含まれない。
- `ActualMixedPacketRank141`：同じ標点で一度得た混合方向の独立性を、実際の放射方向で割った商における多項式階数として、一つの開集合に拡張する。
- `ActualMixedSectionPacket141` completes the common polynomial lift construction from a pointwise generic packet of independent genuine radical lifts. Its output is a single covariant family with independent actual directions on one principal open. Existence of the input packet in the full-plane mixed geometric branch and the all-format dispatch remain separate.
