# 剰余セルから目標荷重への Lean 接続

第4版を固定。既存 paired 1,208形式、Hall 14形式・positive 322形式の無条件GridSpanを保持した。

## 配送の一般定理

1. CenteredResidueDeliveryBridge は二値rosterの積を一次化し、実供給と需要の差を隣接する三つのroster差の一次式へ変換する。端点下界から共通の整数平行移動が全ドナーの供給範囲に入ることも示す。
2. CenteredResidueDeliveryPrefix は、その一次差分と余剰の差分を望遠和にし、既存CenteredFloorResidueを用いて剰余だけの式へ等式変換する。均一定数Cは余剰との差で消える。
3. CenteredResidueCells は、格子上の剰余が切断間のセルに入り、roster・強制側を決めるキーがセル内で一定、目標Yが単調非増加であることを示す。
4. CenteredResidueDeliveryLink.phase_target_lookup は端点・偶奇の照合から任意の剰余の値を検証済み区間に入れ、固定個数の二帯選択を構成する。表引きが失敗した場合は不可能となる区間を返すので、欠落キーが証明に混入しない。各ドナーの別証明もマスクデータも要らない。既存の実装に対する残りは、実パラメータの全許容形式について剰余セルの端点照合を供給し、構成された選択に対する容量と実Planを示すこと。前回Pythonで容量検証した特定マスクと、今回の任意の区間から作ったマスクを同一視しない。
5. CenteredIntervalCertificates は個数の範囲、連続する偶奇区間の端点、目標との偶奇一致をチェックし、既存のstride-two constructive theoremから選択を作る。キャッシュに個別マスクは含まない。

## 容量

CenteredCapacityGate はサイズ・最大値と一次モーメントの二つの経路を一つの条件に合成した。前回の整数集計で生のマスクに依存しない457,921受信先に適用できる一般定理だが、457,921行それ自体がLeanで全件再生されたわけではない。残り484,888受信先の定数区間ルートは保持。容量段だけの5.169秒と、生成・配送・実Planまでの全工程時間は比較しない。

## Hall / positive

両枝を一つの既存可除構成に移せる。N=abL、E=floor(N/(L+c))>0 を選び、a∣Eまたはb∣Eを満たすとき、第三軸の許容範囲は
[max(c_min, floor(N/(E+1))−L+1), min(c_max, floor(N/E)−L)]。
この端点条件から公式GridSpanへ直接接続する CenteredDivisibleIntervalEndpoint.grid_of_divisible_clipped_interval が、実際の既存幾何をimportして厳格Lean・独立カーネルに合格。有限行やマスクをその theorem に格納していない。
別の全件整数監査で前回336形式と重ならない positive 11,188（aのみ7,504、bのみ3,448、両方236）、Hall 195（123、62、10）を確認。これは適用形式数の集計であり、全11,383事例を別々にLean再生したという意味ではない。Hallのポテンシャルから実多パケット配置への一般接続と、残余positive全域の正式Lean化は未完了。

## 他領域

- 狭幅 U35Final は全実データによる厳格Leanと独立カーネルに合格。NarrowFinal28を保持。MidLowerResultとMiddleFinal28は別で、まだ全合格ではない。
- PROJECTIVE: 正規化142の実曲線との同一基点輸送、選択列を固定する方向だけのliftからの全射性を、実importで厳格Lean・独立カーネルに通した。実極大階数点での曲線・lift、指定Gale速度、実旗と費用条件を全部供給したSpanAtではない。
- ElevenCore: 実core寸法から隣接ブロックと添字同値を構成し、同じ六つの実core graphを入力に既存の共同密度補題と47補正・3予備行を合成する定理を独立検証。六つの実graph配置そのものの構成、実記録とファイバー上界、費用矛盾は残る。 保存した ElevenIndexedBridge は試作で、検証済みの添字同値は ElevenCoreAxisReadback。
- CORE_FANS: 同じ実商Qの恒等式、基点幅のguardの保持、実方向の列から596を呼ぶ分割接続が厳格Lean。実標点から全方向の曲線を同時に供給する完成版・独立再生は未検証。
- BRAID: 逆行列を格納しないSchur補・三角因子の一般証明を厳格Leanと独立カーネルで確認。代表25受信先の既存有限体計算を保持。局所検証は全矩形行列・最終循環貼合せの証明ではない。
- その他: 第4版の原典と検証済み出口を維持し、新しい全域出口は主張しない。公式提出・担当変更なし。

## 実行上の判定

文字列版を単一モジュールで一括評価すると3,350MiBのLean上限で停止した。上限を上げず、6bitずつのNat圧縮・内部80件・1モジュール320件へ分割。各断片は復号後の行数・区間数・偶奇・端点を独立に照合する。全断片の受理と全許容形式の端点表引きは異なる主張で、前者だけでは後者を含意しない。

旧・等差マスクの比較は同じ (25,77,159)、同じ実Plan、同じ核で行う設計。未圧縮の実重みを直接比較する版はメモリ制約に達したため、両方を同じprefix方式に切り替える。通った容量単体の旧測定を全工程の高速化に読み替えない。

BRAIDの局所実測: g=0の先頭48×48の三角積は厳格18.909秒、独立54.973秒、最大3,241,312 KiB。次の48×48 Schur因子は厳格合格。96全体に必要な残りのブロック積と元座標への読戻しは別項目として扱う。

この更新時点の分割Nat表は3/8断片、960群・1,077区間が厳格・独立検証済み。全2,606区間と全許容形式の表引きは未完了。CenteredEndpointCheck は端点の有限判定を上記の存在証明に渡す一般定理として独立確認済み。

再現: 前段の IntervalCertificates/donor_residue_endpoints.py に固定 centered.py を入力して区間JSONを得る。generate_packed_nat.py で CenteredPackedNatTable.lean を生成し、split_packed_nat.py で8断片へ分割する。CenteredReceiptNatCodec と CenteredIntervalCertificates が前提。各断片を厳格Leanでビルドした後、独立leancheckerを実行する。文字列版や巨大逆行列への切り替え、native_decide、上限引き上げは不要。
