# 正式なH3命題から逆にたどる紙面証明：共通射影記録

[前回の本文・第5節](../PaperProofFromH3/Main/PROOF.ja.md#5-全射の証明を要求する互いに素な範囲) の第10行に差し込む補証。
[更新した本文](Projective/PROOF.ja.md) に接続順を組み込んだ。

- [同じ実標点列での共通記録](Projective/PROJECTIVE-GLUING.ja.md)（M）：固定出力で得た微分条件から、全出力を同時に扱える一つの商写像への接続。元の PROJECTIVE_RECORD を補間から書き直したもの。
- [有理数被覆の適用条件](Projective/PROJECTIVE-COVER-AUDIT.ja.md)（M+C）：固定コミット 6749ad4 の PROJECTIVE_COVER に対する閉区間・整数丸めの照合。厳密有理数の [再現コード](Projective/projective_cover.py) と [ログ](Projective/PROJECTIVE-COVER.log)。通常の python3 で assert を有効にして実行する。有限階数サンプルではない。
- [Fourier 容量訂正の数式修正版](Projective/FOURIER-FORMATTED.ja.md)（M）：前回の補足の TeX 表記を修正。容量評価と実接空間の幾何を区別する。

公式H3の追加仮定なしの証明はこの補証だけでは完了しない。第10行の接触障害の排除、幅構成や他の行を含む最終統合は別の証明義務。今回、新しい Lean ビルドや公式提出は実施していない。

**本文での順序:** 公式の格子命題 ⇐ 実接空間の全射性 ⇐ 放射商の全階数 ⇐ 第10行の障害排除。第10行では、幅構成への出口でなければ、有理数箱の三比較 ⇒ (P) ⇒ 共通射影記録 ⇒ HIGHER の移動旗と階数制約、の順に使う。共通射影記録を、任意の接触空間が一般位置にあるという主張に読み替えてはいけない。

**固定依存:** [公式H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3)、同リポジトリ固定 6749ad4 の [PROJECTIVE_RECORD](../../2026-12-16/all-first-axes-from-25/PROJECTIVE_RECORD.md)・[PROJECTIVE_COVER](../../2026-12-16/all-first-axes-from-25/PROJECTIVE_COVER.md)、[HIGHER の実ファイバー補証](../PaperProofFromH3/HigherFibre/HIGHER-actual-fibre.ja.md)。最新の公式ページでも上端は厳密不等号、標点は任意の目標テンソルより先に指定する。上端等号の扱いはこの接続に不要。

- [実接触恒等式](Contact/CONTACT-identities.ja.md)（M）：欠損を仮定した滑らかな実コノーマル束から、両支持階数について (T_icap S=B_i)、低支持で (Z=P) を証明。これにより前回 HIGHER 補証の接触恒等式の入力を供給する。残る階数制約・幅構成の検証とは区別する。
- [FORTYEIGHT の箱包含と比較](Fortyeight/AUDIT.md)・[再現手順](Fortyeight/REPLAY-NOTE.md)（C）：第一軸48〜64の比較コードを再実行し、1,439の外側の葉、比率分割後の7,384末端箱を照合。接触・混合成長の幾何そのものとは区別する。
