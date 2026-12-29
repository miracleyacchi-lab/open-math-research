Friedland 長方形 H3　区間証明書の全称検査
2026年12月29日　Lean 4.33.1

結論の範囲

Certificate987.uniform は A と B の全3,042組を量化した定理。2L≤E、3b<E、
1000E≤ab·rate(a,b) なら、E を含み FCCheck.bill と、feas または fan が
成立する区間が存在する。正確な定理型は logic/All987.lean、上下端と比率は
logic/Cert987.lean、元の三つの判定式は logic/FC954.lean で固定した。

新規の Cert987、Pack987 6本、All987 の計8本には、旧版から FC954 と
Lean 標準の Init だけを使用。全8本で警告をエラーとし、カーネル検査を有効にした。
別プロセスの leanchecker -v でも全8本を再検査。All987 の全称定理の使用公理は
propext、Classical.choice、Quot.sound。native_decide は使用していない。

区間を証明するのに用いた整数添字は A の38,250と B の2,021,634。
全合計2,059,884。元の残件数、GridSpan の新規証明件数ではない。
analysis/ProofNotes.ja.md の第4節に比率の表と解釈を記載。第1〜3節は接続先の
数学的導出を説明したもので、このアーカイブで Lean 受理を主張する範囲は下記のみ。

同梱する新規算術補題

Scalar982.lean は標点数を一般化する際の countPay、rateMany、priceMany、
lastMany 等の算術を証明する。Five980.lean は5標点の配置と端点の不等式を証明する。
これらも Lean と独立のカーネル検査に合格した。Five980 のみ旧 Root979 が必要。
FC954 は以前 FC で合格した親で、保存済みのソースと証拠を同梱。残り10本が今回の成果。

別経路の個別検算

count985.cpp が出力する152万6,360行を Audit985.lean が読み、独立に四則演算、
各箱の部分条件、元の bill、feas または fan を評価した。A 48,500行、B 1,477,860行。
これは Lean 評価器での検算で、24,032区間の検証とは異なる。二つの件数には重複がある。
旧版の全除外条件の列挙ではなく、両方とも U2、FA、FB の全域閉鎖には数えない。

再現

  sha256sum -c --quiet SHA256SUMS
  python3 check.py
  bash arithmetic.sh /path/to/lean65 /path/to/new-directory

最後のコマンドは元の env65.sh を持つ固定環境上で、3,042組の区間の再生成、Lean の
再コンパイル、独立のカーネル検査、個別検算を実施する。Python 3、g++、Bash、sha256sum
を使用する。Lean 配布・Mathlib は含まない。Five980 はこのコマンドの対象外で、
H3_FC_Root979.zip の環境がある場合、そちらに置き lean と leanchecker で検査できる。

原資料

Friedland 第24版 第7.25節、(48)〜(50)、第8.112節。
H3_U4_Recovery951.zip の papers/V24.tex、H3_FC_Root979.zip の source/FC954.lean。
先行成果の保存先は研究ブランチ research/h3-recovery-20261229 の
2260fbf27649f188c364471494459f9c759b2299。
