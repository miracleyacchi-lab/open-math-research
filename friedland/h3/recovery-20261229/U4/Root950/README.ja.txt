長方形 H3　U4 の結論と定義の照合
2026年12月29日　Lean 4.33.1
研究用ブランチ research/h3-recovery-20261229 の親は Root949
c7b307553ea97eb833fd2d3436410f70fcca51c3。

RectangularH3.Upper.Ridge.fourth949 (P : Scope) : RootPortFourth198 P は全域で証明済み。
Root950.lean の grid950 は P を除き、元の前提を展開して GridSpan を得る定理。
L = a+b−2、R = ⌈abc/(L+c)⌉、deficit = ab−R である。

Pin950.lean の Verified950.H3 は上流 8146f9352a1ac208ee6210b862a18241ab070bd4 の
Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.lean の def H3 とバイト一致。
Verified950.RootPortFourth198 も IndependentLeafPortsForActual199Dec25.lean の同名定義とバイト一致。
どちらも移植先の対応する命題との定義的等しさを Lean の rfl で証明した。
Graph950.lean は別保存の旧オブジェクトから元の宣言を読み、実際の型と本体の Expr を照合する。
対象の旧オブジェクトの SHA-256 は 0419e19e9f63fc32b872293117daf5f23201f5d288eb5380d0dd9dd2b251df9c。

Verified950.project は従前の5入力同値を引数に取る。適用後に残るのは U2、FA、FB、FC。
旧 Root269 の全依存を使ったビルドとは別の検査。H3 全体を証明したという主張はない。
isolated.log は親の研究用オブジェクトを専用のディレクトリに展開して、
End948、Root949、Pin950、Root950 をソースから再生成し独立検査した記録。
project.sha256 はこの検査に使った研究用オブジェクト全1,992件のハッシュ。

このフォルダ内のパーツを番号順に連結し、whole.sha256 の通りに検算する。
展開した差分の replay950.sh は Root949 まで復元済みの作業ルートを引数に取る。
再検査を行う場合は既存のビルドツリーの作業コピーで実行する。
上流への提出、公式ブランチの変更、dot の作業ツリーの変更は行っていない。
