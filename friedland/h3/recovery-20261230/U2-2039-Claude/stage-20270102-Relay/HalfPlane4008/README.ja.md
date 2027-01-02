# U2・FA・FB の Lean 検証記録 2027年1月2日

最終入口は fabproof/U2FABResult.lean です。Lean 4.33.1 の厳格コンパイルと leanchecker に成功しました。集約した18件の公理は propext, Classical.choice, Quot.sound の範囲内です。前回の説明と検証記録は START_HERE.ja.md と EXTENSION.ja.md に残しました。

## 証明したこと

1. 第24稿 §6.161 の半整除構成で、局所の射影と復元、複数の面への割当、同じ座標を使った物理的実現を接続しました。EvenDivisorGlobalPhysical2039.lean の halfDiv_underfilled_grid2039 と HalfPlanePhysical.lean の fbHalfDivPhysical2039 は追加の証明入力を取りません。旧版の構成から引き継いだ定理を含みます。
2. HalfPlaneArithmetic.lean と HalfPlanePhysical.lean で、軸を必要に応じ入れ替え、a=2s, R=sm, K=2B−m−2, B<m, m+2<2B, m−B<2K, ⌊(m−B)/K⌋+3≤s の場合を閉じました。B はもう一方の軸、R は ⌈abc/(a+b+c−2)⌉ です。
3. 研究表 base/allbounds/complete.csv の56,018組に対し、3,920組のリストの整列・無重複性、元の表への所属と計算判定を Lean のカーネルで証明しました。個別の112組には新たに (5,14,28), (5,16,25), (5,13,31) が含まれます。24組を二重計上せず4,008組の GridSpan を得ました。cases4008.csv で各組の証明経路を確認できます。HalfFinite112.finite_iff は残りの52,010組に Narrow.Left と HalfPlane.check=false を課す正確な同値です。52,010 は明示リストの補集合の大きさです。未証明数は確定していません。
4. HalfPlaneJoint.lean で短い範囲と中央域の二つの同値を強化しました。HalfPlaneFamily.lean と HalfPlaneInfinite.lean で、任意の自然数 n≥300 について (8,70n+49,126n+99) が旧残余 Front109.Upper に属し、階数 360n+252 で GridSpan を満たすことを証明しました。両軸のいずれもこの階数を割りません。旧例 (8,20000,33343) も階数100000で証明済みです。
5. InspectFABBasis.log に元の finite1275・Box193・Q193 の定義があります。A と B は FABRoot.lean の定義で、それぞれ元の pendingFA と pendingFB に done1161 と done1275 の除外を適用したものです。Half(a,b,r) は a∣2r または b∣2r です。HalfBox.FBHalf は B の Half 部分全体の Box193 を無条件に証明します。A では FAExhaust、FARemaining、FABy48、FAWide により Half 部分の構成外の候補を49組、12組、2組と順に減らしました。
6. HalfBox.partition は有限命題 finite1275 と、A の非 Half 部分、B の非 Half 部分、A の中の二候補の三条件との同値です。二候補 (a,b,r)=(16,17,216),(16,18,232) の高さ上端は119,132です。残余の前提がすべて成立することまでは主張しません。CP2215 の細分類への直接の再接続は行っていません。

## 残余と提出状態

U2 の一般残余、特に上記三つの同値の右辺と元の claudeU2Closed までの全接続は未証明です。work/U2Lemma810.lean の lemma810 は d+1<K, K+3≤p, 3q+1≤p−l, 2(p+e+q)≤5l のもとでの定理です。第24稿のあらゆる用途への拡張と共通の射影データを含む一般の同時実現は残っています。半整除の物理的実現はこの一般問題の一部分です。FA・FB 全体の無条件証明も残っています。

公式の既存 PR は https://github.com/lefttosolve2/open-math-agents/pull/434963 です。submit/receipt.json は当時の提出記録です。今回の研究用証明群を公式の完了証明としては提出していません。研究用の依存オブジェクトと公式の単独ソースは別の成果物です。

## 由来と再検査

- 前回の固定点は https://github.com/miracleyacchi-lab/open-math-research/commit/5c40cde2d6c39c73a597ec359ec1749c22c9fb5e です。第24稿の原文は base/reference/Friedland-V24.tex にあります。
- CP2247 の固定点は https://github.com/miracleyacchi-lab/open-math-research/commit/4e69d05ff5355c6dfb71433b4332941985c9dda0 です。旧1716系列の134個のオブジェクトは prev1716/OLD-OBJECTS.sha256 と照合しました。対応ソースは113件で、21件はこの復元セットにソースがありません。
- 選択した有限核の原オブジェクトは selcore/SelectedActualFiniteCore2039.olean です。SHA-256 は 3b491adc368b20f6ec6eb5bfbfc85b4bb49083de6dd2fea32236776effde060f です。BuildCheckedBasis.lean では Target を読んだ後、選択した宣言を doCheck=true で追加し、型と公理を検査しています。生の宣言からの再検査を含み、全ての旧証明をソースから再コンパイルしたという意味ではありません。
- 累積版の展開先で bash verify4008.sh hash を実行すると旧台帳、新台帳、個別証明、一覧、ログを照合できます。手元の同じ環境なら patchdata/runtime/lib/. を rt/lib/ に重ねたうえで bash verify4008.sh replay で集約入口、all で追加57モジュールを再検査できます。old は旧134個の個別再検査です。rebuild は作業コピーで追加分を再コンパイルします。
- ランタイムは別配布です。hashes に記載の3ファイルを data/ に置いた場合は bash verify4008.sh restore が使えます。復元には tar、zstd、unzip、Python 3 が必要です。旧版を含む全依存のソース再構築を保証する手順ではありません。
- GitHub の Source4008.zip は前回版に重ねるソースとログの差分です。累積版のコンパイル済みオブジェクトは含みません。監査には前回の証明群と研究表を置いて python3 audit4008.py --sources を使います。
