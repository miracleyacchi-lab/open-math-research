長方形 H3　旧5入力と残る4入力との接続
2026年12月29日　Lean 4.33.1
親は research/h3-recovery-20261229 の Root950
e43ce2051475ed5301d27edbc429584ec64f51ef。

対象は元の RectangularH3.Unified269.residual。旧 Root269.olean の SHA-256 は
6a96bb5e636211b275336fcc44ef45740e9938308345d3f927b954d756ef755d。
ProofPool63、Common64、Proofs65、Joined65、U1、Transfer339、Kernel61 の
既存オブジェクトから必要な宣言を取り出す。Transfer951.lean は元の U4 宣言の型と
本体を検証し、residual が使う宣言を依存順に Lean カーネルへ渡す。
追加する宣言の検査は doCheck=true。旧 exactRoot の証明を仮定や公理として追加しない。
元の residual と受理後の宣言で型と本体の両方の Expr が同じことを確認する。
この過程の出力が Remainder269.olean。通常の旧 Root269 とは区別する。

Root951.lean の名前空間は RectangularH3.Unified269。
fullFourth951 は旧版が指定する実際の範囲 fourth に対する RootPortFourth198 の証明。
residual951 は residual ↔ four951。前提なし。取り除くのは U4 の1項のみで、
U2 と3つの Box193 に対する範囲、除外条件、結論は変更していない。
exact951 と upstream951 は、以前の H3Exact ↔ residual を引数に取る合成定理。
この差分に以前の exactRoot 自体の再検査は含まれない。長方形 H3 全域の証明ではない。

復元用の H3_U4_Recovery951.zip では、親環境を展開して verify951.sh を使う。
この差分単独を確認する場合は Root950 までの環境を読み込み、
inputs.sha256 と照合した inputs951.tar.zst を展開し、次の順で実行する。
Remainder269 と Root951 の同名の古い生成物がない新規ディレクトリで作業する。

    export LEAN_PATH="$PWD:$LEAN_PATH"
    ulimit -s 262144
    lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false --run Transfer951.lean files951
    leanchecker -v Remainder269
    lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -o Root951.olean Root951.lean
    leanchecker -v Root951

旧65版で runtime/n.so が必要な環境では、復元用の verify951.sh と同様に
lean に --load-dynlib オプションを付ける。各証明の公理一覧は Root951.log に保存。

個別照合
Compare951.lean を使い、生成した Remainder269 の全宣言と340個の入力を照合した。
1,400件の名前・型・宇宙パラメータ、および本体を持つ1,388件の式が一致した。
残る12件は帰納型・構成子・再帰子の宣言。旧 exactRoot は含まれない。
入力一覧を使った検査は次で再現できる。
    lean -j1 --run Compare951.lean files951 Remainder269.olean
