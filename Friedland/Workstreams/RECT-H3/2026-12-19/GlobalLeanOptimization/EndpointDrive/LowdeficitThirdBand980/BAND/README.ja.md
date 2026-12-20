# LOWDEFICIT 内 THIRD: Gemini用証明書パック

これは (a\ge 13, c\ge L+5, 2b<E\le3b, b\le64) における LOWDEFICIT の幅付き残余であり、「第三ギャップ」(c=L+3) ではありません。(L=a+b-2)、(R=ab-E)。

- `third.tsv` は固定版 `third.py` から再生成した原マニフェスト全72,884行。SHA256 = `7462636b627642e25ea980349382034ea4e4f50bf059f6e67d27816ba9ff11d6`。9列は `a b E c_lo c_hi c_test method k M_or_t`。
- 原マニフェストの `method=rank` は2,282端点。公式の第3欄に合わせ、`a≥13` かつ `c_test≥max(c_lo,L+5)` で切り取ると980端点。3,278三つ組を同じRの下方射影でカバーする部分に対応。638件の reduced tail は別処理。
- `BAND-980.in` は各行 `a b c_test`、`BAND-980.log` は `a b c_test E seed lag peak c*f`（f=E−L）。各ログ行は元ログからのバイト単位抜粋。行列の実体は `quick.cpp` の順序、LCG、縮約、窓、有限体の核計算で再生成可能。seed/lag は行ごとに記録した。
- BANDは各窓で過去の全方程式を満たす解空間を保持する。退役した列が見えないだけで残余次元を捨てない。最後は真の接行列の零余法線を示し、有限体で得た元の整数接行列の非零小行列式を特性0へ移す。窓ごとの基底を複素数にそのまま移すわけではない。
- 数値証明書はカーネル証明とは別。第4版および既存のLean合格を変更していない。公式提出なし。

## 再生成
同梱のテキストから各 BEGIN セクションの名前でファイルを分ける。GitHubでは大きなマニフェスト本文を重複管理せず、固定版生成器とそのSHA、端点・証明書表を置く。添付UTF-8にはマニフェスト本文も含む。

```sh
python3 -B third.py > third.tsv
python3 -B select980.py third.tsv third.log .
g++ -O3 -std=c++17 quick.cpp -o band-quick
./band-quick < BAND-980.in > BAND-980.replayed
cmp BAND-980.log BAND-980.replayed
```

元の再生は BAND-LIFT.ja.md／BRIDGE.md、元資料のピンは 27e4edff294658a3bf61af1cb7d04686439c14aa の PaperProofFromH3-ThirdAndSmallAxes。
