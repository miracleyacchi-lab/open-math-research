# 非圧縮実装キットの一覧と容量

各行の文字数は Unicode コードポイント（改行込み）、バイト数は UTF-8。概算トークンは **UTF-8 バイト数 ÷ 3 の切り上げ**。仮の容量見積りであり、Gemini の実測トークン数ではない。

| ファイル | 文字数 | バイト | 概算トークン |
|---|---:|---:|---:|
| [00_COMMON.md](00_COMMON.md) | 58,969 | 69,686 | 23,229 |
| [01_G29.md](01_G29.md) | 164,098 | 180,033 | 60,011 |
| [02_OUTER.md](02_OUTER.md) | 114,491 | 124,968 | 41,656 |
| [03_EARLY.md](03_EARLY.md) | 95,260 | 101,279 | 33,760 |
| [04_LOWDEFICIT.md](04_LOWDEFICIT.md) | 146,493 | 151,589 | 50,530 |
| [05_FIRSTAXES.md](05_FIRSTAXES.md) | 83,106 | 87,074 | 29,025 |
| [06_LARGEFIRST.md](06_LARGEFIRST.md) | 172,297 | 177,005 | 59,002 |
| [07_UPPER47.md](07_UPPER47.md) | 63,315 | 69,193 | 23,065 |

01_G29 は固定ブロック {0,1} だけの非圧縮実装単位。全38ブロックの機械用データは収録しない。07 の固定小行列は Lean・独立カーネル検証済み。実配置の接続と未照合枝は各資料の冒頭に記録した。

## SHA-256

```text
c5a20a99e833197de556fde176a43cd25b02ae61ac2b2595e95de793dac4f794  00_COMMON.md
cae9adaa50717faa93ba750ec8966723d55da405aeb86ba309af4c30b23be1fa  01_G29.md
d9b674f38e2d130f3618a875a25c5af04f676f20bd726bc7e9fbee735e090ddf  02_OUTER.md
a196e326a3227c9f9728c348c2bde9e3004da3ff5a60b1dff2d21393157ec061  03_EARLY.md
7240d3d72840094a64ca76b2ad8d0faeb8283d7f61f9986b6107af5c88d22c85  04_LOWDEFICIT.md
b8e20781169118b8fe2c6cf65afedf10ca74aa274439556454e9d71bf7c54d19  05_FIRSTAXES.md
ad7ceb7a0ab7b334ea3ad958991f0a778ac7a4366ad41ff2bef59ca05f7c84da  06_LARGEFIRST.md
9bfcc9bdcc86bf57608b8bbdfb062e20a1d09e707b1f68053f4ceeb65d29d0a4  07_UPPER47.md
```
