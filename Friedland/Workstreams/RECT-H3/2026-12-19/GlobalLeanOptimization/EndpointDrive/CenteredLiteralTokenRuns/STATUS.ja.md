# CENTERED paired：選択位置から直接作る圧縮ラン

`literalTokenBlocks_read` は6区間からなる圧縮マスクの展開で true になる座標が、予約位置と既存の等差選択式の像に正確に一致することを証明する。`literalTokenRuns_fit` は余りがある場合の隙間を含めて収まることを保証する。

配送の全域定理や既存の容量判定は変更していない。残りは実際の各ドナーの head/tail 個数と drop を決定的に選ぶこと、同じ選択が `Plan.paint` のフラグになること、およびその容量を全域で供給すること。現時点で全域 `GridSpan` は主張しない。
