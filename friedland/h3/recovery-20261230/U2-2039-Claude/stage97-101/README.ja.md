# U2 第97〜101段　元の型との接続

## 無条件で得た範囲

closed38 は after1267 S に a≥38 を加えた secondPort1113 の直接証明。大域の未証明入力は取らない。large_dimension101 は上端等式、E≤3b、L+5≤c、Strict と元の範囲、a≥38 だけを使う。

## 中央域の接続

* exact97 は adjugate を使った係数空間 W97 と Duet の WspAt を同定。send97 は多項式の列で受け手の張りを示せばよいことを証明。受け手ごとに同じ点で中間の基底の全ての独立性を要求する必要がなくなった。
* lift98 は受け手が消す第二空間を座標方向で補い、指定した射影データから元の点を復元する。
* Matches99.embedded は二群のうち一群を商に埋め、quotient99 は商から受け手に戻す。Fits100.top は二群・追加・通常列をすべてつなぐ。receiver100 は局所条件 Local100 を使う。
* grid101 は全受け手の設計 Design101 から GridSpan を得る。from_design101 は large71 の設計の存在と finite76 の残る有限入力から、正確な after1267 の secondPort1113 を得る条件付き定理。これら二入力はここでは未証明。特に一つの点の行き先を分割する構成には追加の議論が要る。

第96段までの環境で bash replay.sh。5モジュール全てを厳格コンパイル、leanchecker で再検証。
