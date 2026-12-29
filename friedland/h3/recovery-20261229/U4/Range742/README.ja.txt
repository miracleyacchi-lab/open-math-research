長方形 H3 U4　中央域と上側の境界の接続
親 Parents738　fa058f65773b0471eaa0317bcb9f86d2bd832013
L=a+b−2、R=expected a b c、E=ab−R、s=⌊E/L⌋。
Edge739　上側の 2L≤c+5 を 2L≤c+54 に拡張。第24版由来の Columns531、Outer533、Late532、Supply642、Price643 を利用。s'=⌊(E+60)/L⌋ を使用し、実際の割当てと式(49)(50)を同時に支払った。a≥48、8L<E、b≥4(s+5)² の全域で成立。
Narrow740、Seam741　旧 Straight351、End352、Seam353 と Belt310.central を再利用。前段の CentralC54 と上側の補題を現在の定義で一緒に使用。
Bounds742　任意の P について元の RootPortFourth198 P と RootPortFourth198 (only742 P) の同値を検査。official742 は box742 の外側を全て証明。box742 では 8L<E、a<21(s+1)、s(s−1)≤L+12、b<4(s+5)²、L+32≤c<22L、ab<(s+3)²L が必要。さらに下側 c+54≤2L は a≤134、b≤1205、c≤2620。これらは必要条件であり全域の閉鎖を主張しない。
復元は番号順に結合し whole.sha256 を照合、展開後 bash replay742.sh <Parents738までの作業ディレクトリ>。
