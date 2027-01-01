# 追加検査完了

[本文](README.md) の第4節末尾で未検査とした部分を追加実行した。audit.json のソースで python tree.py 101 120 100000000 を実行。追加52730終端枝は全て未払い違反。合計342814終端枝。これで a が1から120まで、E が1から1億までの全範囲で成功は本文の5件だけである。

```text
101 {'collision': 875}
102 {'collision': 3019}
103 {'collision': 660}
104 {'collision': 2936}
105 {'collision': 1441}
106 {'collision': 331}
107 {'collision': 1780}
108 {'collision': 3109}
109 {'collision': 2475}
110 {'collision': 5790}
111 {'collision': 2959}
112 {'collision': 2120}
113 {'collision': 1327}
114 {'collision': 197}
115 {'collision': 1605}
116 {'collision': 2322}
117 {'collision': 2703}
118 {'collision': 3019}
119 {'collision': 1718}
120 {'collision': 12344}
```
