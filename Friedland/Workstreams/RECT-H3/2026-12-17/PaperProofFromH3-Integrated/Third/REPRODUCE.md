# Replay the row-3 clipping and narrow SECOND witness tests

No Lean or GitHub mutation is needed. The original pinned inputs, scripts, and exact outputs are sufficient. Run Python without disabling assertions.

## Narrow SECOND

Fetch the two pinned files from
`1936ed53cae4b34c0c7621bc9674300a962f2525:Friedland/Workstreams/RECT-H3/2026-12-16/full-second-width-and-small-axis-closure/`.

~~~text
eadb1cde087dfa72dbcb289138ba4ce1a862d728a042175d8b4cc95d5d52684d  second.py
787d7463d3b7f3a025e91c775a24a358e45a705256e65ab493b46837ecf92d89  second.log
~~~

~~~sh
python3 -B second_live.py second.log | diff -u SECOND-LIVE.log -
OPENBLAS_NUM_THREADS=1 python3 -B second_rank.py second.log second.py > second.replay
cmp SECOND-RANK.log second.replay
~~~

The observed single-core replay of the 49 endpoints took 33.549 seconds. Each assertion calls the pinned exact NumPy modular path and checks its terminal rank, not just the arithmetic keys. This does not regenerate the full scalar sieve. The separate SECOND proof justifies exhaustiveness.

## Narrow THIRD

The earlier proof packet
`27e4edff294658a3bf61af1cb7d04686439c14aa:Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-ThirdAndSmallAxes/Third/`
supplies the fixed generator and BAND witnesses. Generate `third.tsv` with the packet's `third.py` using Python with assertions, then:

~~~sh
python3 -B live_manifest.py third.tsv | diff -u LIVE.log -
~~~

The generator manifest SHA expected by the clipping script is 7462636b627642e25ea980349382034ea4e4f50bf059f6e67d27816ba9ff11d6. Clipping is arithmetic, not a new replay of the archived BAND witnesses; its input is the previously reproduced manifest.
