# Executed audit
Start main 5f11913baf8b313257d29cd663e124689ff8f4a1; ledger 87a1823d64f6c74314663184a099580430c96f1a; source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e.
GF101: 95/95 square/cross after resuming at93, 34/34 rectangle/gadget after resuming at33. All literal prefixes. Successful seeds replay.cases() checked for exact equality against both executed JSON manifests. Replay sample rect:33 separately passed. The ten failed specializations are encoded by retry index sets. Intermediate density7/5 68/68. Initial GF3 search interrupted, mostly failed. Independent original-row sweep:21 completed ranks, all matched; interrupted at larger case. No claim of full second verification.
Original local SHA256:
- PROOF.md ced938b0e3f00fbf9896bd84a21f9d1d1b8af5a2ff861255fe132a8da7884e2b (remote proof condensed)
- prior.py 05757f0412f0e7213b39c9047483b5383c407e9e343b13093064c91a75c1cb8f
- verify10.py 9c172a613396713311b6e3d803f8f8bb6248478937a8fc408fd38971f5563b7f
- rectangular.py 72592c59a7fb2e950e5d79f16cc7291f4ca0f3218a2532b4d2544d6191d0f187
- certificates10.json 0f79ca946c2e74e75f01ed759350a17f073b1481fbe2e8f3de02055d50267c3d
- certificates_rect.json 57e675bdf503ec4dad04aeb2ff2fc55ac25466e58ecca0263a70da08499068d3
- scan.py 036b1e8524d2c523d7ff98d36c5207aff1bb7e8fac5d201a39423e27420fc430
- scan.log a18a405d9163795acefec1c3692e055e5d7c15384b5f25cc991471f461d56098
- independent.py 6c5c1ef165b51b4e1d2669397f9b72aa75864a1088e87333d0722a9df6cf7d5c
- independent.log 70cdbb423b66a69766c7d00568560e93bd86a6551b5d244215b11f6376b2faaf
- DensityTileArithmetic.lean 1a3721ef1e698b607d8623cceb80c4b41bde429006f9fc2022e1123f551b0d8a
Full raw logs and original scripts separately supplied. Reproduce using replay.py with Python3.13.5, NumPy2.3.5, Numba0.65.1. Formal geometry not compiled or submitted. Prior CI successful, new CI pending until checked.
