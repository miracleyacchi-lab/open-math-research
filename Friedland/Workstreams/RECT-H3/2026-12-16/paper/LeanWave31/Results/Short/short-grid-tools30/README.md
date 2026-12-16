# Mixed-radix terminal generation

Use this file **instead** of short-tools29/mixed_join.py after short-tools29/mixed29.py. The old version omitted the local proof of primality needed to infer Nontrivial (ZMod 5). Nothing about the layout, right-inverse terms, or requested grid statement has changed. In the same working directory as mixed29.order, run:

    PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=short-tools29 python3 short-grid-tools30/mixed_join.py

When the terminal is present the generator checks byte-for-byte equality rather than replacing it. The arithmetic packet and the terminal are checked separately by Lean. This generator does not prove rank.
