# Dimension-independent ordinary receipt input

For a format in the pinned ordinary paired catalog, generate the audited
receipt JSON then the concrete Lean modules:

```sh
python3 emit_catalog.py /path/to/open-math-research 17 76 147 > /tmp/input.json
python3 gen_input.py /tmp/input.json --receiver 0
MODULE=PairedInputA17B76C147 bash run.sh
MODULE=PairedInputA17B76C147R0 bash run.sh
MODULE=PairedInputA17B76C147Bands bash run.sh
MODULE=PairedInputA17B76C147RawR0 bash run.sh
```

The last two modules also require the compiled `PairedCatalogRaw189`.
Repeat `--receiver G` to emit selected receiver modules or omit the option
to emit all receivers supplied in the JSON. Only a file with successful strict
and independent replay logs is verified.

The common module checks interval partition and widths and constructs the
literal interval roster, cyclic permutation, and paint law. Per receiver,
this emits ordered raw labels and third labels. Only exterior, bounded,
same-slot labels can enter `ThirdReceipt`'s specialization theorem.
The packed arrays are just data, and the Lean proof does not assume the
candidate owner is the inverse of the roster. The raw recognition theorem
requires the checked stamp and compares the actual interval labels and paint.

No generator progress is counted as verifying rank, common-chart existence,
a whole GridSpan, or an item-four branch. Reference pin and the SHA256 of the
exact input JSON are in the common module.
