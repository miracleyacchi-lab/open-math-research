"""Replay the exact frozen LINEAR_MIXED arithmetic with our first-axis range."""
from pathlib import Path
import contextlib
import io
import runpy
source = Path(__file__).with_name("source") / "linear_mixed.py"
data = runpy.run_path(str(source))
with contextlib.redirect_stdout(io.StringIO()) as buf:
    data["replay"]()
assert buf.getvalue() == source.with_suffix(".log").read_text()
print("pinned complete scalar replay: byte-identical")
text = source.read_text()
assert text.count("range(7,240)") == 1
assert "b=(1000 if a<25 else 400 if a<100 else 100)*a" in text
exec(compile(text.replace("range(7,240)", "range(25,48)"), str(source), "exec"), {"__name__": "__main__"})
