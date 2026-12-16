# Exact modular data for the 3+8 short residuals

**C (not a global Lean certificate).** All 932 degree blocks in the eleven
residual dimensions have full rank over GF(5) after omitting the literal
coordinate crosses of the fixed labels. In the replay, no floating-point
calculation is used. The supplied seeds determine only the free label entries;
each degree is allowed its own specialization. This packet does not advance
the checked Lean roster by itself.

## Geometry and scope

Let n be the cyclic order, s the number of free orbits and f the number of
coordinate anchors. Here the critical label count is s*n+f. The three arrays
in the layout assign a weight to each coordinate. A tensor coordinate lies
in degree h if the three weights sum to h modulo n. The f triples at the end
of the layout are coordinate labels. Each contributes the a+b+c−2 standard
basis rows sharing at least two coordinates with the triple. The three lists
of anchor indices are individually injective. Consequently no two such
crosses overlap, and adjoining their tangent columns to the free columns
recovers every omitted row. The independent Lean verifier uses the stronger
test: its inverse already includes the full coordinates, not just the
complementary rows.

At a fixed h, a modular full-row-rank matrix gives a nonzero integer minor
for the free factor variables, with coordinate anchors kept fixed. The
product of one such polynomial per h is nonzero over the complex numbers,
so there is a single common complex specialization. Interpolating each free
prototype across all n character labels, and keeping each homogeneous anchor
as one label, realizes the literal global tangent map. No primitive root is
required over GF(5).

**M/Lean infrastructure:** OrbitAnchor28 proves the geometry above,
OrbitLanes28 and OrbitFiveCore28 the carry-free verifier, and
OrbitFiveSound28 the passage from each verified right inverse to the
literal projected tangent map. A concrete shape has a checked Lean grid
only when its corresponding terminal Grid file is archived with a verified
receipt. Generic infrastructure plus C evidence alone are not that file.

## Reproduce the C checks

From this directory:

    sha256sum -c SHA256SUMS
    bash replay.sh > /tmp/rect-f5-replay.log
    diff -u replay.log /tmp/rect-f5-replay.log

The program uses a C++17 compiler, one thread, and no network. The C replay
only counts the free rows directly. It verifies distinct anchor indices,
per-bucket capacity, critical label count and the total number of rows.

## Reproduce Lean candidates

Run in a fresh empty directory using Python 3 and NumPy. Example:

    python3 ../five-tools/orbit_five28.py ../five-tools/seeds/12-30-37-K43-F1.in ../five-tools/seeds/smallchar-5-12-30-37.log

Append two integer arguments for a half-open range of character degrees.
The other shapes use the corresponding layout and log names. The 12-30-37
run draws from all five field elements, and the others draw nonzero entries
only. The ordinary Lean kernel, not NumPy or the C++ code, checks every
literal inverse of every archived Lean endpoint. The quinary elaborator
merely emits natural-number syntax and cannot certify a proposition.
