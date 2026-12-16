# Two pulses on the retained regular coordinates

Let q=⌊m/ℓ⌋. The regular labels retain all reversed interpolation
positions except one marker per derivative bin. Between successive
markers there are at least q+1 positions in marker distance, and also
at least three. For a marker j, the position w>0 places before it is
retained whenever w+offset(j)≤q+1. This follows by the adjacent-block
spacing bounds, including the first marker.

At this position the pulse of order q+3 evaluated at marker j gives
exactly z^(q+2−w). At an earlier marker the selected position lies too
late. At a later marker, the marker distance bound forces every possible
nonzero pulse to have degree zero. Thus every off-marker value of this
long pulse equals its own constant term, without any assumption that
the constants themselves vanish. The pulse of order 3 has accessible
positions w=1,2 at every marker; the distance-three bound kills all
its off-marker terms, while its own values are z and 1. These are the
precise identities needed to remove constant leakage, not generic
independence assumptions on the rows.
