from pathlib import Path
p=Path('D8CoordKernel1522.lean');s=p.read_text();a=s.index('local instance : Fact'); b=s.index('theorem actual_pair_kernel1522')
end='end RectangularH3.D8Coordinate1522\n'
Path('D8CoordPairReceipts1522.lean').write_text(s[:a]+'#print axioms normalization_table1522\n'+end)
h='namespace RectangularH3.D8Coordinate1522\nopen Matrix\nopen scoped BigOperators\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 10000\n'
Path('D8CoordPairCompose1522.lean').write_text('import D8CoordPairReceipts1522\n'+h+
  s[a:b].replace('reducedN.mulVec','Matrix.mulVec reducedN')+'#print axioms reduced_pair_kernel1522\n'+end)
body=s[b:s.index('#print axioms normalization_table1522')]
p.write_text('import D8CoordPairCompose1522\n'+h+body+'#print axioms actual_pair_kernel1522\n'+end)
