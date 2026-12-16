# Nine short-side roster, Wave 25

Dependency: the terminal capsule SHA256SUMS digest
a1746f7ec812a05400211d621a6bf425ae47618dbaa076f29429bc9e696978c3
and Wave24 AllNineTwoThree24. With the checked project on LEAN_PATH,
run `lean -M4600 -j1 -DwarningAsError=true -o NineEvenShort25.olean NineEvenShort25.lean`.

The standalone nine-row short-side roster now has exactly the keys (25,4)
and (51,1), where the second entry means c-b. The resulting equivalence
does not assert that those final two witnesses exist. All even b on the
short side are unconditional, as is gap two at arbitrary b. The odd gap
four band is equivalent to the single witness (9,25,29). This is Lean
compiler verification, not a separate full replay or official acceptance.
