for sign, start, indices in [(1, 1, [2, 0, 1, 4]), (-1, 3, [2, 1, 4, 0])]:
    residues = [m for m in range(start, 40, 8) if m % 5]
    for residue, expected in zip(residues, indices):
        m = residue + 80
        x = 2**((m-1)//2)
        p = (2*x*x + sign*2*x + 1)//5
        seen = []
        for b in (1, 3, 1, 3):
            seen.append(p % 5)
            assert (p+1) % (2**(b+1)) == 2**b
            p = (p+1) >> b
        seen.append(p % 5)
        assert seen.index(4) == expected
        if sign == -1 and residue == 19:
            assert (x*x-x+3) % 11 == 0
print("Eight residue classes passed")
