from sympy import n_order

for g in range(3, 1000, 2):
    k = g.bit_length()
    d = 2*g - 2**k
    j = 1
    while 2**j*d <= g:
        j += 1
    t0 = k + j
    p = 2**(j+1) - 1
    assert 3 <= p < 2*g and 2**t0//g + 1 == p
    period = int(n_order(2, g*p))
    assert t0 + period <= 3*g*g
    for i in range(1, 4):
        t = t0 + i*period
        assert (pow(2, t, g*p)//g + 1) % p == 0
        assert t > t0 and 2**t0 > g
    for t in range(2, 100):
        x = 2**t//g + 1
        if x % 2 == 0 or x == 1:
            continue
        b = ((x+1) & -(x+1)).bit_length() - 1
        assert all((2**(t-i)//g + 1) % 2 == 0 for i in range(1, min(b, t)))
print("499 odd cofactors passed")
