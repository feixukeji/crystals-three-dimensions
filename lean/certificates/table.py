"""Exact implementation of Ground.Star.ic, no floating point."""

D = 36000000 * 10**12
B = 479001600 * D**12
for i in range(18001):
    x = min(i, 18000 - i) * 1000 * 3141592653589
    a = sum(
        c * x ** (2 * j) * D ** (12 - 2 * j)
        for j, c in enumerate((479001600, -239500800, 19958400, -665280, 11880, -132, 1))
    )
    print((1 if i <= 9000 else -1) * (((2 * a * a - B * B) * 10**8) // (B * B)))
