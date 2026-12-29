"""Public-coin records when at most one state of each sign can be forced."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial


def optimum(d, messages):
    """Worst-input success probabilities (all queries, one fixed query)."""
    if d < 2 or messages < 1:
        raise ValueError("expected at least two states and a nonempty message set")
    if messages == 1:
        return Fraction(d*d//4, d*(d-1)), Fraction(1, 2)
    width = comb(messages, messages//2)
    q, rem = divmod(d, width)
    failed = width*q*q + (2*q+1)*rem - d
    all_ok = 1-Fraction(failed, d*(d-1))
    return all_ok, (1+all_ok)/2


def middle_layer(d, messages):
    """The tape permutes these labels. Each state has one bit per message."""
    if d < 2 or messages < 2:
        raise ValueError("requires at least two states and two messages")
    layer = [sum(1 << i for i in subset)
             for subset in combinations(range(messages), messages//2)]
    return tuple(layer[i % len(layer)] for i in range(d))


def encode(labels, messages, positive, negative, coin):
    """The endpoints are private. Extend missing endpoints arbitrarily."""
    if positive is None:
        positive = int(negative == 0)
    if negative is None:
        negative = int(positive == 0)
    if positive == negative:
        raise ValueError("opposite signs cannot be forced at the same state")
    p, n = labels[positive], labels[negative]
    possible = p & ~n
    if not possible:
        # Equal labels. Pick which endpoint to satisfy by an independent fair bit.
        possible = p if coin else ((1 << messages)-1) ^ p
    return (possible & -possible).bit_length()-1


def decode(labels, msg, state):
    """True means action one. Decoder sees the tape, message and state."""
    return bool((labels[state] >> msg) & 1)

def check():
    checked = 0
    for d, h in product(range(2, 7), range(2, 5)):
        success, point = optimum(d, h)
        choices = tuple(range(d)) + (None,)
        for p, n in product(choices, repeat=2):
            if p == n:
                continue
            both = first = second = 0
            for labels in permutations(middle_layer(d, h)):
                for coin in (False, True):
                    m = encode(labels, h, p, n, coin)
                    assert 0 <= m < h
                    a = p is None or decode(labels, m, p)
                    b = n is None or not decode(labels, m, n)
                    both += a and b
                    first += a
                    second += b
                    checked += 1
            total = 2*factorial(d)
            assert min(first, second) >= point*total and both >= success*total
            if None not in (p, n):
                assert first == second == point*total and both == success*total
    # This example distinguishes the integer bound from rounding the continuous one.
    best, count = 81, 0
    for a in combinations_with_replacement(range(16), 9):
        count += 1
        loss = 9
        for j, x in enumerate(a):
            for i in range(j):
                y = a[i]
                loss += (y & x == y) + (x & y == x)
            if loss >= best:
                break
        best = min(best, loss)
    assert (best, count) == (15, 1307504)
    assert optimum(9, 4) == (Fraction(11,12), Fraction(23,24))
    print(f"{checked} tape and input combinations, {count} nine-state multisets, minimum {best}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    check()

