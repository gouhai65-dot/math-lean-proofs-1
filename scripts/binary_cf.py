"""Integer-only recurrence for the continued fraction. No series evaluation is used."""
from __future__ import annotations

from fractions import Fraction
import argparse


def trailing_zeros(x):
    if x <= 0:
        raise ValueError("expected a positive integer")
    return (x & -x).bit_length()-1


def decode(number):
    z, opcode = divmod(number, 4)
    a = trailing_zeros(z+1)
    b = (z+1) >> (a+1)
    return opcode, z, a, b


def evaluate(number, n):
    """Evaluate with a stack. Entries carry a code and a frozen repetition count.

    A repetition of zeroing or of a single assignment is collapsed exactly.
    There is no feasible running-time bound for general input programs.
    """
    if min(number, n) < 0:
        raise ValueError("natural arguments required")
    r = {0:n}
    todo = [(number,1)]
    while todo:
        code, count = todo.pop()
        if count == 0:
            continue
        opcode, z, a, b = decode(code)
        if opcode == 0:
            r[z] = 0
        elif opcode == 1:
            r[a] = r.get(b,0)+(count if a == b else 1)
        else:
            if count > 1:
                todo.append((code,count-1))
            if opcode == 2:
                todo.append((b,1))
                todo.append((a,1))
            else:
                todo.append((b,r.get(a,0)))
    return r[0] % 2


def digits():
    word = 1
    j = 1
    while True:
        bit = evaluate(trailing_zeros(j), word)
        word = (word << (2*j+1)) | (bit << j)
        for i in range(2*j+1):
            yield 1 + (bit if i == j else 0)
        j += 1


def cylinder(n):
    if n < 0:
        raise ValueError("negative digit count")
    p0, p, q0, q = 1, 0, 0, 1
    it = digits()
    for _ in range(n):
        a = next(it)
        p0, p, q0, q = p, a*p+p0, q, a*q+q0
    return tuple(sorted((Fraction(p,q), Fraction(p+p0,q+q0))))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("length", nargs="?", type=int, default=96)
    n = parser.parse_args().length
    l, h = cylinder(n)
    it = digits()
    print("".join(str(next(it)) for _ in range(n)))
    print("strict enclosure", l, h)
    print("width", h-l)
