"""Exact generators for rational semimajor axes and rational squared ratios.

Usage: python -B square_ideal.py 1,80/81 1,16/25 1,1/16
Each argument is a,m with physical semiaxes a and a*sqrt(m), 0 < m <= 1.
Only the area rows can require quadratic radicals. Completeness assumes H.
"""
from collections import defaultdict
from fractions import Fraction as Q
import json
import sys

from rational_classes import directions, double, root, triple_data
from rational_ideal import classify as rational_classify, sparse


I = ((Q(1), Q(0)), (Q(0), Q(1)))


def rowmul(row, M):
    a, b = row
    return tuple(a*x + b*y for x, y in zip(*M))


def product(L, M):
    return tuple(rowmul(row, M) for row in L)


def inverse(M):
    (a, b), (c, d) = M
    det = a*d-b*c
    return ((d/det, -b/det), (-c/det, a/det))


def step(m, n):
    """Transport column (4K,4E) from squared ratio m to adjacent n > m."""
    if double(m) == n:
        d = 2/(1+root(m))
        return ((1/d, Q(0)), (n/(2*d), d/2))
    data = triple_data(m)
    if data is None or data[0] != n:
        raise ArithmeticError("unrecognized adjacency")
    _, z, d = data
    return ((d/3, Q(0)), (2*m/(3*z*d), 1/d))


def rows(group, opposite):
    # First direction starts at the minimum, opposite at its complement.
    tables = [I]
    for m, n in zip(group, group[1:]):
        tables.append(product(step(m, n), tables[-1]))
    base_inverse = inverse(tables[-1]) if opposite else I
    return {m: rowmul(M[1], base_inverse) for m, M in zip(group, tables)}


def determinant(blocks):
    # First inverse matrix recovers x=4K,u=4E. Second recovers y=4K',w=4E'.
    # Legendre is x*w+u*y-x*y = 8P.
    (left, A), (right, B) = blocks
    coeff = {("P",): Q(-8)}
    for i, (x, u) in zip(left, zip(*A)):
        for j, (y, w) in zip(right, zip(*B)):
            c = x*w + u*y - x*y
            if c:
                coeff[tuple(sorted((i, j)))] = c
    return coeff


def classify(pairs):
    inputs = [(Q(a), Q(m)) for a, m in pairs]
    if not inputs or any(a <= 0 or not 0 < m <= 1 for a, m in inputs):
        raise ValueError("need rational a > 0 and rational 0 < m <= 1")
    areas, eqs, records, basis = [], [], [], ["P"]
    by_class = defaultdict(list)
    circles = False
    for i, (a, m) in enumerate(inputs, 1):
        r = root(m)
        scale = str(-a*a*r) if r is not None else f"-{a*a}*sqrt({m})"
        areas.append({f"Y{i}": "1", "P": scale})
        if m == 1:
            circles = True
            eqs.append({(f"X{i}",): Q(1), ("P",): -2*a})
            continue
        by_class[tuple(sorted(directions(m)))].append((f"X{i}", a, m))
    selected = set()
    full = 0
    for key, observations in by_class.items():
        blocks, entries, keep = [], [], []
        for j, group in enumerate(key):
            table = rows(group, j == 1)
            measured = [(x, m, tuple(a*c for c in table[m]))
                        for x, a, m in observations if m in table]
            chosen = {}
            for x, m, row in measured:
                if len(chosen) < 2 and m not in chosen:
                    chosen[m] = (x, row)
            names = [x for x, _ in chosen.values()]
            matrix = tuple(r for _, r in chosen.values())
            inv = inverse(matrix) if len(names) == 2 else None
            if inv is not None:
                blocks.append((names, inv))
            for x, m, row in measured:
                if x in names:
                    continue
                multipliers = rowmul(row, inv) if inv else (row[1]/matrix[0][1],)
                eqs.append({(x,): Q(1), **{(y,): -v for y, v in zip(names, multipliers) if v}})
            entries.append({"squared_ratios": list(map(str, group)), "chosen": names,
                            "observed_rows": {x: list(map(str, r)) for x, _, r in measured}})
            selected.update(names)
            keep.extend(names)
        if len(blocks) == 2:
            eqs.append(determinant(blocks))
            keep.pop()
            full += 1
        basis.extend(keep)
        records.append({"directions": entries, "cm": len(key) == 1, "full": len(blocks) == 2})
    all_x = [f"X{i+1}" for i in range(len(inputs))]
    order = [f"Y{i+1}" for i in range(len(inputs))] + sorted(all_x, key=selected.__contains__) + ["P"]
    generators = areas + sparse(eqs, order)
    if len(basis) != len(order) - len(generators):
        raise ArithmeticError("rank check failed")
    return {"input_a_m": [[str(a), str(m)] for a, m in inputs], "classes": records,
            "lex_order_largest_first": order, "generators": generators,
            "verified": "Every equation vanishes. Radicals are positive real square roots.",
            "conditional_on_H": {"trdeg": len(basis), "basis": basis,
                                 "ideal": "Displayed generators form a Groebner basis of the kernel.",
                                 "perimeters_only_trdeg": (len(basis) if circles
                                                          else len(selected)-max(0, full-1))}}


def tests():
    from check_rational import ke, PI

    def polynomials(out):
        return sorted(tuple(sorted(p.items())) for p in out["generators"])

    quartet = [(4, 1), (5, 4), (5, 3), (9, 1)]
    second = [(16, 1), (17, 8), (17, 15), (25, 9)]
    fixtures = [quartet, second + quartet, [(1,1),(1,2),(2,4),(3,1)], [(1,1)]]
    for d in range(2, 10):
        u = Q(1, d)
        t, q = u*u, 2*u/(1+u*u)
        shapes = [q, t, (1-q)/(1+q), (1-t)/(1+t)]
        fixtures.append([(Q(i, 3), Q(i, 3)*s) for i, s in enumerate(shapes, 1)])
    for pairs in fixtures:
        a = rational_classify(pairs)
        b = classify([(max(x,y), Q(min(x,y), max(x,y))**2) for x, y in pairs])
        assert polynomials(a) == polynomials(b)
        for key in ("trdeg", "perimeters_only_trdeg"):
            assert a["conditional_on_H"][key] == b["conditional_on_H"][key]
    tri = classify([(1, "80/81"), (1, "16/25"), (1, "1/16")])
    assert tri["generators"][-1] == {"X1": "9/10", "X2": "-7/4", "X3": "1"}
    six = classify([(1, m) for m in ("80/81","16/25","1/16","1/81","9/25","15/16")])
    assert six["conditional_on_H"]["trdeg"] == 4
    cubic = classify([(1, m) for m in ("5/32","125/128","3/128","27/32")])
    assert cubic["conditional_on_H"]["trdeg"] == 4
    assert cubic["generators"][-1] == {
        "X1*X3": "1", "X1*X4": "-12/11", "X2*X3": "-12/11",
        "X2*X4": "9/11", "P": "30/11"}
    x, y, z, w = [4*ke(1-Q(m))[1] for _, m in cubic["input_a_m"]]
    residual = 11*x*z - 12*x*w - 12*y*z + 9*y*w + 30*PI
    assert residual.lo <= 0 <= residual.hi and residual.hi-residual.lo < Q(1,10**55)
    cm = classify([(1,"1/2"),(3,"1/2"),(2,1)])
    assert cm["conditional_on_H"]["trdeg"] == 2
    return {"cross_checked_rational_inputs": len(fixtures),
            "cubic_interval": "residual contains zero, width < 1e-55",
            "landen": tri, "six": six, "cubic": cubic, "circle_and_cm": cm}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("checks require assertions")
    result = classify([v.split(",") for v in sys.argv[1:]]) if sys.argv[1:] else tests()
    print(json.dumps(result, indent=2))
