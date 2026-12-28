"""Equations for rational semiaxes, with conditional rank and completeness.

Usage: python -B rational_ideal.py 4,1 5,4 5,3 9,1
Variable P represents pi. Xi and Yi are the perimeter and area of input i.
Generators hold unconditionally. Completeness and rank assume H in Section 4.
"""
from collections import defaultdict
from fractions import Fraction as Q
import json
import sys

from rational_classes import directions, root


def shape_class(t):
    if not 0 < t < 1:
        raise ValueError("a noncircular shape must be between 0 and 1")
    return tuple(sorted(r for group in directions(t*t) for x in group
                        if (r := root(x)) is not None))


def four_rows(group):
    """Return t,q,v,w as ordered in the theorem."""
    t = min(group)
    u = root(t)
    if u is None:
        raise ArithmeticError("a full class has a square at each lower endpoint")
    q = 2*u/(1+t)
    v, w = (1-t)/(1+t), (1-q)/(1+q)
    assert set(group) == {t, q, v, w} and q*q+v*v == 1
    return t, q, v, w


def quadric(group, reps):
    """Rational sparse coefficients for X*lambda_v+Y*lambda_q-X*Y-8P."""
    t, q, v, w = four_rows(group)
    x = {q: 2/q**2, t: -(1+v)/q**2}
    y = {v: 2/v**2, w: -(1+q)/v**2}
    coeff = {("P",): Q(-8)}
    for s, a in x.items():
        for r, b in y.items():
            i, ai = reps[s]
            j, aj = reps[r]
            coeff[tuple(sorted((i, j)))] = (a*(r == v) + b*(s == q) - a*b)/(ai*aj)
    return {m: c for m, c in coeff.items() if c}


def sparse(eqs, order):
    """Normalize to leading coefficient one for lex in the specified order."""
    out = []
    leads = set()
    for eq in eqs:
        terms = sorted(eq, key=lambda m: tuple(m.count(x) for x in order), reverse=True)
        lead = terms[0]
        assert leads.isdisjoint(lead)
        leads.update(lead)
        out.append({"*".join(m): str(eq[m]/eq[lead]) for m in terms})
    return out


def classify(pairs):
    axes = [(max(Q(a), Q(b)), min(Q(a), Q(b))) for a, b in pairs]
    if not axes or any(b <= 0 for a, b in axes):
        raise ValueError("supply a nonempty list of positive semiaxes")
    deps, eqs, basis, selected = [], [], ["P"], []
    by_class = defaultdict(dict)
    for i, (a, b) in enumerate(axes, 1):
        x, y = f"X{i}", f"Y{i}"
        deps.append(y)
        eqs.append({(y,): Q(1), ("P",): -a*b})
        if a == b:
            deps.append(x)
            eqs.append({(x,): Q(1), ("P",): -2*a})
            continue
        t = b/a
        group = shape_class(t)
        rows = by_class[group]
        if t in rows:
            j, aj = rows[t]
            deps.append(x)
            eqs.append({(x,): Q(1), (j,): -a/aj})
        else:
            rows[t] = (x, a)
            selected.append(x)
    full = 0
    records = []
    for group, reps in by_class.items():
        assert len(group) in (2, 4)
        complete = len(reps) == 4
        if complete:
            full += 1
            eqs.append(quadric(group, reps))
        variables = [x for x, a in reps.values()]
        basis.extend(variables[:3])
        records.append({"all_rational_shapes": list(map(str, group)),
                        "observed": {str(t): x for t, (x, _) in reps.items()},
                        "full_block": complete})
    order = deps + selected + ["P"]
    gb = sparse(eqs, order)
    assert len(basis) == len(order)-len(gb) == 1+len(selected)-full
    return {"input": [[str(a), str(b)] for a, b in axes], "classes": records,
            "lex_order_largest_first": order, "generators": gb,
            "verified": "All displayed equations vanish. Coefficients are rational.",
            "conditional_on_H": {"trdeg": len(basis), "basis": basis,
                                 "ideal": "These generators are a Groebner basis of the kernel.",
                                 "perimeters_only_trdeg": (len(basis) if any(a == b for a,b in axes)
                                                          else len(selected)-max(0,full-1))}}


def tests():
    cases = [[(4,1),(5,4),(5,3),(9,1)], [(16,1),(17,8),(17,15),(25,9)]]
    a = classify(cases[0])
    assert a["generators"][-1] == {"X1*X3":"1","X2*X3":"-25/41","X2*X4":"17/41",
                                  "X1*X4":"-25/41","P":"-576/41"}
    b = classify(cases[0]+cases[1])
    assert b["conditional_on_H"]["trdeg"] == b["conditional_on_H"]["perimeters_only_trdeg"] == 7
    c = classify([(1,1),(1,2),(2,4),(3,1)])
    assert c["conditional_on_H"]["trdeg"] == 3 and len(c["classes"]) == 1
    assert classify([(1,1)])["conditional_on_H"]["trdeg"] == 1
    assert classify([(5,4),(5,3)])["conditional_on_H"]["trdeg"] == 3
    return [a, b, c]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("checks require assertions")
    result = classify([s.split(",") for s in sys.argv[1:]]) if sys.argv[1:] else tests()
    print(json.dumps(result, ensure_ascii=False, indent=2))
