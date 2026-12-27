"""Check kernel zero brackets by a second, quadrature-free argument.

This program needs only ratio.json, the analytic uniqueness lemma in the
paper and the Python standard library. No generator code is imported.
"""
import argparse
from fractions import Fraction as Q
from functools import cache
import json
from math import ceil, comb, factorial, floor
from pathlib import Path


def need(test, message):
    if not test:
        raise ValueError(message)


def read(raw):
    def mapping(pairs):
        result = dict(pairs)
        need(len(pairs) == len(result), "duplicate key")
        return result

    def invalid(_):
        raise ValueError("noninteger token")

    return json.loads(raw.decode("ascii"), object_pairs_hook=mapping,
                      parse_float=invalid, parse_constant=invalid)


@cache
def pi_interval():
    # atan(1/2) + atan(1/3) = pi/4. At index 95 the last term is negative.
    lo = sum(Q(4*(-1)**k, (2*k+1)*d**(2*k+1))
             for d in (2, 3) for k in range(96))
    hi = lo + sum(Q(4, 193*d**193) for d in (2, 3))
    step = 10**50
    left, right = Q(floor(lo*step), step), Q(ceil(hi*step), step)
    need(3 < left <= lo < hi <= right < Q(22, 7), "pi bounds")
    return left, right


@cache
def moment(n):
    # u = 1-v^2 gives int_0^1 2 v^2 (1-v^2)^n dv.
    return sum(Q(2*(-1)**k*comb(n, k), 2*k+3) for k in range(n+1))


@cache
def integral(t):
    # Approximate at the midpoint. Taylor to degree 104 with Lagrange error.
    p, q = pi_interval()
    z = (p+q)*t
    need(0 < z < 12, "Taylor domain")
    total = sum((-1)**((i-1)//2)*moment(i+1)*z**i/factorial(i)
                for i in range(1, 105, 2))
    error = z**105/factorial(105) + (q-p)*t
    return total-error, total+error


def bound(low, high, places):
    return [floor(low*10**places), ceil(high*10**places)]


def verify(cert):
    required = {"format": "kernel-ratios-v1", "root_places": 24,
                "integral_places": 30, "ratio_places": 23, "roots": {}}
    need(type(cert) is dict and type(cert.get("roots")) is dict, "root table")
    result = {}
    for key, start, sign in (("a0", 6, 1), ("b0", 10, -1), ("a1", 14, 1)):
        record = cert["roots"].get(key)
        need(type(record) is dict, "root record")
        points = record.get("points")
        need(type(points) is list and len(points) == 2 and
             all(type(x) is int for x in points), "endpoints")
        left, right = (Q(n, 10**24) for n in points)
        need(Q(start, 8) < left < right < Q(start+1, 8) and
             points[1] == points[0]+1, "initial interval or lattice width")
        result[key] = left, right
        margins = []
        for t, direction in ((left, sign), (right, -sign)):
            lo, hi = integral(t)
            pair = bound(lo, hi, 30)
            need(pair[1] == pair[0]+1 and min(x*direction for x in pair) > 0,
                 "endpoint does not have the required strict sign")
            margins.append(pair)
        required["roots"][key] = {"points": points, "integral": margins}

    (a, u), (b, v), (d, w) = (result[k] for k in ("a0", "b0", "a1"))
    required["A"] = bound(b/u, v/a, 23)
    required["relative_gap"] = bound(1-u/b, 1-a/v, 23)
    required["C"] = bound(d/v, w/b, 23)
    need(Q(19, 14) < d/v < w/b < Q(7, 5) < Q(79, 50) < b/u < v/a < Q(8, 5),
         "ratio separation")
    need(v*v/a < Q(9, 4), "second lobe")
    need(json.dumps(required, sort_keys=True) == json.dumps(cert, sort_keys=True),
         "certificate fields or margins")
    return required


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("certificate", nargs="?", type=Path,
                     default=Path(__file__).resolve().parents[1]/"certificates"/"ratio.json")
    result = verify(read(cli.parse_args().certificate.read_bytes()))
    print("Three strict sign reversals verified. Bounds in units of 10^-23")
    for key in ("A", "C", "relative_gap"):
        print(key, *result[key])


if __name__ == "__main__":
    main()
