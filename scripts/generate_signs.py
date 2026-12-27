"""Generate exact certificates for five intervals of dyadic sine sums."""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import json
import sys

N = 1278
CASES = ((3, 6), (3, 15), (3, 30), (3, 75), (4, 42))
A = Q(5, 7)
CAP = Q(19, 200)
PHASE_SCALE = 1792 << 13


def require(ok, message):
    if not ok:
        raise ValueError(message)


def data(m, u):
    q = (1 << (N+1)) - 1
    p = (isqrt(5*q*q)-q)//2
    require(gcd(p, q) == 1 and (2*p+q)**2 < 5*q*q < (2*p+q+2)**2,
            "base fraction")
    root = Q(p, q)
    end = N*u
    times = [m*N]
    while m*((2 << len(times))-1) < u:
        times.append(2*times[-1]+times[0]+len(times)*isqrt(N))
    require(m*((2 << len(times))-1) > u and end-times[-1] > 40,
            "stage parameters")
    points = [root]
    for k in times:
        points.append(points[-1]+A/(1 << k))
    phase = (A*(1 << (end-times[-1]))) % 1
    shift = [Q(9, 8)-phase+Q(j, 256) for j in (1, 2)]
    require(Q(1, 4) < shift[0] < shift[1] < Q(3, 4), "phase range")
    lo, hi = [points[-1]+t/(1 << end) for t in shift]
    require(0 < lo < hi < 1 and (hi-lo)*(1 << (end+8)) == 1, "width")
    for j, k in enumerate(times):
        require(A <= (lo-points[j])*(1 << k) <
                (hi-points[j])*(1 << k) <= Q(3, 4), "small argument")
        latest = end-14 if j+1 == len(times) else times[j+1]-15
        require((hi-points[j+1])*(1 << (latest+14)) <= 1, "phase drift")
    return end, times, points, shift, lo, hi


def shared(lo, hi, end):
    """Expand the right endpoint. Undo steps until the open cylinder fits."""
    a, b = hi.as_integer_ratio()
    p, q, r, s = 1, 0, 0, 1
    digits = []
    # Once q reaches this bound the cylinder is shorter than the input.
    while q.bit_length() <= end//2+4:
        require(b > 0, "unexpected rational boundary")
        d, rem = divmod(a, b)
        digits.append(d)
        a, b = b, rem
        p, q, r, s = d*p+r, d*q+s, p, q
    require(q*(q+s) > 1 << (end+8), "insufficient digits")

    def location(z):
        x, y = z.as_integer_ratio()
        return (x*q-y*p)*(x*(q+s)-y*(p+r))

    while location(lo) > 0:
        d = digits.pop()
        p, q, r, s = r, s, p-d*r, q-d*s
        require(q > 0, "no common prefix")
    require(location(lo) < 0 and location(hi) < 0, "endpoint on a boundary")
    require(abs(p*s-q*r) == 1, "invalid continuants")
    return digits, q


def even_convergents(beta):
    a, b = beta.as_integer_ratio()
    word = []
    while b:
        v, t = divmod(a, b)
        word.append(v)
        a, b = b, t
    if len(word) % 2 == 0:
        word[-1] -= 1
        word.append(1)
    p, q, r, s = 1, 0, 0, 1
    out = []
    for digit in word:
        p, q, r, s = digit*p+r, digit*q+s, p, q
        out.append(Q(p, q))
    require(out[-1] == beta and len(set(out)) == len(out), "folded word")
    return out


def weighted(digits, times, points, folded):
    threshold = [isqrt((1 << k)-1)+1 for k in times]
    anchors, low, high, large = [], [], [], []
    other = [0]*len(times)
    early, group = 0, -1
    p, q, r, s = 1, 0, 0, 1
    for j, d in enumerate(digits):
        if j:
            require(d > 0, "later digit")
            top = 1+isqrt((d+2)**3)
            i = len(anchors)
            if i < len(times) and q == points[i].denominator:
                require(p == points[i].numerator, "anchor mismatch")
                anchors.append(j-1)
                low.append(isqrt(d**3))
                high.append(top)
            else:
                while group+1 < len(times) and q >= threshold[group+1]:
                    group += 1
                if group < 0:
                    early += top
                else:
                    other[group] += top
                if d >= 1 << 100:
                    z = (Q(p, q)-points[0])/A
                    require(q % points[0].denominator == 0, "fold denominator")
                    large.append([j-1, q.bit_length(), d.bit_length(), folded.index(z)])
        p, q, r, s = d*p+r, d*q+s, p, q
    require(len(anchors) == len(times), "missing anchor")
    return anchors, low, high, early, other, large, q


def startup(lower, cost, k):
    """Greatest h with 2^(5h) strictly less than the squared ratio."""
    z = (Q(379, 1000)*lower/cost)**2
    h = (((z.numerator-1)//z.denominator).bit_length()-1)//5
    require(14 <= h < k and (1 << (5*h)) < z <= (1 << (5*h+5)), "early margin")
    return k-h


def bounds(times, end, last, low, high, early, other):
    require(end % 2 == 0 and last**2 > 1 << times[0], "tail cutoff")
    cost = 111+CAP*(51*times[0]+24+early)
    start = startup(low[0], cost, times[0])
    bill = 110+CAP*(51*end+24+early)+Q(1 << (3*end//2), last**3)
    for j, base in enumerate(low):
        require(other[j]*1000 <= base, "weight in group")
        require(bill*(1 << 46) < base, "previous groups")
        if j+1 < len(low):
            bill += CAP*(high[j]+other[j])
    rest = bill+CAP*other[-1]
    require(10000*rest < low[-1], "terminal error")
    return start, rest


def suffix(lo, hi, point, end, lower, rest):
    bits = []
    gaps = []
    for ell in range(end-13, end+1):
        x, y = (lo-point)*(1 << ell), (hi-point)*(1 << ell)
        require(x > 1 << 20, "large argument")
        cell = (x-Q(3, 8))*2//1
        left = Q(3, 8)+Q(cell, 2)
        gap = min(x-left, left+Q(1, 2)-y)
        require(gap > 0 and (gap*PHASE_SCALE).denominator == 1, "phase cell")
        gaps.append(int(gap*PHASE_SCALE))
        bits.append("10"[cell % 2])
        amp = 4*gap
        claim = Q(1, 2000)
        if ell == end:
            require(bits[-1] == "0" and x % 1 == Q(33, 256) and y % 1 == Q(17, 128),
                    "terminal phase")
            amp, claim = Q(499, 500), Q(11, 200)
        require(((amp-Q(1, 1 << 20))/18-claim)*lower > rest, "sign margin")
    return "".join(bits), gaps


def row(m, u):
    end, times, points, shift, lo, hi = data(m, u)
    digits, last = shared(lo, hi, end)
    digest = sha256("".join(f"{z:x}\n" for z in digits).encode("ascii")).hexdigest()
    beta = (points[-1]-points[0])/A
    folded = even_convergents(beta)
    require(all((c-points[0])/A in folded for c in points), "missing fold")
    cuts = [(f-beta)*A*(1 << end) for f in folded]
    clearance = min(max(shift[0]-v, v-shift[1], Q(0)) for v in cuts)
    require(clearance > 0, "cut in closed interval")
    pos, low, high, early, other, large, q = weighted(digits, times, points, folded)
    require(q == last, "continued fraction disagreement")
    start, rest = bounds(times, end, last, low, high, early, other)
    word, gaps = suffix(lo, hi, points[-2], end, low[-1], rest)
    return {
        "parameters": [m, u], "K": end, "levels": times,
        "theta_over_1792": [int(1792*t) for t in shift],
        "prefix_length": len(digits), "digits_sha256": digest,
        "cutoff_bits": last.bit_length(), "anchor_indices": pos,
        "anchor_lower_bits": [t.bit_length() for t in low],
        "fold_length": len(folded), "fold_clearance_per_mille": int(1000*clearance),
        "large": large, "positive_from": start, "last14": word,
        "first_negative": end-13+word.index("0"), "phase_gaps": gaps,
    }


def generate():
    return {"format": "dyadic-signs-v1", "n": N, "gap_scale": PHASE_SCALE,
            "windows": [row(m, u) for m, u in CASES]}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="create a new JSON file")
    mode.add_argument("--check", nargs="?", type=Path,
                      const=(Path(__file__).resolve().parents[1]/"certificates"/"signs.json"),
                      help="compare regenerated bytes with the certificate")
    args = cli.parse_args()
    raw = (json.dumps(generate(), indent=2, sort_keys=True)+"\n").encode("ascii")
    if args.output is not None:
        with args.output.open("xb") as stream:
            stream.write(raw)
    elif args.check is not None:
        require(args.check.read_bytes() == raw, "certificate differs")
        print("Regenerated all five windows. SHA-256", sha256(raw).hexdigest())
    else:
        sys.stdout.buffer.write(raw)


if __name__ == "__main__":
    main()
