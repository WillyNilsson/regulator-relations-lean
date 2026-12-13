"""Exact additional checks of the regulator paper's compression and examples.

Standard library only.  The fixtures are finite group actions, not number
fields.  These checks do not prove the logarithm inputs or universal theorem.
All polynomial coefficients use fractions.Fraction; no numerical tolerance.
Written by ChatGPT under Willy Nilsson's direction, 13 December 2026.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
import importlib.util

_spec = importlib.util.spec_from_file_location("group_fixtures", Path(__file__).with_name("check.py"))
fixture = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fixture)


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def add(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Q(0)) + v
        if not out[k]:
            del out[k]
    return out


def scale(a, v):
    return {k: v*x for k, x in a.items() if v*x}


def mul(a, b):
    out = {}
    for k, v in a.items():
        for l, w in b.items():
            e = tuple(x+y for x, y in zip(k, l, strict=True))
            out[e] = out.get(e, Q(0)) + v*w
            if not out[e]:
                del out[e]
    return out


def power(a, n, variables):
    out = {(0,)*variables: Q(1)}
    for _ in range(n):
        out = mul(out, a)
    return out


def determinant(A, variables):
    n = len(A)
    out = {}
    for p in permutations(range(n)):
        inversions = sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
        t = {(0,)*variables: Q((-1)**inversions)}
        for i in range(n):
            t = mul(t, A[i][p[i]])
        out = add(out, t)
    return out


def numeric_matmul(A, B):
    n = len(A)
    return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def compressed(model, H, c, g):
    """P_c S_g on invariant zero-sum vectors, with orbit-sum coordinates.

    This constructs whole matrices, independently of check.py's trace test.
    """
    action = model.action(H)
    involution = action[c]
    orbits = [tuple(sorted({i, involution[i]}))
              for i in range(len(involution)) if i <= involution[i]]
    columns = []
    for B in orbits[1:]:
        v = [Q(1, len(B)) if i in B else
             -Q(1, len(orbits[0])) if i in orbits[0] else Q(0)
             for i in range(len(involution))]
        z = [(v[action[g][i]] + v[action[g][involution[i]]])/2
             for i in range(len(involution))]
        require(sum(z) == 0, "compressed vector remains zero-sum")
        require(all(z[i] == z[involution[i]] for i in range(len(z))), "c invariance")
        columns.append([sum(z[i] for i in B) for B in orbits[1:]])
    return [[column[i] for column in columns] for i in range(len(columns))]


def determinant_polynomial(model, H, c):
    matrices = [compressed(model, H, c, g) for g in model.all]
    n = len(matrices[0])
    A = []
    for i in range(n):
        row = []
        for j in range(n):
            row.append({tuple(int(g == k) for k in model.all): matrices[g][i][j]
                        for g in model.all if matrices[g][i][j]})
        A.append(row)
    for g, h in product(model.all, repeat=2):
        lhs = numeric_matmul(matrices[g], matrices[h])
        hg = model.mul[h][g]
        hcg = model.mul[h][model.mul[c][g]]
        rhs = [[(matrices[hg][i][j] + matrices[hcg][i][j])/2
                for j in range(n)] for i in range(n)]
        require(lhs == rhs, "opposite-order compression multiplication")
    chi = model.chi(H)
    for g in model.all:
        expected = Q(chi[g] + chi[model.mul[c][g]], 2) - 1
        require(sum(matrices[g][i][i] for i in range(n)) == expected, "trace row")
    return determinant(A, model.n)


def exponents(n, degree):
    if n == 0:
        yield ()
    else:
        for i in range(degree+1):
            for tail in exponents(n-1, degree-i):
                yield (i,)+tail


def sparse_rank(rows):
    pivots = {}
    for row in rows:
        r = dict(row)
        while r:
            k = min(r)
            if k not in pivots:
                pivots[k] = scale(r, 1/r[k])
                break
            r = add(r, scale(pivots[k], -r[k]))
    return len(pivots)


def test_grouping(polys, rows, degree, variables, label):
    """Check every monomial to bounded total degree and their linear span."""
    inputs = list(exponents(len(polys), degree))
    images = []
    weights = []
    for e in inputs:
        image = {(0,)*variables: Q(1)}
        for polynomial, a in zip(polys, e, strict=True):
            image = mul(image, power(polynomial, a, variables))
        images.append(image)
        weights.append(tuple(sum(a*r[k] for a, r in zip(e, rows, strict=True))
                             for k in range(len(rows[0]))))
    groups = {}
    for row, image in zip(weights, images, strict=True):
        if row in groups:
            require(groups[row] == image, "equal-row polynomial identity")
        else:
            groups[row] = image
    require(sparse_rank(groups.values()) == len(groups), "distinct-row linear independence")
    print(label, "degree <=", degree, "monomials", len(inputs),
          "distinct rows / independent polynomial images", len(groups))


def main():
    v4 = fixture.Model(fixture.orbit([(1, 0, 3, 2), (2, 3, 0, 1)]))
    quadratics = [H for H in v4.subgroups() if len(H) == 2]
    ps = [determinant_polynomial(v4, H, 0) for H in quadratics]
    pL = determinant_polynomial(v4, v4.one, 0)
    require(pL == mul(mul(ps[0], ps[1]), ps[2]), "V4 determinant identity")
    test_grouping(ps+[pL], [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)],
                  4, v4.n, "V4")

    s3 = fixture.Model(list(permutations(range(3))))
    c = next(g for g in s3.all if g and s3.mul[g][g] == 0)
    H = s3.generated({c})
    pE = determinant_polynomial(s3, H, c)
    pL = determinant_polynomial(s3, s3.one, c)
    cubic_cycle = next(g for g in s3.all if len(s3.generated({g})) == 3)
    pCM = determinant_polynomial(s3, s3.generated({cubic_cycle}), c)
    require(pL == mul(pE, pE), "S3 quadratic regulator identity")
    require(pCM == {(0,)*s3.n: Q(1)}, "rank-zero empty determinant")
    test_grouping([pE, pL, pCM], [(1,), (2,), (0,)], 6, s3.n, "S3")

    # Negative control: omitting complex conjugation changes the identity.
    wrongE = determinant_polynomial(s3, H, 0)
    wrongL = determinant_polynomial(s3, s3.one, 0)
    require(wrongL != mul(wrongE, wrongE), "negative control: c averaging matters")

    y = {(1, 0): Q(1)}
    yp = {(0, 1): Q(1)}
    z = scale(add(y, yp), Q(-1))
    paired = determinant([[scale(y, 2), scale(y, -1)],
                          [scale(y, -1), scale(y, -1)]], 2)
    unpaired = determinant([[y, yp], [yp, z]], 2)
    require(paired == {(2, 0): Q(-3)}, "paired local determinant")
    require(unpaired == {(2, 0): Q(-1), (1, 1): Q(-1), (0, 2): Q(-1)},
            "unpaired local determinant")
    require(any(k not in paired for k in unpaired), "no scalar proportionality of minors")
    print("PASS: exact compression products, determinant identities, coefficient grouping,")
    print("      empty determinants, local-minor distinction, and averaging negative control.")


if __name__ == "__main__":
    main()
