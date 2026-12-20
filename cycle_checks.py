"""Finite checks of the sparse tests and the transport convention in version 3.

Python 3.10+.  All words in the stated ranges are evaluated directly.
The checks supplement the proofs.  They do not use a formal proof as an oracle.
"""
from itertools import product
from functools import lru_cache


def rotations(p, slots, degree, length):
    # r is addition by one.  Its order on the chosen prefix at stage i
    # is p^(2i).  Each successive correction is divisible by p times the
    # preceding order.  Letter A advances, B fixes the slot.
    assert slots in (p, p*p)
    letters = "AB"
    words = ["".join(t) for n in range(length+1) for t in product(letters, repeat=n)]
    pos = {w: i for i, w in enumerate(words)}
    prev = [(w[0], pos[w[1:]]) for w in words[1:]]
    counts = {"": [1]*len(words)}
    largest = 0

    @lru_cache(None)
    def observe(h, edits):
        # Read the top base-p digit of the second coordinate at stage h.
        # An edit (a,s,v,m,z) changes only the input with letter a, slot s
        # and second coordinate v modulo m.  The old action is applied last.
        order = p**(2*h)
        states = [(0, 0)]
        for a, j in prev:
            s, x = states[j]
            for b, t, v, m, z in reversed(edits):
                if a == b and s == t and x % m == v:
                    x = (x + z) % order
            if a == "A":
                x = (x + (s == slots-1)) % order
                s = (s + 1) % slots
            states.append((s, x))
        return [x // (order//p) for _, x in states]

    # A reading is a signed sum of final colours.  Only the constant
    # reading at height zero uses a different colour.
    reps = {"": [(1, ())]}
    for h in range(1, degree+1):
        m = p**(2*h-2)
        for suffix in product(letters, repeat=h-1):
            t = "".join(suffix)
            for letter in letters:
                term = letter + t
                next_terms = []
                for sign, edits in reps[t]:
                    for s, v in product(range(slots), range(m)):
                        c = 1 if h == 1 else v // (m//p)
                        if not c:
                            continue
                        change = (letter, s, v, m, c*m*p)
                        next_terms.append((sign, edits+(change,)))
                        next_terms.append((-sign, edits))
                reps[term] = next_terms
                calc = [0]*len(words)
                for sign, edits in next_terms:
                    assert len(set(e[1] for e in edits)) <= h
                    largest = max(largest, len(set(e[1] for e in edits)))
                    for j, x in enumerate(observe(h, edits)):
                        calc[j] = (calc[j] + sign*x) % p
                # Direct subsequence counts, computed by a suffix recursion.
                direct = [0]
                for a, j in prev:
                    direct.append((direct[j] + (a == letter)*counts[t][j]) % p)
                assert direct == calc, (term, p, slots)
                counts[term] = calc

    # Independently multiply upper unitriangular matrices.  Generator A
    # occupies alternating positions on the first superdiagonal, B the rest.
    # In the (i,j) entry one must read the alternating word from i up to j.
    n = degree + 1
    for index, w in enumerate(words):
        a = [[int(i == j) for j in range(n)] for i in range(n)]
        for letter in w:
            for j in reversed(range(1, n)):
                if letters[(j-1) % 2] == letter:
                    for i in range(n):
                        a[i][j] = (a[i][j] + a[i][j-1]) % p
        for i in range(n):
            for j in range(i+1, n):
                u = "".join(letters[k % 2] for k in range(i, j))
                assert counts[u][index] == a[i][j]
    print(f"p={p}, slots={slots}, through degree {degree}, {len(words)} words of length at most {length}, "
          f"{len(counts)-1} nonempty subwords, {observe.cache_info().currsize} observations, "
          f"at most {largest} changed slots, UT({n},{p}) matched")


def transport():
    # The origin is 0. Edges to both sides of each designated position
    # in [0,4] have trivial section. Use a nonabelian group on four points.
    one, r, b = tuple(range(4)), (1,2,3,0), (1,0,3,2)
    mul = lambda f, g: tuple(f[i] for i in g)
    inv = lambda f: tuple(f.index(i) for i in range(4))
    edge = [one]*16
    edge[8] = b
    edge[13] = r

    def path(s, z):
        a = one
        for _ in range(abs(z)):
            if z >= 0:
                a = mul(edge[s], a)
                s = (s+1) % 16
            else:
                s = (s-1) % 16
                a = mul(inv(edge[s]), a)
        return a

    mismatches = 0
    for s, u, value in product(range(16), range(5), (b, r)):
        t = path(0, s)
        expected = mul(t, mul(value, inv(t)))
        def read(z):
            step = path(s, z)
            assert mul(path(u, -z), step) == one
            return mul(inv(step), mul(value, step))
        assert read(u-s) == expected
        mismatches += read((u-s) % 16) != expected
    assert mismatches
    print(f"Signed shifts matched in 160 cases. Unsigned residues disagreed in {mismatches} cases.")


if __name__ == "__main__":
    rotations(2, 2, 3, 8)
    rotations(2, 4, 2, 10)
    rotations(3, 3, 2, 9)
    transport()
    print("All checks passed.")
