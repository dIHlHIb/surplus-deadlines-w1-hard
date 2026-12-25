"""Run with python3 -B check.py. Requires only the standard library."""
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import json

from visits import check_visits, check_padding
from paths import check_paths
from reduction import Lists, Core


def check_blocks():
    # Exhaust every column permutation, without assuming block assignments.
    m, M = 4, 8
    digits = (0, 1, 16, 17)
    valid = 0
    for cols in product(permutations(digits), repeat=3):
        sums = [a+2*b+4*c for a,b,c in zip(*cols)]
        if all(0 <= v-digits[i//2*2]*(M-1) < M for i,v in enumerate(sums)):
            for col in cols:
                assert all(d//16 == i//2 for i,d in enumerate(col))
            assert sums[0]+sums[1] == 7 and sums[2]+sums[3] == 231
            valid += 1
    assert valid == 64
    print('One digit group: 13824 arrays,', valid, 'admissible')


def shape(core):
    m = core.data.m
    extra = 0
    deficit = 0
    for p, diff in sorted(core.delta.items()):
        assert 1 <= p <= core.s and diff >= -1
        extra += max(diff, 0)
        deficit -= diff
        assert deficit >= 0
    assert not deficit and extra == 6*m
    q = 0
    for h, change in sorted(core.events.items()):
        assert 1 <= h <= 2*core.s and change == (-1 if h%2 else 1)
        q += change
        assert 0 <= q <= 4*m
    assert q == 0
    assert all(0 <= v < core.data.R**3 for menu in core.data.menus for v in menu)


def verify(core, arcs, skip=None):
    # Direct difference of target and capacity CDFs, cancelling the
    # baseline even targets and loops. Constant between consecutive keys.
    balance = Counter()
    used = set()
    margin = Counter()
    for a,d in arcs:
        assert 1 <= a < d <= core.s and a not in used
        used.add(a)
        balance[a] -= 1
        balance[d] += 1
        margin[2*a] += 1
        margin[a+d] -= 1
    assert {p:v for p,v in balance.items() if v} == dict(core.delta)
    for h, change in core.events.items():
        if skip is None or h not in (skip, skip+1):
            margin[h] -= change
    count = 0
    for h,v in sorted(margin.items()):
        count += v
        if count < 0:
            return h
    assert count == 0
    return None


def check_graphs():
    total = positive = witnessed = 0
    for n in range(2, 5):
        edges = list(combinations(range(n), 2))
        for k in range(3, max(3,n)+1):
            for mask in range(1 << len(edges)):
                graph = {e for j,e in enumerate(edges) if (mask >> j) & 1}
                expected = factorial(k)*sum(set(combinations(c, 2)) <= graph
                                             for c in combinations(range(n), k))
                data = Lists(n,k,graph)
                core = Core(data)
                shape(core)
                found = 0
                for solution in data.solutions():
                    found += 1
                    arcs = core.witness(solution)
                    assert verify(core, arcs) is None
                    value = sum(x*y for x,y in zip(solution[0], data.W))
                    dip = core.dips[0,value]
                    assert verify(core, arcs, dip) == dip
                assert found == expected, (n,k,graph,found,expected)
                total += 1
                positive += bool(found)
                witnessed += found
    assert (total, positive, witnessed) == (138, 25, 222)
    print('Graph cases:', total, 'positive:', positive, 'witnesses:', witnessed)
    print('Deleted-dip rejections:', witnessed)


def samples():
    for row in json.loads(Path(__file__).with_name('examples.json').read_text()):
        data = Lists(row['n'], row['k'], row['edges'])
        core = Core(data)
        shape(core)
        solution = next(data.solutions(), None)
        assert (solution is not None) == row['yes']
        if solution:
            assert verify(core, core.witness(solution)) is None
        print(row['name'], 'r =', 6*data.m, 's =', core.s, 'yes =', bool(solution))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O or PYTHONOPTIMIZE')
    check_visits()
    check_padding()
    check_blocks()
    check_paths()
    check_graphs()
    samples()
