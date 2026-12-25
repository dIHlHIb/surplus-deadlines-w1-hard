"""Small exact tests for 2-Visits. Standard library only."""
from itertools import combinations_with_replacement
from math import prod


def needs(slots):
    """Enumerate unlabelled pairings and the least deadlines for their pairs."""
    if not slots:
        yield ()
        return
    x = slots[0]
    for j, y in enumerate(slots[1:], 1):
        for rest in needs(slots[1:j] + slots[j+1:]):
            yield tuple(sorted(rest + (max(x, y-x),)))


def all_schedules(n):
    # A pair needing d can use any deadline >= d. Sorted coordinatewise
    # domination is equivalent to a bijection, by exchanging inversions.
    possible = set()
    count = 0
    for d in needs(tuple(range(1, 2*n+1))):
        possible.add(d)
        count += 1
    assert count == prod(range(1, 2*n, 2))
    todo = list(possible)
    while todo:
        d = todo.pop()
        for i, v in enumerate(d):
            if v < (d[i+1] if i+1 < n else 2*n):
                w = d[:i] + (v+1,) + d[i+1:]
                if w not in possible:
                    todo.append(w)
                    possible.add(w)
    return possible


def positions(d):
    """Park tasks in the rightmost available slots at most their deadlines."""
    free = set(range(1, 2*len(d)+1))
    a = []
    for v in sorted(d, reverse=True):
        p = v
        while p and p not in free:
            p -= 1
        if p == 0:
            return None
        a.append(p)
        free.remove(p)
    return tuple(a), tuple(sorted(free, reverse=True))


def match(d, a, t):
    """Exact Position Matching by choosing a triple for the largest target."""
    if not t:
        return True
    for i, v in enumerate(d):
        if i and d[i-1] == v:
            continue
        for j, p in enumerate(a):
            if p <= v and p+v >= t[0]:
                if match(d[:i]+d[i+1:], a[:j]+a[j+1:], t[1:]):
                    return True
    return False


def check_visits():
    total = yes = 0
    for n in range(1, 7):
        feasible = all_schedules(n)
        for d in combinations_with_replacement(range(1, 2*n+1), n):
            pm = positions(d)
            result = pm is not None and match(d, *pm)
            assert (d in feasible) == result, (d, result)
            total += 1
        yes += len(feasible)
    assert (total, yes) == (14776, 9555)
    print('2-Visits:', total, 'multisets,', yes, 'feasible')


def check_padding():
    from functools import lru_cache
    from itertools import combinations

    @lru_cache(None)
    def pairs(d, free):
        if not d:
            return True
        v = d[0]
        for y in reversed(free):
            for x in reversed(free):
                if x < y and max(x, y-x) <= v:
                    left = tuple(t for t in free if t != x and t != y)
                    if pairs(d[1:], left):
                        return True
        return False

    total = yes = 0
    for s in range(1, 4):
        c = s + s % 2
        b = s+c
        for d in combinations_with_replacement(range(1, s+1), s):
            if any(v < i for i, v in enumerate(d, 1)):
                continue
            for t in combinations(range(1, 2*s+1), s):
                aug = (tuple(range(1, c, 2)) + tuple(v+c for v in d)
                       + tuple(i for i in range(b+1, 2*b+1) if i-2*c not in t))
                assert len(aug)-len(set(aug)) == s-len(set(d))
                expected = match(d, tuple(range(1, s+1)), t[::-1])
                assert pairs(aug, tuple(range(1, 2*len(aug)+1))) == expected
                total += 1
                yes += expected
    assert (total, yes) == (114, 98)
    print('Padding:', total, 'cores,', yes, 'feasible')


if __name__ == '__main__':
    check_visits()
    check_padding()
