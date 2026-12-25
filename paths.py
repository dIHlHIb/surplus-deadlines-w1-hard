"""Finite attacks on the local inequalities. All coordinates relative to U."""
from itertools import combinations, permutations


def span(lo, hi):
    return (1 << hi) - (1 << max(0, lo))


def search(starts, slots, end, drops, rises, terminal=False):
    # A bit represents one integer threshold, including 0 and 2*end.
    limit = 2*end+1
    mask = span(0, limit)
    delta = [0]*limit
    for i in rises:
        delta[i] += 1
    for i in drops:
        delta[i] -= 1
    q = 4
    need = [0]*5
    for h, change in enumerate(delta):
        q += change
        need[q] |= 1 << h

    def allowed(c):
        a, b, u, v = c
        ab, uv, left, right = a & b, u & v, a | b, u | v
        return not ((need[4] & ~(ab & uv)) |
                    (need[3] & ~((ab & right) | (uv & left))) |
                    (need[2] & ~(ab | uv | (left & right))) |
                    (need[1] & ~(left | right)))

    def extend(routes, c, free):
        # For pruning we extend the final coverage of each mover indefinitely.
        # Hence failure cannot be repaired by adding intermediate arrivals.
        if not allowed(c):
            return
        actual = [bits & span(0, p[-1]+end) if terminal and p else bits
                  for p, bits in zip(routes, c)]
        if allowed(actual):
            yield tuple(tuple(p) for p in routes)
        for j, y in enumerate(free):
            for i, route in enumerate(routes):
                if route and route[-1] < y:
                    old = c[i]
                    c[i] &= ~span(route[-1]+y, 2*y)
                    route.append(y)
                    yield from extend(routes, c, free[j+1:])
                    route.pop()
                    c[i] = old

    # Select which paths move and enumerate all injective first arrivals.
    # Optimistic tails in a through stage go beyond the horizon. A terminal
    # tail must hit the common sink, which is allowed to be a first arrival.
    for k in range(5):
        for movers in combinations(range(4), k):
            for first in permutations(slots, k):
                c = [span(0, x+end) if terminal else mask for x in starts]
                routes = [[] for _ in starts]
                for i, y in zip(movers, first):
                    routes[i].append(y)
                    c[i] = span(0, starts[i]+y) | span(2*y, limit)
                yield from extend(routes, c, [y for y in slots if y not in first])


def check_paths():
    starts = (-16, -6, -1, 0)
    slots = (40, 41, 42, 43, 45, 46, 47, 48, 51, 84, 97, 98, 100)
    counts = [0]*5
    extras = 0
    for routes in search(starts, slots, 100, (41, 45), (196, 200)):
        retained = routes.count(())
        counts[retained] += 1
        early = sorted(p for p in routes if p and p[0] <= 51)
        assert len(early) <= 2 <= len(early)+retained
        if retained:
            continue
        extras += any(len(p)>1 for p in routes)
        late = [(x, p[0]) for x, p in zip(starts, routes) if p[0]>51]
        deadlines = sorted(d for _, d in late)
        assert deadlines[0] <= 98 and deadlines[1] <= 100
        capacities = [x+d for x, d in late]
        assert capacities == sorted(capacities)
        for p, h, center in zip(early, capacities, (42, 47)):
            assert center-2 <= p[0] <= p[-1] <= h//2 <= center
    assert counts == [11, 108472, 237426, 6284, 1] and extras == 4
    print('Through stage: by retained count', counts, 'extra moves at zero retention', extras)

    starts = (-10, -4, -1, 0)
    slots = (43, 44, 45, 46, 47, 48, 49, 50, 51, 79, 96, 100)
    accepted = 0
    for bits in range(16):
        dips = tuple(91+2*i for i in range(4) if (bits >> i) & 1)
        result = list(search(starts, slots, 101, (45, 49, 121, 123)+dips,
                             tuple(d+1 for d in dips), True))
        assert bool(result) == ({91, 97} <= set(dips))
        for routes in result:
            assert tuple(p[:1] for p in routes) == ((), (), (46,), (49,)), routes
        accepted += len(result)
    assert accepted == 189
    print('Terminal: 16 dip sets,', accepted, 'feasible route tuples in total')


if __name__ == '__main__':
    check_paths()
