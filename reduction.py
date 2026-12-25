"""Compact construction for the 2-Visits reduction. All coordinates are integers."""
from collections import Counter
from itertools import permutations


class Lists:
    """G has vertex set range(n). Edges are unordered pairs, k >= 3."""

    def __init__(self, n, k, edges):
        rows = list(permutations(range(k), 2))
        m = self.m = len(rows)
        self.bits = l = (n*n).bit_length()
        self.M = M = 1 << l
        self.K = m*M
        self.R = R = m*M*M+1
        self.W = [R**c << b for c in range(3) for b in range(l)]
        self.digits = [2*M*h+b for h in range(m//2) for b in (0, 1)]
        links = [[((i,j), (j,i)) for i,j in rows if i<j], [], []]
        for i in range(k):
            path = [r for r in rows if r[0] == i]
            for h, pair in enumerate(zip(path, path[1:])):
                links[1+h%2].append(pair)
        info = {}
        for c, pairs in enumerate(links):
            left = sorted(set(rows).difference(*pairs))
            complete = pairs + list(zip(left[::2], left[1::2]))
            for block, pair in enumerate(complete):
                for side, r in enumerate(pair):
                    info[r, c] = (2*M*block, side, block >= len(pairs))
        # Menus indexed by weighted sum. Store the digit word as a witness.
        self.menus = []
        oriented = sorted({p for edge in edges for p in permutations(edge)})
        for i,j in rows:
            menu = {}
            for u,v in oriented:
                word = []
                for c in range(3):
                    base, flip, dummy = info[(i,j), c]
                    label = n*u+v if c == 0 else (0 if dummy else (u if i<j else v))
                    word.extend(base + (((label >> b) & 1) ^ flip) for b in range(l))
                menu[sum(x*y for x,y in zip(self.W, word))] = tuple(word)
            self.menus.append(menu)

    def solutions(self):
        """Exact cover by digit words. Meant only for small graphs."""
        bit = {d: 1 << i for i, d in enumerate(self.digits)}
        options = [[(word, sum(bit[x] << (j*self.m) for j,x in enumerate(word)))
                    for word in menu.values()] for menu in self.menus]

        def visit(i, used, chosen):
            if i == self.m:
                yield tuple(chosen)
                return
            for word, mask in options[i]:
                if not used & mask:
                    yield from visit(i+1, used | mask, chosen+[word])

        return visit(0, 0, [])


class Core:
    """[1,s] with deadline changes delta and demand changes events.

    At every other coordinate the deadline multiplicity is one. Start
    with the even targets, remove rises and insert drops. For the actual
    2-Visits instance use c=s+1 and the padding described in the paper.
    """

    def __init__(self, data):
        self.data = data
        m, K, R, W = data.m, data.K, data.R, data.W
        J = len(W)
        D = (K*R**3) << (J+12)
        P = 1000*D
        g = (10**6*m*P) << (J+6)
        U = 2*g
        F = U-g//2
        offsets = list(range(1,m+1)) + list(range(100*m+1,101*m+1))
        self.initial = [F+(i*P << J) for i in offsets]
        self.guards = list(range(U-2*m+1, U+1))
        self.delta = Counter()
        self.events = {}

        def event(h):
            assert h not in self.events
            self.events[h] = 1 if h%2 == 0 else -1

        def sources(values):
            for a in values:
                self.delta[a] -= 1
                event(2*a)

        sources(self.initial+self.guards)
        self.stages = []
        for t in range(1, J+3):
            V = U+100*g
            F = (F+V)//2
            if t <= J:
                new = []
                coefficient = 32*W[t-1] << (J-t)
                ends = {(side,d): V+coefficient*(2*d-4*K if side == 0 else -d)
                        for side in (0,1) for d in data.digits}
                assert len(set(ends.values())) == 2*m and min(ends.values()) >= V-D
                centers = [F+(i*P << (J-t)) for i in offsets]
                if t == J:
                    A = centers[m:]
            else:
                new = list(range(U+3*g-m+1, U+3*g+1))
                sources(new)
                ends = {i:V for i in range(m)}
                centers = [F+(i*P >> (t-J)) for i in range(1, m+1)]
            self.stages.append((new, ends))
            for y in centers:
                assert 4974*g < 100*(y-U) < 4976*g
                C = (new[-1] if new else U)+y-4*D+1
                assert C%2 == 1
                event(C)
            for z in ends.values():
                if t < J:
                    event(2*z)
                else:
                    self.delta[z] += 1
            U, g = V, 100*g

        self.s = s = U+100*g+1
        self.delta[s] += 2*m
        self.dips = {}
        for i, menu in enumerate(data.menus):
            C = (A[i]+s+1)//2 + centers[i]-16*K*sum(W)
            assert C%2 == 1 and 48*g < C-2*U < 50*g
            event(C)
            for value in menu:
                h = A[i]-16*value+s
                assert h%2 == 1 and 96*g < h-2*U < 104*g
                self.dips[i, value] = h
                event(h)
                event(h+1)
        for i in range(m):
            event(2*(U+60*g+i)+1)

    def witness(self, words):
        """Return nonloops. Guards are deliberately assigned in reverse order."""
        values, guards = self.initial[:], self.guards[:]
        arcs = []
        m = self.data.m
        for t, (new, ends) in enumerate(self.stages):
            if new:
                guards = new
                destinations = list(ends.values())
            else:
                destinations = [ends[side, word[t]] for side in (0,1) for word in words]
            for i, z in enumerate(destinations):
                a = values[i]
                assert (a+z)%2 == 0
                y = (a+z)//2
                arcs.extend([(a,z), (guards[-1-i],y)])
                values[i] = y
            guards = sorted(destinations)
        for x,a in zip(values[:m], values[m:]):
            e = (a+self.s+1)//2
            arcs.extend([(x,e), (e,self.s), (a,self.s)])
        return arcs
