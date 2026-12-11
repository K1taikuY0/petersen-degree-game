"""Reproduce the bounded-game values and extract winning moves.

Run "python search.py" for the table in the note. Run with "--play" to
inspect one optimal line for each of the three opening representatives.
"""

import argparse
from functools import cache
from itertools import combinations


VERTICES = tuple(combinations(range(5), 2))
EDGES = tuple(
    (u, v)
    for u, v in combinations(range(len(VERTICES)), 2)
    if set(VERTICES[u]).isdisjoint(VERTICES[v])
)
STARS = tuple(
    sum(1 << e for e, endpoints in enumerate(EDGES) if v in endpoints)
    for v in range(len(VERTICES))
)
BOARD = (1 << len(EDGES)) - 1


def bits(mask):
    """Yield the singleton masks contained in mask, in edge order."""
    while mask:
        edge = mask & -mask
        yield edge
        mask ^= edge


def closed(maker):
    return any(maker & star == star for star in STARS)


@cache
def can_force(turns, maker=0, breaker=0):
    """Can Maker complete a star within turns of Maker's own moves?"""
    if closed(maker):
        return True
    if not any(
        not (breaker & star) and (star & ~maker).bit_count() <= turns
        for star in STARS
    ):
        return False
    available = BOARD & ~(maker | breaker)
    for move in bits(available):
        if after_maker(turns - 1, maker | move, breaker):
            return True
    return False


def after_maker(turns, maker, breaker):
    if closed(maker):
        return True
    replies = BOARD & ~(maker | breaker)
    return bool(replies) and all(
        can_force(turns, maker, breaker | reply) for reply in bits(replies)
    )


def value(maker=0, breaker=0):
    """Minimax number of further Maker moves, or None if Maker loses."""
    unclaimed = (BOARD & ~(maker | breaker)).bit_count()
    return next(
        (n for n in range((unclaimed + 1) // 2 + 1) if can_force(n, maker, breaker)),
        None,
    )


def optimal_line(maker, breaker):
    """Return an optimal continuation, with ties resolved by edge order."""
    moves = []
    remaining = value(maker, breaker)
    if remaining is None:
        raise ValueError("The position is losing for Maker")
    while not closed(maker):
        available = BOARD & ~(maker | breaker)
        move = next(
            move
            for move in bits(available)
            if after_maker(remaining - 1, maker | move, breaker)
        )
        maker |= move
        moves.append(("Maker", move.bit_length() - 1))
        if closed(maker):
            break
        replies = BOARD & ~(maker | breaker)
        remaining -= 1
        reply = next(
            reply
            for reply in bits(replies)
            if not can_force(remaining - 1, maker, breaker | reply)
        )
        breaker |= reply
        moves.append(("Breaker", reply.bit_length() - 1))
    return moves


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--play", action="store_true")
    args = parser.parse_args()
    print(f"Optimal horizon from the empty board: {value()}")
    print("Breaker edge after Maker edge 0 | Further Maker moves | Maker's next edge")
    for edge in range(1, len(EDGES)):
        position = (1, 1 << edge)
        line = optimal_line(*position)
        print(edge, value(*position), line[0][1], sep=" | ")
        if args.play and edge in (1, 3, 4):
            print("  continuation:", ", ".join(f"{side} {e}" for side, e in line))


if __name__ == "__main__":
    main()
