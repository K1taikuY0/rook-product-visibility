"""Check the concrete Cartesian-product counterexample without Lean."""

from itertools import combinations, product


def adjacent(left, right):
    """An edge in the Cartesian product changes exactly one coordinate."""
    return sum(x != y for x, y in zip(left, right)) == 1


def color(cell):
    """Evaluate the coloring for p=3 with disjoint palettes by layer."""
    layer, row, column = cell
    row_high, row_low = divmod(row, 3)
    col_high, col_low = divmod(column, 3)
    return 3 * layer + (row_low + col_low - row_high * col_high) % 3


def main():
    side = 7
    vertices = list(product(range(2), range(side), range(side)))
    neighborhoods = {
        x: {y for y in vertices if adjacent(x, y)} for x in vertices
    }
    shades = {x: color(x) for x in vertices}
    assert set(shades.values()) == set(range(6))

    checked = 0
    for x, y in combinations(vertices, 2):
        if shades[x] != shades[y]:
            continue
        checked += 1
        if y not in neighborhoods[x]:
            assert any(
                shades[z] != shades[x] for z in neighborhoods[x] & neighborhoods[y]
            ), (x, y)

    diagonal = {(0, i, i) for i in range(side)}
    for x in (v for v in vertices if v[0] == 0):
        assert x in diagonal or (neighborhoods[x] & diagonal)

    print(f"{len(vertices)} vertices and {len(set(shades.values()))} colors.")
    print(f"Verified all {checked} same-color pairs in the Cartesian product.")
    print("The seven diagonal cells dominate one rook layer.")


if __name__ == "__main__":
    main()
