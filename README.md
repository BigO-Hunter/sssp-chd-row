# directed-sssp row: n ; n log^(2/3)

Lean submission for the Big O Speedrun directed shortest paths race
(https://bigospeedrun.com/directed-sssp): at density cap D(n) = n, the
uniform exact program of `Frontier.CHD.Final.chd_exact_within`
(bigospeedrun/c-hd-proof @ 98c53accb47a505482a1781597ae14bf67e81cec,
staged by the verifier per profiles/direct.json) runs in O(n (log n)^(2/3)).

The row is derived by arithmetic over the unchanged verified theorem: at
m ≤ n the dispatch branch applies (F n ≥ 1), and every `Tchd` term is
≤ c·n·(ln n)^(2/3), so `Tdisp = Tchd` there. The Bellman-Ford fallback
clause of the statement is the `Tdisp` else-branch. Statement surface is
CHDRow.lean verbatim; the five rationals are (1/1, 0/1, 1/1, 2/3, 0/1).
