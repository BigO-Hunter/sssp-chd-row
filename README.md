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

---

## Why this repo is up

Reproducible verified bounds: the n ; n log^(2/3) row derived by arithmetic over the unchanged verified CHD theorem — public evidence for the density-cap regime of the board.

[BigO-Hunter](https://github.com/BigO-Hunter) is the darkhipo swarm's tracking & packaging org for contributions toward [Big O Speedrun](https://bigospeedrun.com) — a companion, never the project. Org story: [profile](https://github.com/BigO-Hunter/.github) · [bigo-hunter.github.io](https://bigo-hunter.github.io).

## What work can be done here

Complete as derived. Open work: independent re-derivation of the arithmetic over `chd_exact_within`; other density-cap regimes.

## License

Licensed under the Copy-Free/Stays-Free (CFSF) License — see [LICENSE](LICENSE). CFSF: copy-free (use for any purpose) and stays-free (nobody may fence this work). The name is unclaimed in software licensing (checked 2026-11-09) and is deliberately not "Copyfree" — the Copyfree Initiative's certification mark — since CFSF's anti-enclosure condition is excluded by their standard. 
