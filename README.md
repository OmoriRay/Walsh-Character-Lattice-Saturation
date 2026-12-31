# Saturation of partial character tables of abelian p-groups

Paper 17 by omoriray, release v2.1.0. For a nontrivial abelian p-group of
exponent q, the maximum base-p logarithmic index of k selected rows
over the character ring is q/p times the sum of the base-p digit weights
of 0 through k-1.

- [Manuscript](paper/main.pdf) and [source](paper/main.tex)
- [Submission PDF](paper/tlms-submission.pdf) and [source](paper/tlms-submission.tex)
- [Citation](CITATION.cff), [Zenodo metadata](.zenodo.json) and [MIT license](LICENSE)

## Results in v2.1.0

Theorem 7.4 treats odd primes p and sets of size p^d in F_p^m with
1 <= d < m. The second distinct base-p logarithmic index is
`F_p(p^d) - d(p-1) + 1`. It is attained by replacing one point of a
d-flat with a point outside it. The only additional case is (p,d) = (3,2),
where three parallel lines spanning affine dimension three also attain it.
The proof received an independent AI review. The finite checks below cover three cases. This preprint has not undergone journal peer review.

## Results in v2.0.0

- Theorem 5.3 determines each sharp Smith bound at fixed affine dimension.
  One down-set attains the bounds simultaneously.
- Theorem 6.5 bounds the global index for every finite abelian group.
  Equality holds exactly on subgroup cosets.
- Theorem 7.1 proves agreement of Smith layers with punctured Reed-Muller
  spaces through degree p. A six-variable quadric gives a one-dimensional
  excess at degree p+1 for each prime.
- Proposition 7.3 computes the second distinct binary value by a recurrence
  without enumerating down-sets. The loss at size 2^d is d-1 for 2 <= d < m.

The paper gives geometric equality criteria for binary cubes, cyclic
p-groups and sets of prime-power size. General abelian p-groups admit
a recursive arithmetic test.

## Reproduce

Run from the project root with Python 3.10+, Node.js 22+ and Tectonic 0.17.
The build uses the cached Tectonic bundle. On a fresh installation, first
run `tectonic paper/main.tex` with bundle access to populate the cache.

```sh
python scripts/verify_certificates.py
node .github/check.mjs
```

The Python verifier uses only the standard library. Its ten exhaustive
enumerations cover 67,362 nonempty subsets, including 8,042 maximizers,
in binary dimensions 1-4, ternary dimensions 1-2, the cyclic groups
of orders 4, 8 and 9, and the product of cyclic groups of orders 4 and 2.
The second calculation in binary dimension 3 checks the general
cyclotomic implementation against the binary counts and adds no new sets.

The elementary tables cover 49 fixed-dimension maxima and 34 binary
second-value cases including empty sets. The larger-hull formula is
compared with the optimum over all feasible larger dimensions in 2,046
cases through dimension 10. Direct Smith calculations check the exceptional
branch at 9, 17 and 33 points. Shadow minimization and initiality are tested
on 12,864 families in individual ranks.

For the odd-prime second values, the verifier computes exact cyclotomic
Smith factors on affine orbit representatives. It checks coverage by
orbit sizes and tests the geometry independently on each representative.

| (p,m,k) | Second log index | Sets | One-point swaps | Exceptional |
| --- | ---: | ---: | ---: | ---: |
| (3,2,3) | 2 | 72 | 72 | 0 |
| (5,2,5) | 7 | 3000 | 3000 | 0 |
| (3,3,9) | 15 | 7254 | 6318 | 936 |

For the 261-point ternary quadric, direct character elimination through
order 4 gives (1, 7, 27, 71, 141). Independent polynomial ranks give
(1, 7, 27, 71, 140). The carry pairing is 1 for all eleven primes through
31. Checks also cover the 36-point binary quadric, odd-prime hulls,
degree compression and sharp distance bounds.

Separate integer lattice calculations check all 63 nonempty sets in C6
and 4,095 in C2 x C6, with equality on exactly 12 and 44 cosets. The
verifier also rejects 34 mutations, including four testing the odd-prime
gap and both equality cases. These finite tests supplement
the proofs. The Node check builds both PDFs, checks diagnostics and page
counts, verifies ASCII, source identity and release metadata, and compares
the numerical claims in the paper with the Python output.
