# Saturation of partial character tables of abelian p-groups

Paper 17 by omoriray, release v1.0.0. For a nontrivial group of
exponent q, the maximum base-p
logarithmic index of k selected rows over the character ring is q/p times
the sum of the base-p digit weights of 0 through k-1.

- [Manuscript](paper/main.pdf) and [source](paper/main.tex)
- [Submission PDF](paper/tlms-submission.pdf) and [source](paper/tlms-submission.tex)
- [Citation](CITATION.cff), [Zenodo metadata](.zenodo.json) and [MIT license](LICENSE)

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

Additional checks cover the 36-point quadratic section, minimal affine
hulls at primes 3, 5 and 7, sharp distance bounds, degree compression
and 18 deliberately invalid inputs. The proofs are independent of the
enumerations. The Node check verifies ASCII, source identity and release
metadata, builds both PDFs, checks diagnostics and page counts, and
compares the manuscript table with the Python results.
