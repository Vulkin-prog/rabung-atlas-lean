# Mathematical findings and remaining obligations

The reference is [Zenodo 23339668](https://doi.org/10.5281/zenodo.23339668). [Page and line numbers](concordance.md) refer to that edition. Here “proved” refers to the Lean library. The [arithmetic replay](audit.json) is separate evidence. No mathematical error was found in the seven statements under the conventions in the paper. These notes propose changes for a future revision. Priority is unassessed.

## Construction and elementary cardinalities

**Proposition 2.1.** A profile specifies the truth of ordinary avoidance at `M+1` and its failure at `M`. It similarly records the prefix at `L` and failure at `L+1`. The test `level_iff` works for every `2 ≤ k ≤ p`. The endpoint `k=p` is permissible because each nonzero-step residue window still meets zero at most once. The proof of `atlas_bound` recovers `r ≥ 2` from divisibility and the passing test. The library's `pass_free` treats each nonconstant assignment on the multiples. The final strict inequality uses an interval of exactly `(k-1)p+1` sites.

**Lemma 6.1.** For two surjections in succession, equality of the outer cardinality bounds forces equality throughout and makes both maps bijective. Constructing the maps from a given arithmetic certificate remains a distinct task.

## Quadratic propagation

**Theorem 8.1.** A homomorphism of multiplicative monoids with zero out of a field is extended at zero. A flat prefix cannot have value zero because two consecutive arguments cannot both vanish. This supplies all cancellation needed in the identities. The central 26-site pattern therefore holds over arbitrary fields with `χ(-1)=1`. The odd-exponent conclusion needs only the indicated exponent on nonzero inputs.

* The 18 identities of the table, the additional phase identity and the three continuations are proved by polynomial reduction. The original proof already supplies the additional identity in the text.
* The selected ten neutral sites imply `χ(2)^5 = 1`. Consequently the ten-site criterion at exponent nine works for **every odd exponent coprime to five**. The implication uses Bézout cancellation of orders. It gives no minimality result for other exponents.
* For ordinary representatives the upper bound `p>512` can be replaced by **`p>79`**. The proof excludes every prime factor of each of the 32 values `Q(-j)`. At `p=79` the root 50 meets zero at offset 29, proving sharpness for a condition imposed on all roots independently of character information.
* `forced_tail`, `skip_stops` and `both_roots` give the extra neutral positions, the 29-site extension and the precise overlap condition. Lucas certificates and modular exponentiation prove the examples at 98,641 and 569,704,789, including all 32 offsets of the latter. These local claims leave global maxima open.

## The length-53 code

The polynomial in §9 differs from the cubic in §10. In §9, the twelve equations defining `syndrome` follow from explicit square identities over the cubic after clearing denominators. `root_syndrome` needs nonzero shifts and nonzero 3 and 5. The map has a right inverse as a function. Rank-nullity gives dimension 41. Exactly two constant words occur.

For a binary linear code containing the constants, separating every pair of coordinates already gives strength three. Indeed, take two probes distinguishing the first of three sites from each of the others. The two remaining offset vectors over the binary field are nonzero. There is a functional taking both to one, even if they coincide. An affine combination then isolates the first position. Repeating gives surjectivity on three sites. **Eight explicit probes** suffice for this code. Each pattern occurs `2^38` times. The relation on positions 22, 30, 33 and 37 precludes strength four. `finish_run` proves that either constant segment of length 52 forces its missing endpoint. The exact amplification at length 53 is 4096.

There is also a shorter calculation of each tail for the external audit. For a dual word `w`, let `s_j` be the sign given by its suffix parity starting at index `j`, with `s_53=1`. Every change of sign at `j` contributes `s_j` to the Fourier weight. Every dual word has even weight, so either initial bit gives the same contribution. Write `a₀=1`. For each `j=1,…,53` sum `a_i` over `0 ≤ i < j` with `j-i < k`, then multiply by `s_j`. Each allowed composition of the length has one last part and is counted once. Twice `a₅₃` averaged over the 4096 dual words gives the count with longest run strictly below `k`. Cumulative sums give linear time per threshold and dual word. [The replay](../scripts/audit.py) matches **all 54** rows of both archived computations and the independent model. It also recovers the complete weight distribution and the four central moments. These full tables have no kernel certificate here.

## Arithmetic and limiting laws

**Proposition 7.1.** `ClassLimit` asserts equidistribution for class functions along an ordered sequence. `Covariant` permits the individual root events to be permuted under conjugation. This avoids applying Chebotarev to a noncentral event. The union is central and its mass is a finite inclusion–exclusion sum. The factors `D,H` require actual intersection cardinalities. The separate stabilizer identity uses the pointwise index for the field degree. Establishing these data over the cyclotomic base, removing bad primes, enumerating Frobenius elements with the intended prime ordering, and the factor `1/φ(r)` for all primes are still open.

**Proposition 9.1.** The denominator is the number of marked pairs. The numerator is a sum over roots, so a prime with several rational roots can contribute more than once. An onto homomorphism has fibres of equal size. The marked quotient is identified with the concrete code in `cubic_law`. The proof only needs positive total marked mass. It avoids first proving the mean count of roots equals one. Constructing the Kummer restriction maps, identifying the marked populations and supplying the natural-density input remain arithmetic obligations.

The needed analytic result concerns natural density. The inspected [Chebotarev density development](https://github.com/CBirkbeck/chebotarev-density/tree/c64095e6cc6483b401849c7fd9182d983d3bf261) and the [matching revision](https://github.com/phulin/chebotarev-density/tree/c64095e6cc6483b401849c7fd9182d983d3bf261) have open proofs in `Density.lean` and `Main.lean` and target Dirichlet density. [The effective development](https://github.com/ToukoUrsin/chebotarev/tree/cfbcd00ecd08d679150892358bc3a334f9f21ed9) concerns a least prime. None is used as an axiom. An unconditional natural-density theorem with a number-field specialization would require a separate project beyond a few days. Retaining the class limit isolates exactly where it enters.
## A shorter norm criterion

**Theorem 10.1.** Let `π` reduce every block of exponent vectors modulo the internal relations and the common classes. Let `R` give the total class, `C` the reduction of the target and `T` the reduced sum. The square commutes. If `π` is onto and every class killed by `C` lifts from `ker π`, then `remove_common` identifies the quotient of `ker R` by its intersection with `ker π` with `ker T`. To obtain the paper's `K₀` description from the chosen arithmetic generators, one must show that a relation supported on common classes in all blocks splits into internal relations and transfers of those classes between blocks.

Identify the reduced blocks by conjugation. Write `δ` for the diagonal, `d'` for the true reduced single rank and `b'` for the rank of `Tδ`. Then

```text
rank T ≤ (n-1)d' + b' ≤ (n-1)d + b.
```

The first inequality holds because the diagonal image of the kernel of `Tδ` lies in the kernel of `T`. A lower bound of `(n-1)d+b` for the total rank forces both upper bounds to be exact when `n≥2` and forces equality of the two kernels after mapping the diagonal one. Every permutation fixes each remaining relation. **This avoids all proper-subset rank tests for this conclusion.**

| Family | Single upper bound `d` | Total lower bound | Norm upper bound `b` | Remaining dimension |
|---|---:|---:|---:|---:|
| `P₃` | 43 | 113 | 27 | 16 |
| `P₄` | 41 | 156 | 33 | 8 |

Lean proves the last two columns given the first two bounds, spanning shifts and their comparison with the signed rational norms. It proves all 53 and 52 integer square identities used for the norm upper bounds. The integer class map is additive on products of nonzero inputs, kills squares and vanishes on the specified common classes. No independent lower bound on the norm rank or discriminant input is needed.

[The external audit](../scripts/audit.py) recomputes 38 and 49 square identities in rational polynomial quotients of degrees 6 and 24, common classes, the short norm constraints, and the 384 sample rows in each family. It reproduces total ranks 121 and 159 before reduction, as well as all stated subset ranks. It also checks 96 rows for the distinct §9 cubic. The quotient arithmetic is exact. To prove the number-field result in Lean one still needs the actual normal fields and root permutations, the identifications and transfer description, and certification that the indicated finite places yield well-defined homomorphisms on the generated square classes. The script alone does not establish irreducibility, integrality at the places or the Galois action. A viable next step is a reusable checker for polynomial power bases with a proof of good specialization prime by prime. These are substantial independent developments.

**Lemma 10.2.** A kernel vector with a zero component vanishes. Hence projection onto any one component is injective on the relation space. Complete each projected basis by a complement and extend the induced functional. This proves necessity and sufficiency of the `e` equations over any field. For the last binary block each prescribed initial segment of the dual basis has exactly `2^(d-e)` completions by an explicit equivalence.

The source's full atlas census, classification and empirical sections, other examples, appendix parameters, timings and claims of historical priority have no general Lean verification in this repository. A complete census replay was outside this certificate audit. These boundaries prevent a claim that the full article is ready for resubmission.
