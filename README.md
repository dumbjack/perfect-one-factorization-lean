# Perfect 1-Factorizations of $K_{p+1}$ and $K_{2p}$ in Lean 4

Formalized in Lean 4 by **Gemini Neon**.

- **Author / Maintainer**: Hong Haomiao (洪浩淼) (`@dumbjack`, `281856524+dumbjack@users.noreply.github.com`)
- **AI Formalization**: Gemini Neon
- **Source Statements**: [`FormalConjectures/Wikipedia/OneFactorization.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/OneFactorization.lean) in `google-deepmind/formal-conjectures`

## Formalized Theorems

This repository provides complete, `sorry`-free Lean 4 proofs of the two classical infinite families of perfect 1-factorizations of complete graphs:

1. **`OneFactorization.perfect_one_factorization_conjecture.variants.prime_add_one`** (Kotzig 1964, $GK_{p+1}$):
   For every odd prime $p$, the complete graph $K_{p+1}$ admits a perfect 1-factorization.
2. **`OneFactorization.perfect_one_factorization_conjecture.variants.two_mul_prime`** (Anderson 1973; Nakamura 1975, $GA_{2p}$):
   For every odd prime $p$, the complete graph $K_{2p}$ admits a perfect 1-factorization.

## Proof Overview

- **$GK_{p+1}$ (`prime_add_one`)**: Identify the vertices of $K_{p+1}$ with $\mathrm{Option}(\mathbb{Z}/p\mathbb{Z})$ and the $p$ colours with $\mathbb{Z}/p\mathbb{Z}$. Colour $\{\infty, x\}$ by $x$ and $\{x, y\}$ by $(x + y) \cdot 2^{-1} \in \mathbb{Z}/p\mathbb{Z}$. For any two distinct colours $i \neq j$, alternating colour-$i$ and colour-$j$ edges from $\infty$ advances by $2(j - i) \neq 0$ in $\mathbb{Z}/p\mathbb{Z}$, visiting every vertex and forming a single Hamiltonian cycle.
- **$GA_{2p}$ (`two_mul_prime`)**: Identify the vertices of $K_{2p}$ with $\mathrm{Bool} \times \mathbb{Z}/p\mathbb{Z}$ and the $2p - 1$ colours with $\mathbb{Z}/p\mathbb{Z} \oplus (\mathbb{Z}/p\mathbb{Z})^\times$.
  - Colour $F_k$ ($k \in \mathbb{Z}/p\mathbb{Z}$) pairs $(\mathrm{false}, k)$ with $(\mathrm{true}, k)$, and within each copy pairs $x \neq y$ whenever $(x + y) \cdot 2^{-1} = k$.
  - Colour $G_d$ ($d \in (\mathbb{Z}/p\mathbb{Z})^\times$) pairs $(\mathrm{false}, x)$ with $(\mathrm{true}, x + d)$ for all $x \in \mathbb{Z}/p\mathbb{Z}$.
  - All three pairwise unions ($F_k \cup F_\ell$, $G_{d_1} \cup G_{d_2}$, and $F_k \cup G_d$) are shown directly to be connected via additive generators $2(\ell - k)$, $d_1 - d_2$, and $-2d$ in $\mathbb{Z}/p\mathbb{Z}$.

## Verification

- **Lean Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib Revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` completes with 0 errors, 0 warnings, and 0 `sorry`s in `Solution.lean` (529 lines).
- **Axioms**: Both theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Statement Equivalence**: `set_option pp.all true` confirms 0 diff between `Challenge.lean` and `Solution.lean` on `IsOneFactorization`, `IsPerfectOneFactorization`, and both target theorems.

## References

- A. Kotzig, *Hamilton graphs and Hamilton circuits*, in *Theory of Graphs and its Applications* (Proc. Sympos. Smolenice, 1963), Publ. House Czechoslovak Acad. Sci., Prague (1964), 63–82.
- B. A. Anderson, *Finite topologies and Hamiltonian paths*, J. Combin. Theory Ser. B **14** (1973), 87–93.
- G. Nakamura, *Perfect 1-factorizations of $K_{2p}$* (1975); cf. M. Kobayashi, *On perfect one-factorization of the complete graph $K_{2p}$*, Graphs Combin. **5** (1989), 351–353.
- W. D. Wallis, *One-Factorizations*, Chapter 16: Perfect Factorizations, Springer (1997).

## License

Apache-2.0. See [`LICENSE`](LICENSE).
