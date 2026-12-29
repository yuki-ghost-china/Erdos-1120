# Erdos-1120
Erdos Problem 1120: Escape from polynomial lemniscates. A proposed power lower bound, Lean-verified explicit detours, and reproducible numerical certificates. Produced with ChatGPT.

# Escape from Polynomial Lemniscates — Erdős Problem 1120

This repository contains a research draft and a Lean 4 / Mathlib formalization project on **Erdős Problem 1120** (escape lengths from polynomial lemniscates):

- **Theorem B (unconditional Lean proof).** For every integer $n \ge 6$, the restricted worst-case escape length $S_{\mathbb T}(n)$ exceeds $1$ by a uniform positive additive gap. The proof supplies explicit monic witnesses with all roots on the unit circle and a single common legal polygonal route.
- **Theorem A (conditional formal reduction with explicit hypotheses).** The deduction of a power lower bound $\gg n^{94063/573126}$ (with exponent $> 0.16412$) for all sufficiently large $n$, starting from integral, quadrature, and analytic-geometric inputs, is proved in Lean. Those inputs are **not** fully formalized here, so this must not be read as an unconditional machine proof of Theorem A.

> **Scope and caveats.** The paper [`1120.pdf`](1120.pdf) is marked *Research draft / For review*. Its written analytic argument and companion interval arithmetic for Theorem A remain a draft under review. Theorem B has a completely separate, unconditional Lean proof that does not rely on any analytic or numerical hypothesis of Theorem A and does not require running Python.

## Contents

- [Problem Statement and Notation](#problem-statement-and-notation)
- [Main Results](#main-results)
- [Repository Layout](#repository-layout)
- [Reproducing the Lean Verification](#reproducing-the-lean-verification)
- [Remaining Inputs for Theorem A](#remaining-inputs-for-theorem-a)
- [Optional Independent Python Checks](#optional-independent-python-checks)
- [Attribution and References](#attribution-and-references)
- [License Note](#license-note)

## Problem Statement and Notation

Let $f$ be a monic complex polynomial of degree $n$. Define:

- $L(f)$: the infimum of the one-dimensional Hausdorff measures $\mathcal{H}^1(\mathrm{range}(\gamma))$ of images of continuous paths $\gamma$ from $0$ to a point on the unit circle $\mathbb T$ lying inside the lemniscate domain $\{z \in \mathbb C : |f(z)| \le 1\}$;
- $S(n)$: the supremum of $L(f)$ over monic polynomials $f$ of degree $n$ whose roots all lie in the closed unit disk $\overline{\mathbb D}$;
- $S_{\mathbb T}(n)$: the same supremum with all roots required to lie on the unit circle $\mathbb T$ itself.

The corresponding definitions in Lean (see `1120-lean/Escape/Paths.lean`) are:

| Mathematical object | Lean identifier | Definition in this project |
|---|---|---|
| $\mathcal H^1(s)$ | `length s` | `μH[1] s`, valued in `ℝ≥0∞` |
| $L(f)$ | `L f` | `iInf` over unit-modulus `w`, `γ : Path 0 w`, and the legality condition `‖f.eval z‖ ≤ 1` on `range γ` |
| $S(n)$ | `W n` | `iSup` over `f.Monic`, `f.natDegree = n`, and `f.rootSet ℂ ⊆ closedBall 0 1` |
| $S_{\mathbb T}(n)$ | `Wcircle n` | `iSup` with `f.rootSet ℂ ⊆ sphere 0 1` |

Using $\mathcal H^1$ of the image rather than the arc length of a parametrization matches the worst-case convention in [Formal Conjectures 1120](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1120.lean). For every $n$, the project proves the unconditional inequality `circle_le : Wcircle n ≤ W n` as well as the trivial lower bound $1 \le L(f)$ (`one_le_L`) and $1 \le S_{\mathbb T}(n)$ (`one_le_circle`) in positive degree.

For background on the problem, see [Erdős Problem 1120](https://www.erdosproblems.com/1120) and Hayman–Lingham, *Research Problems in Function Theory*, Problem 4.22. The exact optimal growth rate remains open in general.

## Main Results

### Theorem B: Explicit Detours and Uniform Lower Bounds (Unconditional)

The entry points are in `Escape/Uniform.lean` and `Escape/Witness.lean`; exact theorem types and axiom dependencies are recorded in [`1120-lean/audit/axioms.txt`](1120-lean/audit/axioms.txt).

1. **Uniform lower bounds**
   - `Escape.Detour.uniform_gap` (for `Wcircle`) and `Escape.Detour.erdos1120_detour` (for `W`): for every integer $n \ge 6$,
     $$S_{\mathbb T}(n) \ge 1 + \frac{9}{1280000} = 1.00000703125, \qquad S(n) \ge 1.00000703125.$$
   - `Escape.Detour.strong_gap` (for `Wcircle`) and `Escape.Detour.erdos1120_strong` (for `W`): for $n = 7$ or $n \ge 9$ (that is, all integers $n \ge 7$ except $n = 8$),
     $$S_{\mathbb T}(n) \ge 1 + \frac{81}{4000000} = 1.00002025, \qquad S(n) \ge 1.00002025.$$

2. **Explicit witnesses with two-sided estimates** (`Escape.Detour.explicit_witness`)

   For every integer $n \ge 6$, there exists a monic polynomial $f$ of exact degree $n$ with all roots on the unit circle such that a fixed common two-segment polygonal path `route` (whose terminal point `outlet` has norm $1$ and is independent of $f$ and $n$) lies entirely in $\{|f| \le 1\}$, and

   $$1 + \mathrm{excess}(n) \le L(f) \le \frac{1001}{1000} = 1.001$$

   where the piecewise constant `excess n` is given by:

   | $n$ | $6$ | $8$ | $9$ | all other $n \ge 7$ |
   |---|---|---|---|---|
   | `excess n` | $11/1562500 = 7.04\times 10^{-6}$ | $9/1280000 = 7.03125\times 10^{-6}$ | $111/5000000 = 2.22\times 10^{-5}$ | $81/4000000 = 2.025\times 10^{-5}$ |

   **Quantifier warning.** The upper bound $1.001$ applies only to $L(f)$ for the individual constructed witnesses — i.e., particular elements in the suprema. It is **not** an upper bound on $S(n)$ or $S_{\mathbb T}(n)$, and it does not determine the exact worst-case value in general.

3. **Proof architecture and coverage of all degrees**
   - `Detour.lean`: a three-radius detour test. It splits a connected image into inner and outer portions, projects chords, and applies a radial distance bound. It handles self-intersecting images or paths leaving the unit disk, assuming neither existence nor regularity of a shortest path.
   - `Blocks.lean` and `Data.lean`: monic linear and conjugate-quadratic factor blocks, unit-circle root conditions, algebraic identities, and ten exact tuples.
   - `Check6.lean` … `Check16.lean` (excluding `14`): $10$ degree certificates with $3$ forbidden-arc conditions each, giving $30$ interval polynomial inequalities verified inside Lean by `ring` and positivity arguments.
   - `Uniform.lean`: base cases covering degrees $6, \dots, 16$ (with $n = 14$ obtained as $7 + 7$ from two copies of the degree-$7$ block), followed by strong induction via multiplication by a fixed degree-$7$ factor to cover every $n \ge 6$.
   - `Route.lean` and `Path6.lean` … `Path16.lean` (again excluding `14`, since degree $14$ follows from `route7.mul route7`): the common two-segment path, $20$ Bernstein-basis interval inequalities per block, and the path-length upper estimate $1001/1000$.

### Theorem A: Asymptotic Power Lower Bound (Conditional Formal Reduction)

The paper states Theorem A as follows: there are absolute constants $c > 0$ and $n_0$ such that for every integer $n \ge n_0$,

$$S(n) \ge S_{\mathbb T}(n) \ge c\left(\frac{n}{\log n}\right)^{94063/573126} \gg n^{0.16412},$$

where the exponent satisfies

$$\frac{94063}{573126} = 0.1641227234\ldots > \frac{16412}{100000} = 0.16412.$$

The construction parameters correspond to a mean logarithmic stretch lower bound $G > 0.94063$ (the Arb interval computation in the draft gives $> 0.9406300938$) and a mean normalized energy upper bound $E < 5.73126$ (interval upper bound $5.731258986$). The Lean reduction keeps $10^{-8}$ slack in both means; the six outward-rounded band caps (rounded up to multiples of $10^{-9}$) sum to at most $5.731258989$ before the quadrature factor.

In `Escape/Theorem.lean`, given a `Tower` structure and the integral/quadrature hypotheses, `Escape.from_integrals` proves `RateClaim`:

```lean
def RateClaim : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (c * rate n) ≤ Wcircle n ∧ Wcircle n ≤ W n
```

Here `rate n = ((n : ℝ) / log n) ^ exponent` and `exponent = 94063 / 573126`. The corollaries of `RateClaim` and their exact extra hypotheses are:

| Theorem | Conclusion (for all sufficiently large $n$ unless noted) | Additional hypotheses beyond `RateClaim` |
|---|---|---|
| `Escape.from_integrals` | `RateClaim` | Integral lower bound, integrability conditions, two `ExactRule` quadrature equalities, `BandCaps` and band-split equality, and a `Tower` instance (all passed as arguments) |
| `RateClaim.power` | $n^a \le S_{\mathbb T}(n)$ for every fixed $a < 94063/573126$ | None |
| `RateClaim.decimal` | $n^{0.16412} \le S(n)$ | None |
| `RateClaim.diverges` | $S(n) \to +\infty$, stated as `Tendsto W atTop (𝓝 ⊤)` in `ℝ≥0∞` | None |
| `RateClaim.eventual_slope` | $a \le \frac{\log S(n)}{\log n}$ eventually for every $a < 94063/573126$ | `hf : ∀ᶠ n, W n ≠ ⊤` (eventual finiteness) |
| `RateClaim.liminf` | $\liminf_{n\to\infty} \frac{\log S(n)}{\log n} \ge 94063/573126$, stated via `Filter.liminf (slope) atTop` | `hf` (eventual finiteness) and `hA : ∃ᶠ n, slope n ≤ A` (a frequently valid upper slope bound, for some $A$) |

In place of a continuous Fubini argument and independence assumptions between the three tests, the formalization uses a deterministic grid of spacing $30^{-k}$ (exceeding four times the analytic half-width) and selects one phase vector working on at least half of that grid. In place of ordering first crossings and using first exit times, it uses disjoint open balls (with length paid for by projection under a distance function) together with closed-set barrier and cover arguments.

## Repository Layout

```text
.
├── README.md                     # This file (repository overview)
├── 1120.pdf                      # Research draft 1.1 (16 pages, 2026-12-29, for review)
└── 1120-lean/                    # Lean 4 + Mathlib project root (location of lakefile.toml)
    ├── README.md                 # Module-by-module English guide with brief Chinese notes
    ├── lakefile.toml             # Pins the Mathlib revision
    ├── lean-toolchain            # leanprover/lean4:v4.34.1
    ├── lake-manifest.json        # Locked dependency manifest
    ├── Escape.lean               # Library root (imports Theorem and Witness)
    ├── Audit.lean                # #check and #print axioms audit script
    ├── SHA256SUMS                # SHA-256 manifest for 51 project files
    ├── audit/                    # Recorded outputs from the author's runs
    │   ├── axioms.txt            # Theorem types and axiom dependencies
    │   ├── build.txt             # lake build log (2848 jobs succeeded)
    │   ├── kernel.txt            # leanchecker --fresh -v Escape exited with code 0
    │   └── versions.txt          # Recorded toolchain: Lean 4.34.1 (x86_64-w64-windows-gnu)
    ├── extras/
    │   ├── check_detours.py      # Optional exact-rational certificate checker
    │   └── generate_detours.py   # Optional generator for Check*.lean identities
    └── Escape/                   # All formalized sources (about 3,900 lines)
        ├── Detour.lean, Blocks.lean, Data.lean, Uniform.lean, Witness.lean   # Theorem B core
        ├── Check6.lean … Check16.lean (no 14)                              # Forbidden-arc certificates
        ├── Route.lean, Path6.lean … Path16.lean (no 14)                    # Common legal route
        ├── Rate.lean, Quadrature.lean, Stretch.lean, Moments.lean, Selection.lean
        ├── Paths.lean, Packing.lean, Grid.lean, Crossings.lean, Completion.lean
        ├── Barrier.lean, Transfer.lean                                    # Barrier and transfer to W
        └── Theorem.lean                                                   # Conditional reduction for Theorem A
```

A source scan finds no `sorry`, `admit`, or custom `axiom` declarations. The audit script reports only the three standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` for the checked theorems. Note that `#print axioms` on `from_integrals` verifies that its proof introduces no extra axioms under its stated parameters; it does not discharge those hypotheses.

## Reproducing the Lean Verification

### Requirements

- Install Lean via [elan](https://leanprover-community.github.io/elan/). Entering `1120-lean/` automatically selects `leanprover/lean4:v4.34.1` through `lean-toolchain`.
- Network access and free disk space for Mathlib are required on first setup (to fetch dependencies and prebuilt caches).
- Python is **not** needed to compile the project or run the kernel checks.

### Commands

Run the following from inside `1120-lean/`:

```bash
lake exe cache get
lake build Escape
lake env lean Audit.lean
lake env leanchecker --fresh -v Escape
```

The first three commands download Mathlib's prebuilt cache, compile the `Escape` library, and print the audited theorem types and axiom dependencies. The final command, `leanchecker --fresh -v Escape`, replays the full import closure (including Mathlib) through Lean's independent kernel checker and takes substantially longer than a normal build. The recorded run in `audit/kernel.txt` exited with code `0`.

### Checking `SHA256SUMS` (and Windows Line Endings)

All 51 hashes in `SHA256SUMS` match the original git blobs (with LF line endings). On Windows, a default checkout with `git config core.autocrlf=true` converts working-tree text files to CRLF, which causes two issues:

1. GNU `sha256sum -c SHA256SUMS` sees `\r` at the end of each filename and reports `No such file or directory`.
2. Hashing the working-tree files directly also mismatches because their bytes now contain CRLF line endings.

The following Python one-liner checks hashes directly against the git blobs, so it is unaffected by working-tree line-ending conversion:

```bash
# Run inside 1120-lean/; requires only Python's standard library and git
python -c "import hashlib,subprocess; lines=open('SHA256SUMS',encoding='utf-8').read().splitlines(); bad=[r for h,r in (l.split(None,1) for l in lines) if hashlib.sha256(subprocess.check_output(['git','show',f'HEAD:1120-lean/{r.lstrip(\"*\")}'])).hexdigest()!=h]; print(f'{len(lines)-len(bad)}/{len(lines)} OK', bad)"
```

Expected output: `51/51 OK []`.

If you prefer to run `sha256sum -c SHA256SUMS` directly on working-tree files, clone with line-ending conversion disabled:

```bash
git -c core.autocrlf=false clone https://github.com/yuki-ghost-china/erdos-1120-escape.git
```

(On platforms where CRLF is not injected into `SHA256SUMS`, GNU `sha256sum -c` then works directly.)

## Remaining Inputs for Theorem A

Inspecting the full type of `Escape.from_integrals` in `audit/axioms.txt` shows that the following inputs are currently accepted as explicit hypotheses rather than proved inside Lean:

1. **Numerical and integral inputs.** The lower bound $\int \mathrm{logPoly}(v)\ d\rho \ge 94063009/10^8 = 0.94063009$, the almost-everywhere bounds $4 \le v(z) \le 8$, integrability of $\log(v)/2$ and `logPoly(v)`, the angular (order `145`) and transverse (order `22`) exact quadrature rules `ExactRule`, the six band caps `BandCaps` (rounded outward from the companion Arb computation), and the six-band decomposition equality. Lean does not evaluate the large coefficient tables itself.
2. **Analytic construction of a `Tower` instance.** The phase spaces and maps `rows` (including the `Row` correlation and moment bounds), `Shape` (weak quasisymmetry comparison, local derivative bounds, Koebe-type estimates, winding numbers on both sides, and localization near the segment), and `Frame` (the conformal rectangle, short connector, sample nodes and their product bound, and wall data). No inhabitant of `Tower` for this deformation is constructed or postulated in the project.
3. **Extra assumptions for the real-valued `liminf` only.** Eventual finiteness of $W(n)$ (`hf`) and a frequently valid upper slope bound (`hA`, e.g. from the linear upper bound discussed in the paper). The `power`, `decimal`, and `diverges` corollaries require neither.

In addition, the coefficient grid file `proof.json` and the alternative Jensen-formula cross-check script `crosscheck.py` mentioned in Section 15 of the paper are **not currently included in this repository**. The only Python scripts present are the two Theorem B utilities under `1120-lean/extras/`.

## Optional Independent Python Checks

For Theorem B, run from `1120-lean/` (Python ≥ 3.10, standard library only; assertions must remain enabled, so do not pass `-O`):

```bash
python extras/check_detours.py
```

This independently verifies the rational margins of the three-radius forbidden-arc certificates using exact integer and `fractions.Fraction` arithmetic over subdivided intervals. Running `python extras/generate_detours.py` regenerates the polynomial identities in `Escape/Check*.lean` from the same certificates. **The generator overwrites those `.lean` files**, but Lean compilation and kernel checking only trust the generated `.lean` proofs (`ring` and positivity), never the Python execution itself.

## Attribution and References

- **Formulation of $W$.** The one-dimensional Hausdorff-measure convention for $W$ follows [Google DeepMind Formal Conjectures: Erdős Problem 1120](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1120.lean). The Lean project is self-contained apart from Mathlib and does not import the conjectural declarations from `formal-conjectures`.
- **Geometric and detour methods.** The random-phase, quasiconformal-map, and winding-number methods, the barrier construction, and the common forbidden-arc method adapt J. Soriano with OpenAI Codex, Notes II, III, and VI ([commit `9a3864f`](https://github.com/juankysoriano/erdos-1120-escape/tree/9a3864fd58c3b3966efacfc98f66181d7e6cba3a/paper), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)):
  - Relative to Note III, Section 2 (basis of Theorem B), the polynomial blocks and interval tests are changed, degree progression proceeds by steps of $7$, and a common two-segment path is used.
  - Relative to Notes II and VI (basis of Theorem A), the base arc, trial angle, and parameters are modified: each frequency band is split into $112$ bins on a segment, angle coefficients may depend on neighboring phases, and matching interfaces yields a twelve-harmonic trial. Reflection is also discussed there (with reference in the draft to Plasma AI, L282).
- **Quasiconformal background.** Standard tools on plane quasisymmetry, reflection, and Sobolev change of variables follow K. Astala, T. Iwaniec, and G. Martin, *Elliptic Partial Differential Equations and Quasiconformal Mappings in the Plane* (2009).
- **Author's note.** As stated in the paper draft, the analytic argument of Theorem A is a research draft for review and no claim of priority is made.
