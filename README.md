# Effective Finite Structural Classification

NIGHTFALL Research — Devin J. Wright.

This is the standalone registry preparation of the frozen EFSC development.
It retains every one of the 45 source modules and vendors the complete,
exact 603-module import closure of the three external arithmetic dependencies
at the original immutable ABC source pin. See the provenance manifests and
`scripts/verify-provenance.py` for reversible, byte-level original-source checks.

## Mathematical result

For a number field presented by a rational power basis with an integral monic
relation, and any finite tuple of multivariate polynomials, the powering map
has either a collision for every positive exponent, or, beyond a concrete
computed cutoff, is injective precisely for exponents coprime to the number
field's torsion order. The cutoff is explicitly defined by ordinary natural
number arithmetic. It is the exact original cutoff: the pinned external
growth-scale function has value (2^{2^{(s+1)s}}) at level (s). The
threshold uses the monic relation, degree, number of terms, discriminant
majorant, and rational power-basis coefficient heights.

The second statement covers arbitrary polynomial inputs with a finite family
of explicit Laurent charts on each coordinate support. Above the explicit
cutoff, membership in the polynomial powered zero locus is precisely chart
membership. The chart union is exactly the rational split torsion coset
locus contained in the unpowered affine variety. It also includes eventual
periodicity, a support-preserving finite alphabet, powered Zariski closure
and the collision dichotomy. All geometric definitions are spelled out in
the independent Mathlib-only Challenge.

The finite family is quantified existentially in the registry statement,
with the actual executable catalogue as witness in the Solution. This
does **not** claim that Comparator compares the catalogue algorithm's
identity or termination implementation directly. The original executable
producer, exactness theorems and combined theorem remain in the substantive
proof source. The wrapper replaces the external growth-scale symbol by its
proved explicit value and replaces the computed root count by the proved
number-field torsion order, without weakening the stated cutoff.

## Provenance and verification

* Original source archive:
  https://github.com/d3lefts/d3lefts/tree/main/research/nightfall/efsc-source-20261220/effective-finite-structural-classification/certification
  (original frozen source commit 40045c3e6acd1e98e42f5d22d1fd866ee3ee4382).
* Historical successful build:
  https://github.com/d3lefts/d3lefts/actions/runs/50566997026/job/156030041283
  The historical final theorem and all audited endpoints use only
  propext, Classical.choice, Quot.sound; the false constant-equation
  negative control was rejected. The historical job log excerpt is included.
* External arithmetic proof:
  https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
  (Apache-2.0; original copyright and attribution files retained).
  Its effective power-sum/Witt-vanishing arithmetic is a substantive
  dependency. No claim to independently prove that entire arithmetic theory is made.
* Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

The earlier ABC sources were in Lean's legacy non-module format. Lean 4.36.0
does not permit a new-style module to import a legacy non-module. Therefore
this preparation includes the exact minimal transitive source closure and
converts imports and declarations to the new module system, via a reproducible
mechanical transformation (including original Lake options and five local
search helpers' visibility). Original Git blob identity is independently
recoverable for all 648 archived proof files. Additional target-port repairs in seven ABC modules make the same mathematical
arguments explicit under Lean 4.36.0 visibility and elaboration rules.
Every repair is recorded reversibly in the provenance ledger. No original
EFSC proof source was changed.

**Status:** The historical replay passed. On Lean 4.36.0 and the exact pinned
Mathlib, the complete local Solution and Challenge dependency build passed
(19,547 Lake jobs), with the frozen flagship and both publication endpoints
depending only on propext, Classical.choice and Quot.sound. The original
648 proof source Git blob identities are still recovered exactly. This is
local evidence, not an official Palomar certificate; official Comparator
and registry preflight must pass before intake. The pinned reusable workflow is manually triggered
and does not register or submit anything. The registration site is
https://submit.palomar-registry.org/.

This formalization is not a proof of RH, abc, Vojta or Langlands; it
uses the pinned verified arithmetic machinery to prove EFSC. No optimality
or global originality of its constants is asserted.

The Lean/source package is Apache-2.0 by author approval. This does not
change the publication rights of the separate written manuscript.
