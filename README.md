# Contribution-preserving renormalization of scalar fields: distribution extensions and relative corrections

Royce Nathan Wells — original Law of Displacement Distributions (28 November 2026), applied to four-dimensional massive Euclidean scalar theory and the finite labeled non-loop graph kernel construction developed through V20 (24–25 December 2026).

## Research question and mathematical results

Can a scalar renormalization prescription preserve each labeled contribution and its orientation while producing a well-defined distribution? We study a concrete position-space prescription, based on finite vertex labels and a hierarchy of threshold-connected collision components. It retains the labeled graph, the ordered Taylor stages, the individual subtraction monomials, and the scale history. This is not a claim that the field equations or physical renormalization conditions follow from normalized contribution shares alone.

Write \(K_G(X)\) for the finite product of the specified scalar heat-kernel propagators, with the supplied mass and ordered spatial derivatives on each labeled non-loop edge. At spatial dimension \(D=4\), the ordinary power counting for undifferentiated quartic graphs is \(4-E\) with \(E\) external legs. The statement below uses the actual componentwise gain computed from the graph, rather than assuming convergence from this superficial degree.

For an admissible scale ratio \(q\in(0,1)\), the finite-vertex collision hierarchy is sampled at powers of \(r=q^n\), with \(n>0\) vertices. Measurable physical charts have labels \(a=(p,b)\), parent and birth-depth lists. The original Taylor operators in each chart are applied in their retained order; the input compact smooth test function \(f\) is split into corrected test and Taylor cut. The chart integrals use the original graph kernel. The original proof controls all chart terms, not a finite-depth sample.

The submitted comparator checks the following four principal results, plus two supporting declarations used to define the physical maps and tests:

1. **Bounded-region extension — `forest_renormalized_bounded_ball`.** For any finite labeled non-loop graph, masses and derivative lists as specified in the declaration, admissible \(q\), positive vertex count and radius \(L\), and the stated positive enclosing cutoff \(A\ge\max(L,n/q^n)\), there exists a continuous distribution on the open configuration ball. It evaluates every compact smooth test as the sum of corrected chart integrals and agrees with the unextended kernel integral on tests supported off all collision diagonals. It is a graphwise position-space extension, not a full interacting-field existence theorem.
2. **Concrete obstruction to a product prescription — `spectator_counterexample_exists`.** A four-dimensional graph with an isolated vertex and two parallel undifferentiated massless edges between two other vertices admits actual combined prescriptions at phase ratios \(1/4\) and \(1/2\). On the fixed pair of compact smooth product tests specified in the statement, no fixed pair of independent distributions can factorize both combined prescriptions: at least one combined factorization defect is nonzero. The obstruction comes from a fine-grid pair collision omitted by the coarser ambient threshold cluster grid. This concerns the precise prescription here, not all renormalization schemes.
3. **Relative correction — `pe_actual_response_integral`.** For the explicit hypotheses of the statement (finite non-loop graph, two admissible phase ratios, positive vertex count, cutoff bounds, compact smooth test supported in the specified enclosing region), let \(T_q,T_{q'}\) satisfy their respective chart prescriptions. For the actual chart Taylor cuts \(C_q,C_{q'}\), the function \(R(X)=K_G(X)(C_{q'}(X)-C_q(X))\), with the original common chart-union convention, is integrable. The theorem proves
   \[
   T_q(f)-T_{q'}(f)=\int R(X)\,dX.
   \]
   The signed relative response is obtained from the independently specified cuts. No assumption that the two prescriptions coincide is introduced. It does not prove an absolute normalization or automatically restore interacting-graph factorization.
4. **Lossless finite ledger — `pe_ledger_reconstruct`.** For finitely many signed real entries, retain the gross absolute sum and each signed share. Their product reconstructs every indexed entry in the stated finite set, including the zero gross case. The gross, labels and signed shares are retained and are distinct from the net directed sum. This elementary accounting lemma documents the contribution representation, rather than being offered as a novel result on its own.

The two supporting declarations selected for Comparator, `phase_coordinate_bijective` and `phase_compact_vertex_bound`, respectively establish the parent-coordinate linear bijection under the specified admissible parent order and a uniform finite coordinate bound on a compact set. These are used in the definitions of the coordinate equivalence and the compact product test. The fixed definitions (checked through theorem dependency closures) identify the chart prescription, chart integral, factorization defect, graph response and ledger share. The Challenge is dependency-pruned from the original V20 Challenge; the full V20 Solution declarations are retained in FieldCore and ProofLibrary under the Internal namespace. Solution independently presents the exact Challenge statements and definitions, proving the six statements from the original kernel-checked proof library.

## Relationship to prior work

The existence of renormalized distribution extensions, finite Taylor subtractions, overlap resolution, local ambiguities and familiar quartic power counting are established mathematical ideas. In particular:

- R. Brunetti and K. Fredenhagen, *Microlocal Analysis and Interacting Quantum Field Theories: Renormalization on Physical Backgrounds*, arXiv:math-ph/9903028.
- S. Pottel, *A BPHZ Theorem in Configuration Space*, arXiv:1706.06762.
- A. Connes and D. Kreimer, *Renormalization in Quantum Field Theory and the Riemann–Hilbert Problem I*, arXiv:hep-th/9912092 (graph/Hopf-algebra structure).
- Royce Nathan Wells, *All-order local extension of massive scalar field contributions with retained phase histories*, V4, 24 December 2026; private research derivation underpinning the V20 formalization.

The potential research interest here is the explicit threshold-cluster chart construction, its formally checked continuous extension, a concrete obstruction to universal cancellation for that prescription, and the relative correction that retains its discrepancy. We do not claim priority for the general use of position-space extension, Taylor subtraction, scale families, graph bookkeeping or relative renormalization. No independent human peer review or literature-priority finding is claimed.

## Formal verification and limitations

The archived V20 code passed Lean CI at commit b3ac3263408c1f762ec09bcd2e94842ca2acdfa5, with 834 declarations and the standard three axioms. This release uses those original proofs and a reduced Challenge; the repackaged source passed the Lean build, all eleven selected axiom audits, and the pinned native Comparator statement/dependency and axiom checks in [candidate run 51911275472](https://github.com/aixguru/contribution-preserving-renormalization/actions/runs/51911275472). The GitHub runner's sandbox denied the loopback setup for the separate exported kernel step; the official Palomar preflight remains required. The private bridge lemmas establish equivalence of the independently repeated definitions without weakening or replacing any of the six claims. The Challenge contains deliberate proof holes; the Solution has no admitted proofs. Proof development was directed by Royce Nathan Wells with OpenAI ChatGPT assistance. See formalization.yaml.

This is a bounded, graphwise, scalar Euclidean result. It does not prove nonperturbative existence, general interacting-subgraph sewing, unrestricted cutoff or phase-ratio independence, general Lorentzian dynamics, gauge symmetries, or the convergence of the perturbation series. Raw individually divergent terms are not asserted to have finite integrals. The later V21–V25 work on clocks and physical propagation is outside this snapshot.

## Licence

Copyright 2026 Royce Nathan Wells. This released snapshot is licensed under **Creative Commons Attribution-NonCommercial 4.0 International (CC BY-NC 4.0)**; see LICENSE. Imported Mathlib and Lean dependencies retain their separate licenses.
