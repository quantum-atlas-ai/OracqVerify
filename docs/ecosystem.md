# Ecosystem &amp; Strategic Direction

OracqVerify is the Lean&nbsp;4 verification layer of a three-part open stack—[**Qatlib**](https://github.com/quantum-atlas-ai/qatlib), [**OracQ**](https://iai-ustc-quantum.github.io/oracq/), and **OracqVerify**—designed to make fault-tolerant quantum software modular, reproducible, and machine-checked from mathematical specification down to executable circuits.

## How the Three Layers Interlock

| Layer | Project | Role in the Proof-Carrying Pipeline |
| --- | --- | --- |
| **Mathematical Theory** | [Qatlib ↗](https://github.com/quantum-atlas-ai/qatlib) | Proves abstract quantum algorithm theorems in Lean&nbsp;4 and defines typed static circuit syntax with audited kernel dependencies. |
| **Open IR &amp; Scientific Workbench** | [OracQ ↗](https://iai-ustc-quantum.github.io/oracq/) | Compiles Python scientific algorithms to persistent open RIR, manages typed QRAM and reversible arithmetic, runs realization comparisons, and estimates logical resources without flattening loops. |
| **Zero-Trust Proof Kernel** | **OracqVerify** (this site) | Decodes open and bound RIR programs independently of their producer, checks structural linking and concrete implementation contracts in Lean&nbsp;4, and exports 112 static Qatlib circuit families. |

## Why Zero-Trust Verification Matters Now

Fault-tolerant quantum compilation is entering an era where human experts, heuristic optimizers, and LLM-driven program search compete to shave qubits and Toffoli gates across coupled arithmetic and lookup stages. Automated search routinely uncovers impressive circuit savings—while also introducing subtle defects such as dropped global phases under coherent control, uncleaned private ancillas, swapped register slices, or rare arithmetic overflows.

OracqVerify enforces a clean architectural separation:

- **Producers are untrusted.** Whether a candidate oracle binding or optimization comes from OracQ's Python builder, an external library, or an automated AI search loop, it sits strictly outside the trusted computing base (TCB).
- **The verifier is deterministic and compositional.** Checking operates on structured module graphs and explicit contracts rather than exponentially flattening circuits, transferring caller theorems without re-proving the outer algorithm.
- **Evidence tiers remain explicit.** Structural promises, empirical/sampled witnesses, and Lean kernel proofs are never conflated.

<div class="ov-evidence-grid" markdown>
<div class="ov-tier" markdown>
<span class="ov-tier-badge t1">Tier 1 &middot; Caller-Declared</span>

### Structural Promises

Typed signatures, block-encoding scale α, and control/adjoint capabilities enforced during RIR validation and binding.

</div>
<div class="ov-tier" markdown>
<span class="ov-tier-badge t2">Tier 2 &middot; Numerically Witnessed</span>

### Reference &amp; Sampled Checks

Instance-scoped OracQ reference simulations, 224 catalogue regressions, or fast trajectory pre-screening during optimization search.

</div>
<div class="ov-tier" markdown>
<span class="ov-tier-badge t3">Tier 3 &middot; Lean-Certified</span>

### Kernel-Audited Proofs

`oracq-verify` linking, generation, and concrete contract theorems checked in Lean&nbsp;4 with audited axiom dependencies.

</div>
</div>

## Shipped Public Scope vs. Strategic Roadmap

To maintain strict scientific transparency, we separate what is **verified in this public repository today** from **planned future milestones** shared across the ecosystem.

### Shipped in Public OracqVerify Today

- **Scoped &amp; expanded late-binding verification**: `check-link` and `check-scoped-link` validating ordered wire views, coherent `Control`, `Adjoint`, lexical QRAM bank forwarding, and clean private workspace contracts.
- **Quantitative &amp; projected contracts**: Operator-norm error propagation for approximate phase slots (`check-approx-phase`) and weighted block replacement for linked LCHS bindings (`check-lchs-link`, `check-lchs-wide`).
- **Theorem-backed generators &amp; concrete certificates**: Width-parameterized Deutsch–Jozsa, two-bit and wide Grover (gate and QRAM bindings), sparse block replacement, and amplitude amplification.
- **112 static Qatlib algorithm families**: Executable `algorithm-circuits` generator covering nine domains, validated at 224 instances against OracQ ([Verification results](results.md)).

### Planned Joint Ecosystem Milestones

The complete multi-horizon development plan lives on the [**OracQ Strategic Roadmap ↗**](https://iai-ustc-quantum.github.io/oracq/roadmap.html). From OracqVerify's perspective, four technical milestones guide the next stages:

1. **Public graduation of compiler translation validation**: Bringing fixed-point MIR-to-RIR lowering validation, zero-workspace physical export checks, width-parametric arithmetic certificates, and RIR 0.2 hybrid checks into public releases—making `oracq-verify` a turnkey formal gatekeeper for reversible arithmetic optimizers.
2. **Module-encapsulated deterministic MBU verification**: Formalizing mid-circuit `MX` measurement-based uncomputation with symbolic F<sub>2</sub> phase tracking across all 2<sup>M</sup> measurement histories (including global sign-flip cancellation), proving that certified MBU providers (such as Gidney AND and ANF QROM) satisfy coherent-control-safe clean unitary exit contracts.
3. **Modular semantic-equivalence optimization**: Moving beyond identical-normal-form peephole checks so non-trivial arithmetic rewrites can be verified per submodule and composed cleanly into thousand-qubit callers.
4. **Good-subspace Stinespring tail bounds &amp; external adapters**: Extending quantitative linking to handle rare-tail compressed arithmetic via float-free rational Hoeffding/MGF certificates, alongside narrow frontend adapters so circuits from external frameworks (such as Qualtran or Qrisp) can enter the same Lean verification pipeline.

<div class="ov-banner" markdown>

### Explore Both Sides of the Stack

Start from the [**OracQ Strategic Roadmap ↗**](https://iai-ustc-quantum.github.io/oracq/roadmap.html) for the full 18-month timeline, or jump straight into [**OracQ's Compiler Verification Manual ↗**](https://iai-ustc-quantum.github.io/oracq/manual/compiler-verification.html) to see how Python frontends invoke `oracq-verify`.

[Full Roadmap on OracQ ↗](https://iai-ustc-quantum.github.io/oracq/roadmap.html){ .md-button .md-button--primary } [Get Started with OracqVerify](get-started.md){ .md-button .md-button--secondary }

</div>
