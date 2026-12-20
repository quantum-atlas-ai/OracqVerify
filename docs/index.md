---
title: OracqVerify documentation
hide:
  - navigation
  - toc
---

<div class="intro-grid" markdown>
<div class="intro-copy" markdown>

<p class="ov-eyebrow">OracqVerify &middot; Lean 4 Proof Kernel for Open RIR</p>

# Verify quantum programs before oracle binding

Prove an open quantum algorithm once against its oracle contract. OracqVerify checks whether concrete gate networks, QRAM snapshots, or independently compiled implementations preserve that guarantee in Lean&nbsp;4—tracking wire order, coherent control phases, and clean private workspace without flattening the caller.

<div class="cta-row" markdown>
[Get started](get-started.md){ .md-button .md-button--primary } [OracQ Docs ↗](https://iai-ustc-quantum.github.io/oracq/){ .md-button } [Strategic Roadmap ↗](https://iai-ustc-quantum.github.io/oracq/roadmap.html){ .paper-link } [Paper ↗](https://arxiv.org/abs/2611.36277){ .paper-link }
</div>

</div>
<figure class="circuit-example" aria-labelledby="example-caption">
<figcaption id="example-caption">Two-bit Grover search</figcaption>
<div class="circuit-wires" role="img" aria-label="Two qubits start at zero. Each receives a Hadamard. Both pass through the marking oracle and diffusion operator.">
<span class="wire wire-a"></span><span class="wire wire-b"></span>
<span class="input input-a">|0⟩</span><span class="input input-b">|0⟩</span>
<span class="gate h-a">H</span><span class="gate h-b">H</span>
<span class="gate mark">Mark</span><span class="gate diffuse">Diffuse</span>
</div>
<div class="bind-result"><span>Controlled-Z binding</span><code>0 QRAM reads</code></div>
<div class="bind-result"><span>QRAM binding (clean flag)</span><code>2 QRAM reads</code></div>
<p>Both bindings inherit the same Lean proof and return marked address <code>11</code> with probability 1 after one iteration.</p>
</figure>
</div>

## The Three-Layer Verified FTQC Stack

OracqVerify bridges formal quantum algorithm theory in Lean&nbsp;4 to executable register-level programs in OracQ, keeping proof obligations modular even when oracle realizations or compiler optimizations change.

<div class="ov-stack-grid" markdown>
<div class="ov-stack-card" markdown>
<div class="ov-stack-step">Layer 01 &middot; Mathematical Theory</div>

### Qatlib

Formal quantum mathematics and abstract algorithm theorems in Lean&nbsp;4, providing typed static circuit definitions.

[Explore Qatlib on GitHub ↗](https://github.com/quantum-atlas-ai/qatlib)

</div>
<div class="ov-stack-card is-oracq" markdown>
<div class="ov-stack-step">Layer 02 &middot; Open Language &amp; Workbench</div>

### OracQ &amp; RIR

Persistent open register-level programs, scientific algorithm libraries, typed QRAM, reversible math compilation, and resource ledgers.

[Visit OracQ Docs ↗](https://iai-ustc-quantum.github.io/oracq/)

</div>
<div class="ov-stack-card is-current" markdown>
<div class="ov-stack-step">Layer 03 &middot; Zero-Trust Proof Kernel (Here)</div>

### OracqVerify

Deterministic Lean&nbsp;4 linking verifier and certified Qatlib circuit exporter—auditing decoded RIR and snapshots without trusting the producer.

[Read the verification model →](verification.md)

</div>
</div>

## Core Compositional Guarantees

<div class="ov-grid-2" markdown>
<div class="ov-card" markdown>

### Phase-Sensitive Late Binding

Scoped and compact Lean linking theorems transfer caller proofs across accepted bindings while checking ordered register slices, lexical QRAM bank forwarding, coherent `Control` relative phases, `Adjoint` reversal, and zero-restored private workspace.

[Verification model →](verification.md) · [Grover walkthrough →](binding.md)

</div>
<div class="ov-card" markdown>

### Quantitative &amp; Projected Error Bounds

Approximate providers carry explicit operator-norm budgets propagated compositionally across calls and controls. Block-encoding callers such as LCHS combine orthogonal selector certificates with branch bounds via weighted block replacement.

[Verified results →](results.md) · [Paper &amp; audit →](research.md)

</div>
<div class="ov-card" markdown>

### Zero-Trust Gatekeeper for Untrusted Producers

Verification starts from decoded RIR JSON and explicit memory snapshots—not from trusting the Python builder, heuristic pass, or AI-driven circuit generator that emitted them. A minimal Lean kernel TCB separates circuit search from proof acceptance.

[Ecosystem &amp; roadmap →](ecosystem.md)

</div>
<div class="ov-card" markdown>

### 112 Qatlib-Backed Static Families

A companion executable (`algorithm-circuits`) exports parameterized circuits across nine quantum algorithm domains—from reversible adders and walks to QSP, QSVT, and error correction—directly to Qatlib source JSON and OracQ RIR.

[Browse all 112 families →](catalogue/families.md) · [Specifications →](catalogue/specifications.md)

</div>
</div>

## Work with OracqVerify

<div class="reading-grid" markdown>
<div markdown>

### Check a binding

Follow one open Grover caller through gate and QRAM bindings. Mutate a snapshot entry and watch the Lean checker reject it.

[Run the walkthrough →](binding.md)

</div>
<div markdown>

### Generate a circuit

Export Qatlib source or OracQ RIR from 112 static families, simulate them in OracQ, or bind custom external oracle slots.

[Browse the catalogue →](catalogue/index.md)

</div>
<div markdown>

### Reproduce &amp; audit

Inspect the 224 validated catalogue instances, 128-wire compact-repeat scaling, QPE/LCHS bounds, and `#print axioms` audits.

[Read the results →](results.md)

</div>
</div>

<div class="ov-banner" markdown>

### Joint Strategic Direction: Toward FTQC 2.0 &amp; Verifiable AI Compilation

In an era where automated search and LLM-guided compilers increasingly generate low-level fault-tolerant circuits, formal compositional checking at clean interface boundaries becomes essential. Explore how **OracqVerify**, **OracQ**, and **Qatlib** are evolving toward module-level measurement-based uncomputation (MBU) verification, modular compiler translation checks, Stinespring tail-bound linking, and interoperability with external FTQC frameworks.

[Ecosystem &amp; Roadmap](ecosystem.md){ .md-button .md-button--primary } [Full Roadmap on OracQ ↗](https://iai-ustc-quantum.github.io/oracq/roadmap.html){ .md-button .md-button--secondary }

</div>
