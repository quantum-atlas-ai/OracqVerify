---
title: OracqVerify documentation
hide:
  - navigation
  - toc
---

<div class="intro-grid" markdown>
<div class="intro-copy" markdown>

# Verify quantum programs before oracle binding

OracqVerify checks whether a concrete oracle preserves a quantum caller’s guarantees. Write the caller against a contract, then check the gates or QRAM that implement it.

[Get started](get-started.md){ .md-button .md-button--primary } [Read the paper ↗](https://arxiv.org/abs/2611.36277){ .paper-link }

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
<div class="bind-result"><span>QRAM binding</span><code>2 QRAM reads</code></div>
<p>Both return the marked address <code>11</code> with probability 1 after one iteration.</p>
</figure>
</div>

## Work with OracqVerify

<div class="reading-grid" markdown>
<div markdown>

### Check a binding

Follow one open Grover caller through two implementations. Change a snapshot entry and see which check fails.

[Run the walkthrough →](binding.md)

</div>
<div markdown>

### Generate a circuit

Export Qatlib source or Oracq RIR from 112 static families, from reversible adders to quantum walks.

[Browse the catalogue →](catalogue/families.md)

</div>
<div markdown>

### Reproduce a result

Find the script behind each paper case, repeat the timing workloads, and inspect the Lean proof dependencies.

[Open the reproduction guide →](research.md)

</div>
</div>

## What does the verifier check?

The caller supplies an ordered register interface and an oracle contract. The binding supplies a concrete implementation. For supported cases, OracqVerify checks the action on public wires and restoration of private workspace, taking coherent control and adjoints into account. [The verification model](verification.md)
