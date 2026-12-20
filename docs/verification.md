# The verification model

<div class="ov-note" markdown>
**Cross-site context:** OracqVerify checks programs serialized in [OracQ's RIR format ↗](https://iai-ustc-quantum.github.io/oracq/reference/rir.html). See [Ecosystem &amp; roadmap](ecosystem.md) for how Qatlib, OracQ, and OracqVerify compose across three explicit evidence tiers.
</div>

An algorithm can use an oracle long before anyone chooses a gate decomposition or a memory layout for it. In Grover search, for example, the caller needs a phase change on marked basis states. Its proof can use that property directly. OracqVerify checks whether a supplied bound program is a valid replacement for the open caller.

## What a slot promises

A slot has a name and an ordered signature. Its matrix contract specifies what happens on the public wires. The caller can impose further problem-specific promises, such as a particular marked address or a constant-or-balanced function. A binding that uses private workspace must start it clean and restore it to zero.

Wire order matters. Two calls can refer to the same register and act differently if their operands select different slices or put those slices in a different order. Calls under coherent control also observe phases that disappear from an isolated measurement. The checker tracks operand order, controls, adjoints, and resource forwarding through the call structure.

## What a check establishes

| Question | Evidence to use |
| --- | --- |
| Does this serialized caller match a theorem-backed generator and its parameters? | `oracq-verify verify` with a theorem from `list`. |
| Does this binding preserve the open caller’s structure? | `check-link` or `check-scoped-link`, including a capture plan when required. Implementation contracts remain premises of the linking result. |
| Does a supported concrete implementation deliver the promised action or bound? | A case-specific certificate, such as `check-grover` on a gate or QRAM binding with its snapshot. |
| What does a catalogue entry do on sampled inputs? | Oracq execution and the family’s reference checks. The catalogue includes numerical and basis-state regressions. |

The CLI returns a nonzero exit status when a check fails. Successful reports concern the **decoded RIR and the supplied resources**. The paper discusses the trusted boundary for parsing bytes and evaluating native decisions. [Paper and audit commands](research.md)

## Read the implementation

The register syntax and linking proofs live in `OracqVerify/RIR`. Registered generators and their theorem names live in `OracqVerify/Generators`. Concrete matrix and error checks live in `OracqVerify/Verification`. [RIR](https://github.com/quantum-atlas-ai/OracqVerify/tree/main/OracqVerify/RIR) · [Generators](https://github.com/quantum-atlas-ai/OracqVerify/tree/main/OracqVerify/Generators) · [Verification](https://github.com/quantum-atlas-ai/OracqVerify/tree/main/OracqVerify/Verification)
