# Bind a Grover oracle

A two-bit search has four candidate addresses. Mark address 3, the basis state `11`, and apply one Grover iteration. The open caller fixes the search circuit. The two implementations below supply the same phase change at its oracle slot.

## Export the inputs

Build the verifier, then run the example with the same Oracq revision as the paper scripts. The export writes the open caller, two independently checkable bound programs, and the memory snapshot into `grover/`.

```sh
lake build oracq-verify
oracq_requirement='oracq @ git+https://github.com/IAI-USTC-Quantum/oracq.git@3dbd194f0cae2217d41112123db2aadb74a44caf'
uv run --no-project --with "$oracq_requirement" python scripts/check_grover.py --export grover
```

## Check both implementations

```sh
verifier=.lake/build/bin/oracq-verify
"$verifier" check-grover gate grover/open.json grover/gate.json grover/snapshot.json
"$verifier" check-grover qram grover/open.json grover/qram.json grover/snapshot.json
```

| Implementation | How it marks address 3 | QRAM reads | Success probability |
| --- | --- | ---: | ---: |
| Gate | Controlled-Z changes the sign of `11`. | 0 | 1 |
| QRAM | Load the mark into a private flag, apply Z, then uncompute the flag. | 2 | 1 |

The QRAM snapshot stores `{"marks":[0,0,0,1]}`. The second read returns the private flag to zero. Each report names the implementation and gives the marked address, iteration count, probability, and read count.

## Try a mismatched snapshot

```sh
printf '%s\n' '{"marks":[0,0,1,0]}' > grover/mismatched.json
"$verifier" check-grover qram grover/open.json grover/qram.json grover/mismatched.json
```

This last command should exit with a failure. The new table marks address 2, while the case checker requires address 3. The gate and QRAM implementations and the corresponding rejection test are available in the example script. [Grover reproduction script](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/scripts/check_grover.py)
