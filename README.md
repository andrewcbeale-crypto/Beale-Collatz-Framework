# beale-collatz-framework
A 2-Adic, Modular, and Block-Bounce Conditional Reduction of the Collatz Dynamical System (Preprint + Lean 4 Formalization)
# The Beale Framework: A 2-Adic, Modular, and Block-Bounce Conditional Reduction of the Collatz Dynamical System

**Author:** Andy Beale (Verwood, Dorset, England)  
**Conception & Dedication:** 13 February 2024 (*Dedicated to Matis, Lucie, and Aja*) | **Edition:** December 2026  

## Repository Contents
* `beale_collatz_framework.pdf` — Complete 9-page typeset preprint (`Reviewer's Proof-Status Matrix` in `Table 1`).
* `beale_collatz_framework.tex` — Compilable LaTeX manuscript source.
* `BealeCollatzLemmas.lean` — Machine-verified Lean 4 proof suite (**38 theorems, `0 sorry` placeholders**).
* `lakefile.toml` & `lean-toolchain` — Lean 4 (`v4.14.0`) + Mathlib4 project configuration (`lake build`).

## Acknowledgements & AI Assistance Disclosure
The foundational concepts of this work—including the closed-form 2-adic valuation operators (`OEIS A007814`), the $x \equiv 5 \pmod 8$ coalescence reduction, the binary `L | R` bit-evolution matrices, the Tri-Binic ($3 \cdot 2^{k-1}$) mixed-radix representation, the `DR3` tributary tree, the 3-State Carry Transducer, and the block-bounce architecture—are the original creation of the author, **Andy Beale (Verwood, Dorset, England)**, conceived beginning 13 February 2024. The author gratefully acknowledges the assistance of a large language model (Google Gemini) in symbolic verification, LaTeX typesetting, Lean 4 formal proof structuring, and literature cross-referencing; all mathematical claims, proofs, and numerical tables have been audited and verified by the author.
