> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# return-words-core-lean

Standalone, zero-import Lean `v4.37.1` formalization of the trim closure on return words, monotonicity, idempotence, reversal symmetry, the universal odd-length obstruction, and exact finite witnesses from:

- Jason Cheng, William Nguyen, and Tom Stoiber, *"Trimming Return Words of Irrational Rotations"*, `arXiv:2612.45330v1` (December 28, 2026).

Author: Jarett Dunn (`@staccoverflow`). License: MIT.

## Scope

This file formalizes the core algebraic closure properties of trimming with zero external dependencies (`0` imports, `0` `set_option`, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`):

- Inductive trim closure `InTrimClosure`: monotonicity (`trimClosure_mono`), idempotence (`trimClosure_idem`), and reversal symmetry (`trimClosure_reverse_iff`).
- Universal odd-length obstruction across arbitrary alphabets and word sets: `trimClosure_all_odd` and `empty_not_in_trimClosure_of_all_odd`.
- Finite positive and negative witnesses: `empty_in_trimClosure_pair_1_2`, `empty_in_trimClosure_two_step`, and `empty_not_in_trimClosure_odd_pair`.

It does not formalize the dynamical orbit-distinctness theorems for irrational circle rotations or the quasiperiodic Schrodinger operator unique continuation principle.

## Theorems and Axioms

Verified with `lean -DautoImplicit=false ReturnWordsCore.lean` on Lean `v4.37.1` (`0` errors, `0` warnings).

| Theorem (`ReturnWordsCore.*`) | Axioms |
| --- | --- |
| `trimClosure_mono` | none (`0` axioms) |
| `trimClosure_idem` | none (`0` axioms) |
| `empty_in_trimClosure_pair_1_2` | none (`0` axioms) |
| `empty_in_trimClosure_two_step` | none (`0` axioms) |
| `trimClosure_reverse_iff` | `[propext, Quot.sound]` |
| `trimClosure_all_odd` | `[propext, Classical.choice, Quot.sound]` |
| `empty_not_in_trimClosure_of_all_odd` | `[propext, Classical.choice, Quot.sound]` |
| `empty_not_in_trimClosure_odd_pair` | `[propext, Classical.choice, Quot.sound]` |

## Reproduce

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ReturnWordsCore.lean
sha256sum -c SHA256SUMS.txt
```
