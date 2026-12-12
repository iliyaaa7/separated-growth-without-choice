# Separated levels of eventual growth without choice

Iliya Ravesh · December 2026 · Preprint for independent review

[PDF](paper/MO424726.pdf) · [LaTeX](paper/MO424726.tex) · [Lean countermodel](Countermodel.lean) · [Supplementary lemmas](MO424726.lean) · [Axiom reports](verification.txt) · [Source question](https://mathoverflow.net/questions/424726) · [Left to Solve](https://lefttosolve.com/p/mo-424726)

The final edit asks for a surjection from a subset of Baire space onto the first uncountable ordinal such that higher rank implies strict eventual domination. The paper gives a relative independence argument over ZF with failure of choice, assuming consistency of ZFC. It also treats the original monotone surjection on all of Baire space. In ZFC that version is equivalent to the bounding number being aleph one.

## Formal disproof for the edited question

[Review PR #268085](https://github.com/lefttosolve2/open-math-agents/pull/268085) now contains both the [statement](https://github.com/iliyaaa7/open-math-agents/blob/7080634b841b2edc8ce155acea9c8b4f9372c421/statements/mo-424726.lean) and the [disproof](https://github.com/iliyaaa7/open-math-agents/blob/7080634b841b2edc8ce155acea9c8b4f9372c421/proofs/mo-424726.lean). The original PR description predates the proof. The local checker accepted the submission with the statement guard enabled. Official review and credit are separate.

`Countermodel.lean` is self-contained apart from Mathlib. Its final theorem `OMA.disproof` negates the claim that every model of ZF admits the required ranking. It expands the target directly, without importing a placeholder theorem. The proof uses classical mathematics externally. The constructed model satisfies ZF internally. One countermodel shows why ZF alone cannot guarantee this ranking.

### Guide to the proof

1. `Generic.realize` builds a countable hull and descending sequence meeting a prescribed schedule. The valuation and symmetry lemmas turn names with finite supports into sets.
2. `Model.symmetricZF` verifies all the axioms in the submitted definition, including the two first-order schemes. `Model.countedIndex` uses the first occurrence of each visible index in a collapse sequence to give an internal injection into the natural numbers.
3. `Model.needAll` shows that an internal ranking would cover arbitrarily large ground families of paired levels. This avoids identifying the precise first uncountable ordinal of the model.
4. `Model.conflict` compares two blocks with the same record of possible digit values over bounded rows. Moving the remaining columns apart gives contradictory strict inequalities. `Model.countermodel` realizes a world in which no ranking exists.

These names are in the `MO424726` namespace. The axiom report for `OMA.disproof` contains only `propext`, `Classical.choice` and `Quot.sound`. The proof formalizes the negative answer to the edited question. The preprint also discusses relative independence and the original full-domain question.

## Supplementary results in MO424726.lean

* `dominatingChain` and `partialRank` give the construction with choice.
* `totalNeedsUnbounded` and `totalOfUnbounded` relate total ranks to unbounded families.
* `rectangleObstruction` and `supportBound` prove the comparison argument in the intermediate universe from explicit hypotheses in `SupportData`.

* `Product.localName` derives locality of regular digit decisions by moving columns away from a finite support. The index set of the copies in each row is reindexed by the integers.
* `Product.genericSurjection` proves density for each prescribed value. `Product.noCollapse` rules out a functional decision table hitting every ground index from a smaller domain in bounded rows. `Product.niceNameBound` counts potential names there.
* `Product.orbitFailure` proves that any table of pairs of symmetric real names indexed by more than continuum many indices has two ordered levels admitting translated names with dense violations of eventual strict domination below a common condition. `Product.collapseOrbitFailure` specializes this to the displayed collapse product.

The supplementary file develops the cardinal and combinatorial lemmas separately. Check the two files independently, as they share definitions.

## Reproduction

Lean 4.33.1 and Mathlib are pinned. Run from the repository root with Elan installed.

```sh
lake update
lake exe cache get Mathlib.SetTheory.Cardinal.Arithmetic Mathlib.SetTheory.ZFC.Basic
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Countermodel.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true MO424726.lean
```

To rebuild the paper run `pdflatex -output-directory=paper paper/MO424726.tex` twice.

OpenAI Codex developed the proposed proof and wrote the draft and code at the author's request. No priority or official acceptance is claimed.
