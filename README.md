# Separated levels of eventual growth without choice

Iliya Ravesh · December 2026 · Preprint for independent review

[PDF](paper/MO424726.pdf) · [LaTeX](paper/MO424726.tex) · [Lean](MO424726.lean) · [Axiom reports](verification.txt) · [Source question](https://mathoverflow.net/questions/424726) · [Left to Solve](https://lefttosolve.com/p/mo-424726)

The final edit asks for a surjection from a subset of Baire space onto the first uncountable ordinal such that higher rank implies strict eventual domination. The paper gives a relative independence argument over ZF with failure of choice, assuming consistency of ZFC. It also treats the original monotone surjection on all of Baire space. In ZFC that version is equivalent to the bounding number being aleph one.

## Verification boundary

* `dominatingChain` and `partialRank` give the construction with choice.
* `totalNeedsUnbounded` and `totalOfUnbounded` relate total ranks to unbounded families.
* `rectangleObstruction` and `supportBound` prove the comparison argument in the intermediate universe from explicit hypotheses in `SupportData`.

* `Product.localName` derives locality of regular digit decisions by moving columns away from a finite support. The index set of the copies in each row is reindexed by the integers.
* `Product.genericSurjection` proves density for each prescribed value. `Product.noCollapse` rules out a functional decision table hitting every ground index from a smaller domain in bounded rows. `Product.niceNameBound` counts potential names there.
* `Product.orbitFailure` proves that any table of pairs of symmetric real names indexed by more than continuum many indices has two ordered levels admitting translated names with dense violations of eventual strict domination below a common condition. `Product.collapseOrbitFailure` specializes this to the displayed collapse product.

These are Lean results in the ordinary classical environment. The construction of the symmetric extensions, their satisfaction of ZF, transfer of the cardinal estimates into those models and extraction of the table from an internal ranking are mathematical arguments in Sections 2–4. The file does not certify independence. In particular, proving existence with choice alone would not answer the edited question.

## Reproduction

Lean 4.33.1 and Mathlib are pinned. Run from the repository root with Elan installed.

```sh
lake update
lake exe cache get Mathlib.SetTheory.Cardinal.Arithmetic
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true MO424726.lean
```

To rebuild the paper run `pdflatex -output-directory=paper paper/MO424726.tex` twice.

OpenAI Codex developed the proposed proof and wrote the draft and code at the author's request. No priority or official acceptance is claimed.
