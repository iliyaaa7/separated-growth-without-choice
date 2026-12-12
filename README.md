# Separated levels of eventual growth without choice

Iliya Ravesh · December 2026 · Preprint for independent review

[PDF](paper/MO424726.pdf) · [LaTeX](paper/MO424726.tex) · [Lean](MO424726.lean) · [Axiom reports](verification.txt) · [Source question](https://mathoverflow.net/questions/424726) · [Left to Solve](https://lefttosolve.com/p/mo-424726)

The final edit asks for a surjection from a subset of Baire space onto the first uncountable ordinal such that higher rank implies strict eventual domination. The paper gives a relative independence argument over ZF with failure of choice, assuming consistency of ZFC. It also treats the original monotone surjection on all of Baire space. In ZFC that version is equivalent to the bounding number being aleph one.

## Verification boundary

* `dominatingChain` and `partialRank` give the construction with choice.
* `totalNeedsUnbounded` and `totalOfUnbounded` relate total ranks to unbounded families.
* `rectangleObstruction` and `supportBound` prove the comparison argument in the intermediate universe from explicit hypotheses in `SupportData`.

These are Lean results in the ordinary classical environment. The symmetric extensions, their satisfaction of ZF, preservation arguments and the interpretation of the forcing interface are mathematical arguments in Sections 2–4. The file does not certify independence. In particular, proving existence with choice alone would not answer the edited question.

## Reproduction

Lean 4.33.1 and Mathlib are pinned. Run from the repository root with Elan installed.

```sh
lake update
lake exe cache get Mathlib.SetTheory.Cardinal.Arithmetic
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true MO424726.lean
```

To rebuild the paper run `pdflatex -output-directory=paper paper/MO424726.tex` twice.

OpenAI Codex developed the proposed proof and wrote the draft and code at the author's request. No priority or official acceptance is claimed.
