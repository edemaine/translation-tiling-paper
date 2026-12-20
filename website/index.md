---
title: Tiling 3D Space by (Translates of) a Single Polycube is Undecidable
author: >-
  [Erik D. Demaine](https://erikdemaine.org/) ·
  [Stefan Langerman](https://algo.ulb.be/sl/)
lang: en
---

Given a single polycube, can copies of it tile three-dimensional space using
only translations? We prove that this problem is undecidable, even for
polycubes connected through facets, including when rotations and/or reflections
are allowed. More precisely, these problems are co-RE-complete.
Dimension three is optimal for translation only:
the corresponding problem in two dimensions is decidable.

## Read the paper

This project is presented as a **hybrid human/AI paper**:

- **[Paper (PDF)](paper.pdf)** — The **human half**: a human-readable overview
  of the results, proof ideas, and Lean formalization.
  Also [arXiv:2610.12392](https://arxiv.org/abs/2610.12392).
- **[Technical overview (PDF)](slop.pdf)** — The **AI half**: LLM-written
  definitions, constructions, and proofs, intended for AI consumption rather
  than human reading.

## Source and formalization

The [GitHub repository](https://github.com/edemaine/translation-tiling-paper)
contains the document sources, figures, finite verification code, and a
[complete Lean formalization](https://github.com/edemaine/translation-tiling-paper/tree/main/lean)
of the reduction and main results. See the
[formalization notes](https://github.com/edemaine/translation-tiling-paper/blob/main/lean/README.md)
for formal statements, checked proofs, and build instructions.
