# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum directed cycle length of an ornament with equal cycle and attachment counts

## Original statement

    In Question 1.10, set $p=s$ for an arbitrary positive integer $s$. Fix a finite difference distance magic oriented base $G$ of order $n\ge s$ and its specified difference distance magic (DDM) labeling. A common length $L\ge 3$ is feasible on this base if $s$ vertex-disjoint directed $L$-cycles form an ornament with exactly $s$ distinct attachment vertices on $G$. Prove that the least feasible common length on every such base is $4$.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1. Section 1.2, Question 1.10 at p = s, PDF p. 4.

## Definitions and assumptions

    Use the unshifted weighted sum of Definitions 1.4–1.5. The specified DDM labeling of the base is a bijection onto $1,\ldots,n$. The base may be connected or disconnected. All cycles are disjoint from the base, and their vertices together are labeled bijectively by $n+1,\ldots,n+sL$. A cycle vertex has internal weight equal to its predecessor label minus its successor label. Each nonzero internal weight must have magnitude $a$ equal to a base label. A cycle vertex of weight $+a$ sends an arc to the base vertex labeled $a$, and one of weight $-a$ receives an arc from that vertex. The sum retains both internal arc sets and both labelings. It must be oriented and its combined labeling must be DDM. The $s$ attachment vertices are the distinct base vertices incident to at least one arc between the base and the ornament.
