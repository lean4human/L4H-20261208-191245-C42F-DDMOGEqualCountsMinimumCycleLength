import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

open scoped BigOperators

open Classical in
/-- The weight is the incoming label sum minus the outgoing label sum. -/
noncomputable def DDMOGEqualCounts.weight {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) (v : V) : ℤ :=
  (∑ u, if G.Adj u v then g u else 0) - (∑ u, if G.Adj v u then g u else 0)

/-- A consecutive bijection with a common weight. For an oriented graph
this weight equals zero. -/
def DDMOGEqualCounts.IsDDMLabeling {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) : Prop :=
  Set.BijOn g Set.univ (Set.Icc (1 : ℤ) (Fintype.card V : ℤ)) ∧
    ∃ k : ℕ, ∀ v, weight G g v = (k : ℤ)

/-- The first coordinate identifies one of the s disjoint directed cycles. -/
def DDMOGEqualCounts.cycles (s L : ℕ) [NeZero L] : Digraph (Fin s × Fin L) :=
  ⟨fun x y => y = (x.1, x.2 + 1)⟩

/-- Definition 1.4 at shift zero. Keep both internal arc sets and join
opposite signed weights to the base label of their magnitude. -/
noncomputable def DDMOGEqualCounts.weightedSum {V W : Type} [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Digraph (V ⊕ W) where
  Adj
    | .inl v, .inl u => G.Adj v u
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr x => weight H h x = -g v
    | .inr x, .inl v => weight H h x = g v

open Classical in
/-- Definition 1.5 with exactly s distinct base vertices incident to cross arcs. -/
def DDMOGEqualCounts.Attaches {V W : Type} [Fintype V] [Fintype W] (s : ℕ)
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Prop :=
  Set.BijOn h Set.univ
    (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) ∧
  (∀ x, weight H h x = 0 ∨ ∃ v, |weight H h x| = g v) ∧
  let joined := weightedSum G g H h
  Std.Asymm joined.Adj ∧
  IsDDMLabeling joined (Sum.elim g h) ∧
  (Finset.univ.filter fun v => ∃ x,
    joined.Adj (.inl v) (.inr x) ∨ joined.Adj (.inr x) (.inl v)).card = s

/-- Feasible common lengths use s cycles and s attachment vertices on the
same specified base with its given labeling. -/
def DDMOGEqualCounts.feasibleLengths {V : Type} [Fintype V] (s : ℕ)
    (G : Digraph V) (g : V → ℤ) : Set ℕ :=
  {L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ h, Attaches s G g (cycles s L) h}

/-- Question 1.10 when the number of cycles equals the number of attachment
vertices. Length four is attained and lower-bounds all feasible lengths. -/
def wishpool_target_prop : Prop :=
  ∀ (s : ℕ), 0 < s → ∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
    Std.Asymm G.Adj → DDMOGEqualCounts.IsDDMLabeling G g → s ≤ Fintype.card V →
    IsLeast (DDMOGEqualCounts.feasibleLengths s G g) 4
