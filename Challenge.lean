/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Definitions by Mario Ullrich, adapted for this challenge. New statements added in 2026.
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Normed.Group.Pointwise
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Nat.Log

/-!
Sharp antipodal separation. A query is globally continuous once previous observations
are fixed. The transcript itself need not be continuous. The two thresholds below
concern separation of opposite points. There is no reconstruction assertion here.
The model is reproduced from Mario Ullrich's Lean-ContMeasurements (Apache 2.0).
-/

@[expose] public section

namespace ContMeasurements

universe u

/-- An **adaptive scheme of continuous measurements** on `X`.

After `k` values `y : Fin k → ℝ` have been observed, the next functional to be
evaluated is `fct k y : X → ℝ`.  Each such functional is continuous in the point
being measured; the dependence of `fct k y` on `y` is arbitrary, and that dependence
is precisely what "adaptive" means.

The scheme carries no length: a scheme of any length is obtained by reading off only
the first `n` measurements, see `AdaptiveScheme.info`. -/
structure AdaptiveScheme (X : Type u) [TopologicalSpace X] where
  /-- The functional asked after the values `y : Fin k → ℝ` have been observed. -/
  fct : (k : ℕ) → (Fin k → ℝ) → X → ℝ
  /-- Every functional of the scheme is continuous. -/
  continuous_fct : ∀ k y, Continuous (fct k y)

namespace AdaptiveScheme

variable {X : Type u} [TopologicalSpace X]

/-- The first functional `λ₁` of a scheme, asked before anything has been observed. -/
def first (S : AdaptiveScheme X) : X → ℝ :=
  S.fct 0 Fin.elim0

/-- The scheme governing the remaining measurements once the value `y` has been
observed: its `k`-th functional is the `(k+1)`-st functional of `S`, asked after the
values `y, ys`. -/
def tail (S : AdaptiveScheme X) (y : ℝ) : AdaptiveScheme X where
  fct k ys := S.fct (k + 1) (Fin.cons y ys)
  continuous_fct _ _ := S.continuous_fct _ _

/-- The **information map** `N : X → ℝⁿ` of the first `n` measurements of a scheme:
`N x = (λ₁ x, λ₂^{(y₁)} x, …)`, each functional being selected by the values already
produced. -/
def info : (n : ℕ) → AdaptiveScheme X → X → (Fin n → ℝ)
  | 0, _, _ => Fin.elim0
  | n + 1, S, x => Fin.cons (S.first x) (info n (S.tail (S.first x)) x)


def DistinguishesAntipodes [Neg X] (S : AdaptiveScheme X) (n : ℕ) (K : Set X) : Prop :=
  ∀ x ∈ K, S.info n x ≠ S.info n (-x)

end AdaptiveScheme
open AdaptiveScheme Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every dimension strictly below 2^n admits one global separating scheme. -/
theorem exists_global_antipode_separator {m n : ℕ}
    (hm : Module.finrank ℝ E = m) (h : m < 2 ^ n) :
    ∃ S : AdaptiveScheme E, ∀ x, S.info n x = S.info n (-x) → x = 0 := by sorry

/-- Exact threshold on every positive-radius sphere, using the original lower bound. -/
theorem antipodal_threshold {m n : ℕ} (hm : Module.finrank ℝ E = m)
    {R : ℝ} (hR : 0 < R) :
    (∃ S : AdaptiveScheme E, S.DistinguishesAntipodes n (Metric.sphere (0 : E) R)) ↔
      Nat.clog 2 (m + 1) ≤ n := by sorry

end
end ContMeasurements

namespace ContMeasurements
open AdaptiveScheme
variable {X : Type*} [NormedAddCommGroup X]

/-- Every compact symmetric set has an exact test. This version even works in
infinite-dimensional ambient normed groups. The odd map is ambient and must
avoid zero only on K. -/
theorem separator_iff_odd {K : Set X} (hc : IsCompact K)
    (hs : ∀ x ∈ K, -x ∈ K) (n : ℕ) :
    (∃ S : AdaptiveScheme X, S.DistinguishesAntipodes n K) ↔
      ∃ g : X → (Fin (2 ^ n - 1) → ℝ),
        Continuous g ∧ Function.Odd g ∧ ∀ x ∈ K, g x ≠ 0 := by sorry

end ContMeasurements
