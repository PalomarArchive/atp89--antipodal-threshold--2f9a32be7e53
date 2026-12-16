/-
A sharp threshold for antipodal separation.
Extension to Mario Ullrich's Lean-ContMeasurements. Upstream files are unchanged.
-/
module

public import ContMeasurements.LowerBound
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Nat.Log

set_option autoImplicit false

@[expose] public section
namespace ContMeasurements
open AdaptiveScheme Metric
noncomputable section

/-- Equal transcripts give a common maximizer of the first 2^n scores.
The additional continuous output M is the maximum value, not a query.
The two children are built before any measurements are made. -/
theorem tournament {X : Type*} [TopologicalSpace X] (n : ℕ)
    (f : ℕ → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ (S : AdaptiveScheme X) (M : X → ℝ), Continuous M ∧
      (∀ x i, i < 2 ^ n → f i x ≤ M x) ∧
      ∀ x y, S.info n x = S.info n y →
        ∃ i < 2 ^ n, f i x = M x ∧ f i y = M y := by
  induction n generalizing f with
  | zero =>
    refine ⟨AdaptiveScheme.const (f 0) (hf 0), f 0, hf 0, ?_, ?_⟩
    · intro x i hi
      have : i = 0 := by rw [pow_zero] at hi; omega
      subst i
      exact le_rfl
    · exact fun _ _ _ => ⟨0, by simp, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨A, a, ca, la, wa⟩ := ih f hf
    obtain ⟨B, b, cb, lb, wb⟩ :=
      ih (fun i => f (2 ^ n + i)) (fun i => hf _)
    let q : X → ℝ := fun x => a x - b x
    have cq : Continuous q := ca.sub cb
    let choose : ℝ → AdaptiveScheme X := fun r => if 0 ≤ r then A else B
    refine ⟨branch q cq choose, fun x => max (a x) (b x), ca.max cb, ?_, ?_⟩
    · intro x i hi
      rw [pow_succ] at hi
      by_cases h : i < 2 ^ n
      · exact le_trans (la x i h) (le_max_left _ _)
      · have hb := lb x (i - 2 ^ n) (by omega)
        rw [Nat.add_sub_of_le (Nat.le_of_not_gt h)] at hb
        exact le_trans hb (le_max_right _ _)
    · intro x y he
      rw [info_branch_succ, info_branch_succ] at he
      have eq : q x = q y := by
        simpa only [Fin.cons_zero] using congrFun he 0
      have tail : (choose (q x)).info n x = (choose (q y)).info n y := by
        funext i
        simpa only [Fin.cons_succ] using congrFun he i.succ
      rw [← eq] at tail
      rw [pow_succ]
      by_cases hx : 0 ≤ q x
      · have hy : 0 ≤ q y := eq ▸ hx
        have hax : b x ≤ a x := sub_nonneg.mp hx
        have hay : b y ≤ a y := sub_nonneg.mp hy
        simp only [choose, ite_eq_left hx] at tail
        obtain ⟨i, hi, ex, ey⟩ := wa x y tail
        exact ⟨i, by omega, ex.trans (max_eq_left hax).symm,
          ey.trans (max_eq_left hay).symm⟩
      · have hy : ¬ 0 ≤ q y := eq ▸ hx
        have hbx : a x ≤ b x := (sub_neg.mp (lt_of_not_ge hx)).le
        have hby : a y ≤ b y := (sub_neg.mp (lt_of_not_ge hy)).le
        simp only [choose, ite_eq_right hx] at tail
        obtain ⟨i, hi, ex, ey⟩ := wb x y tail
        exact ⟨2 ^ n + i, by omega, ex.trans (max_eq_right hbx).symm,
          ey.trans (max_eq_right hby).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every dimension strictly below 2^n admits one global separating scheme. -/
theorem exists_global_antipode_separator {m n : ℕ}
    (hm : Module.finrank ℝ E = m) (h : m < 2 ^ n) :
    ∃ S : AdaptiveScheme E, ∀ x, S.info n x = S.info n (-x) → x = 0 := by
  let e : E ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (hm.trans (Module.finrank_fin_fun ℝ).symm)
  let f : ℕ → E → ℝ := fun i x => if hi : i < m then e x ⟨i, hi⟩ else 0
  have hf : ∀ i, Continuous (f i) := by
    intro i
    by_cases hi : i < m
    · simp only [f, dite_eq_left hi]
      exact (continuous_apply _).comp e.continuous
    · simp only [f, dite_eq_right hi]
      exact continuous_const
  have odd : ∀ i x, f i (-x) = -f i x := by
    intro i x
    by_cases hi : i < m <;> simp [f, hi]
  obtain ⟨S, M, _, leM, win⟩ := tournament n f hf
  refine ⟨S, ?_⟩
  intro x hx
  obtain ⟨j, _, ex, ey⟩ := win x (-x) hx
  have bound (i : ℕ) (hi : i < 2 ^ n) : f i x = f j x := by
    apply le_antisymm
    · exact (leM x i hi).trans_eq ex.symm
    · have hneg := (leM (-x) i hi).trans_eq ey.symm
      rw [odd, odd] at hneg
      exact neg_le_neg_iff.mp hneg
  apply e.injective
  rw [map_zero]
  funext i
  have hi := (bound i.val (lt_trans i.isLt h)).trans (bound m h).symm
  simpa [f, i.isLt] using hi

/-- Exact threshold on every positive-radius sphere, using the original lower bound. -/
theorem antipodal_threshold {m n : ℕ} (hm : Module.finrank ℝ E = m)
    {R : ℝ} (hR : 0 < R) :
    (∃ S : AdaptiveScheme E, S.DistinguishesAntipodes n (Metric.sphere (0 : E) R)) ↔
      Nat.clog 2 (m + 1) ≤ n := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  constructor
  · rintro ⟨S, hS⟩
    by_contra hn
    obtain ⟨x, hnorm, he⟩ :=
      exists_norm_eq_and_info_eq_info_neg hm S (by omega : 2 ^ n ≤ m) hR
    exact hS x (mem_sphere_zero_iff_norm.mpr hnorm) he
  · intro hn
    obtain ⟨S, hS⟩ := exists_global_antipode_separator hm (by omega : m < 2 ^ n)
    refine ⟨S, ?_⟩
    intro x hx he
    have hnorm := mem_sphere_zero_iff_norm.mp hx
    rw [hS x he, norm_zero] at hnorm
    exact hR.ne hnorm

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
        Continuous g ∧ Function.Odd g ∧ ∀ x ∈ K, g x ≠ 0 := by
  constructor
  · rintro ⟨S, h⟩
    exact (AdaptiveScheme.DistinguishesAntipodes.hasSplitCover n S K hc hs h
      ).exists_odd_continuous_ne_zero
  · rintro ⟨g, hg, ho, hz⟩
    have one : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hdim := Module.finrank_fin_fun ℝ (n := 2 ^ n - 1)
    obtain ⟨S, hS⟩ := exists_global_antipode_separator hdim
      (by omega : 2 ^ n - 1 < 2 ^ n)
    refine ⟨S.comap g hg, ?_⟩
    intro x hx he
    rw [info_comap, info_comap, ho x] at he
    exact hz x hx (hS (g x) he)

end ContMeasurements
