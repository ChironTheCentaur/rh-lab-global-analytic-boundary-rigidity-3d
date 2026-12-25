/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The substitution operator `x ↦ f ∘ x` on continuous curves is analytic

Let `K` be a compact space and `f : E → F` a continuous map with a power series `p` on the ball
of radius `r` about `c`. The substitution (Nemytskii) operator `x ↦ f ∘ x` on `C(K, E)` (sup
norm) then has a power series on the ball of radius `r` about the constant curve `c`: its `n`-th
term is `p n` applied pointwise, `(h₁, …, hₙ) ↦ (k ↦ p n (h₁ k, …, hₙ k))`, of norm at most
`‖p n‖`.

This is the analytic input for the analytic dependence of ODE flows on initial data
(`AnalyticFlow.lean`).

## Main results

* `pointwiseCMM` : a continuous multilinear map applied pointwise to curves.
* `norm_pointwiseCMM_le` : `‖pointwiseCMM m‖ ≤ ‖m‖`.
* `hasFPowerSeriesOnBall_compLeft` : the substitution operator has the pointwise series on the
  ball of radius `r` about the constant curve `c`.
* `analyticAt_compLeft_const` : the substitution operator is analytic at every constant curve
  where `f` is analytic.
-/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal Topology
open Metric

namespace MathlibExt.Analysis.ODE.AnalyticSubstitution

noncomputable section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A multilinear map applied pointwise to continuous curves, as a multilinear map. -/
def pointwiseMM {n : ℕ} (m : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => C(K, E)) C(K, F) where
  toFun h := ⟨fun k => m (fun i => h i k), m.cont.comp (continuous_pi fun i => (h i).continuous)⟩
  map_update_add' h i x y := by
    ext k
    have e : ∀ z : C(K, E), (fun j => Function.update h i z j k) =
        Function.update (fun j => h j k) i (z k) := fun z => by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    change m (fun j => Function.update h i (x + y) j k) =
      m (fun j => Function.update h i x j k) + m (fun j => Function.update h i y j k)
    rw [e, e, e]; simp
  map_update_smul' h i a x := by
    ext k
    have e : ∀ z : C(K, E), (fun j => Function.update h i z j k) =
        Function.update (fun j => h j k) i (z k) := fun z => by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    change m (fun j => Function.update h i (a • x) j k) = a • m (fun j => Function.update h i x j k)
    rw [e, e]; simp

lemma norm_pointwiseMM_le {n : ℕ} (m : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (h : Fin n → C(K, E)) : ‖pointwiseMM (K := K) m h‖ ≤ ‖m‖ * ∏ i, ‖h i‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun k => ?_
  calc ‖m (fun i => h i k)‖ ≤ ‖m‖ * ∏ i, ‖h i k‖ := m.le_opNorm _
    _ ≤ ‖m‖ * ∏ i, ‖h i‖ := by
      gcongr with i
      exact ContinuousMap.norm_coe_le_norm (h i) k

/-- A continuous multilinear map applied pointwise to continuous curves. -/
def pointwiseCMM {n : ℕ} (m : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => C(K, E)) C(K, F) :=
  (pointwiseMM (K := K) m).mkContinuous ‖m‖ (norm_pointwiseMM_le m)

@[simp] lemma pointwiseCMM_apply {n : ℕ} (m : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (h : Fin n → C(K, E)) (k : K) : pointwiseCMM (K := K) m h k = m (fun i => h i k) := rfl

lemma norm_pointwiseCMM_le {n : ℕ} (m : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    ‖pointwiseCMM (K := K) m‖ ≤ ‖m‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- The pointwise series `n ↦ pointwiseCMM (p n)`. -/
def pointwiseSeries (p : FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ C(K, E) C(K, F) := fun n => pointwiseCMM (p n)

lemma radius_le_radius_pointwiseSeries (p : FormalMultilinearSeries ℝ E F) :
    p.radius ≤ (pointwiseSeries (K := K) p).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr
  refine (pointwiseSeries (K := K) p).le_radius_of_bound C fun n => ?_
  have h1 : ‖pointwiseSeries (K := K) p n‖ ≤ ‖p n‖ := norm_pointwiseCMM_le (p n)
  have h2 : (0 : ℝ) ≤ (r : ℝ) ^ n := by positivity
  exact (mul_le_mul_of_nonneg_right h1 h2).trans (hC n)

variable [CompleteSpace F]

/-- **The substitution operator is analytic.** If `f` has the power series `p` on the ball of
radius `r` about `c`, then `x ↦ f ∘ x` on `C(K, E)` has the pointwise series on the ball of
radius `r` about the constant curve `c`. -/
theorem hasFPowerSeriesOnBall_compLeft (f : C(E, F)) {p : FormalMultilinearSeries ℝ E F}
    {c : E} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p c r) :
    HasFPowerSeriesOnBall (fun x : C(K, E) => f.comp x) (pointwiseSeries p)
      (ContinuousMap.const K c) r where
  r_le := hf.r_le.trans (radius_le_radius_pointwiseSeries p)
  r_pos := hf.r_pos
  hasSum := by
    intro y hy
    have hrad := (hf.r_le.trans (radius_le_radius_pointwiseSeries (K := K) p))
    have hyP : y ∈ Metric.eball (0 : C(K, E)) (pointwiseSeries (K := K) p).radius :=
      Metric.eball_subset_eball hrad hy
    have hsum : Summable fun n => ‖pointwiseSeries (K := K) p n fun _ => y‖ :=
      (pointwiseSeries (K := K) p).summable_norm_apply hyP
    obtain ⟨S, hS⟩ := hsum.of_norm
    suffices hSf : S = f.comp (ContinuousMap.const K c + y) by rw [← hSf]; exact hS
    ext k
    have h1 : HasSum (fun n => (pointwiseSeries (K := K) p n fun _ => y) k) (S k) :=
      hS.map (ContinuousMap.evalCLM ℝ k) (ContinuousMap.evalCLM ℝ k).continuous
    have hyk : y k ∈ Metric.eball (0 : E) r := by
      have hn : ‖y k‖ ≤ ‖y‖ := ContinuousMap.norm_coe_le_norm y k
      rw [Metric.mem_eball, edist_zero_right] at hy ⊢
      exact lt_of_le_of_lt (by simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_coe] using hn) hy
    have h2 : HasSum (fun n => p n fun _ => y k) (f (c + y k)) := hf.hasSum hyk
    have h3 : ∀ n, (pointwiseSeries (K := K) p n fun _ => y) k = p n fun _ => y k := fun n => rfl
    simp only [h3] at h1
    rw [h1.unique h2]
    rfl

/-- The substitution operator is analytic at every constant curve `c` where `f` is analytic. -/
theorem analyticAt_compLeft_const (f : C(E, F)) {c : E} (hf : AnalyticAt ℝ f c) :
    AnalyticAt ℝ (fun x : C(K, E) => f.comp x) (ContinuousMap.const K c) := by
  obtain ⟨p, r, hp⟩ := hf
  exact ⟨_, r, hasFPowerSeriesOnBall_compLeft f hp⟩

end

end MathlibExt.Analysis.ODE.AnalyticSubstitution
