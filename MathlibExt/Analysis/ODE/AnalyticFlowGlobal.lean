/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Order.Compact

/-!
# Analytic dependence of a flow at all times along a trajectory

Let `φ` be a jointly continuous flow (`φ 0 = id`, `φ (s + t) = φ s ∘ φ t`) on a normed space `E`,
and suppose `(t, q) ↦ φ t q` is real analytic at `(0, q)` for every `q` in a set `U`
(for an ODE flow: `AnalyticFlow.analyticAt_flow`, wherever the field is analytic). If the
trajectory `φ τ q₀`, `τ` between `0` and `T`, stays in `U`, then `(t, q) ↦ φ t q` is real analytic
at `(T, q₀)`.

Proof: the analytic points form an open set containing `{0} × K`, `K` the (compact) trajectory;
the tube lemma gives a uniform time step `δ`, and `φ (t) q = φ (t - a) (φ a q)` moves analyticity
from `(a, q₀)` to `(a + h, q₀)` for `|h| < δ`. `N` steps reach `T`.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric

namespace MathlibExt.Analysis.ODE.AnalyticFlowGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `θ T ∈ uIcc 0 T` for `θ ∈ [0, 1]`. -/
lemma smul_mem_uIcc {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (T : ℝ) : θ * T ∈ uIcc 0 T := by
  rw [← segment_eq_uIcc]
  exact ⟨1 - θ, θ, by linarith, h0, by ring, by simp⟩

/-- **The flow is analytic at every time along a trajectory inside the analytic set.** -/
theorem analyticAt_flow_of_trajectory {φ : ℝ → E → E}
    (hc : Continuous fun p : ℝ × E => φ p.1 p.2) (h00 : ∀ q, φ 0 q = q)
    (hadd : ∀ s t q, φ (s + t) q = φ s (φ t q)) {U : Set E}
    (h0 : ∀ q ∈ U, AnalyticAt ℝ (fun p : ℝ × E => φ p.1 p.2) (0, q))
    {q₀ : E} {T : ℝ} (htraj : ∀ τ ∈ uIcc 0 T, φ τ q₀ ∈ U) :
    AnalyticAt ℝ (fun p : ℝ × E => φ p.1 p.2) (T, q₀) := by
  set F : ℝ × E → E := fun p => φ p.1 p.2 with hF
  set K : Set E := (fun τ => φ τ q₀) '' uIcc 0 T
  have hK : IsCompact K := isCompact_uIcc.image (hc.comp (Continuous.prodMk_left q₀))
  have hW : IsOpen {p : ℝ × E | AnalyticAt ℝ F p} := isOpen_analyticAt ℝ F
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ {p : ℝ × E | AnalyticAt ℝ F p} := by
    rintro ⟨s, p⟩ ⟨hs, τ, hτ, rfl⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact h0 _ (htraj τ hτ)
  obtain ⟨u, v, hu, -, h0u, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu 0 (h0u rfl)
  obtain ⟨N, hN⟩ := exists_nat_gt (|T| / δ)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (abs_nonneg T) hδ.le) hN
  set h : ℝ := T / N
  have hh : |h| < δ := by
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have hstep : ∀ n : ℕ, n ≤ N → AnalyticAt ℝ F (n * h, q₀) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa [h00] using h0 q₀ (by simpa [h00] using htraj 0 (by simp))
    | succ n ih =>
      intro hn
      have ha := ih (by omega)
      set a : ℝ := n * h
      have haT : a ∈ uIcc 0 T := by
        have : a = (n / N : ℝ) * T := by simp only [a, h]; field_simp
        rw [this]
        exact smul_mem_uIcc (by positivity)
          ((div_le_one hNpos).mpr (by exact_mod_cast (Nat.le_of_succ_le hn))) T
      -- inner map `(t, q) ↦ (t - a, φ a q)`
      have hin : AnalyticAt ℝ (fun p : ℝ × E => (p.1 - a, F (a, p.2))) ((n + 1 : ℕ) * h, q₀) := by
        refine (analyticAt_fst.sub analyticAt_const).prod ?_
        exact ha.comp_of_eq ((analyticAt_const (v := a)).prod analyticAt_snd) rfl
      have hout : AnalyticAt ℝ F (((n + 1 : ℕ) * h) - a, F (a, q₀)) := by
        apply huv
        refine ⟨hball ?_, hKv ⟨a, haT, rfl⟩⟩
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
        have : ((n + 1 : ℕ) : ℝ) * h - a = h := by simp only [a]; push_cast; ring
        rw [this]; exact hh
      have hcomp := hout.comp_of_eq hin rfl
      refine hcomp.congr (Eventually.of_forall fun p => ?_)
      simp only [Function.comp_apply, F]
      rw [← hadd]; congr 1; ring
  have := hstep N le_rfl
  have hT : (N : ℝ) * h = T := by simp only [h]; field_simp
  rwa [hT] at this

end MathlibExt.Analysis.ODE.AnalyticFlowGlobal
