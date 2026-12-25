/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Analytic continuation of a pulled-back metric (BR2-global, rung 3c, piece 1)

For an operator field `g : E → E →L[ℝ] E` (a metric) and a map `Φ : E → E`, the pulled-back
quadratic form is `pullQuad Φ g x u = ⟪g (Φ x) (DΦ(x) u), DΦ(x) u⟫`. If `Φ, Ψ` are real analytic
on a connected open set `W`, `g` is analytic along `Φ(W)` and `ĝ` along `Ψ(W)`, and the two
pulled-back forms agree near one point of `W`, they agree on all of `W`
(`pullQuad_eqOn_of_eventuallyEq`, the identity theorem
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` applied for each fixed `u`).

With `Ψ = id` (`pullQuad_id`) this is the last step of real-analytic boundary rigidity: once
`Φ^*g = ĝ` near the boundary, it holds on the whole connected interior where both sides are
analytic. Known mathematics; formalization only.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.PullbackContinuation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The quadratic form of `Φ^*g` at `x`: `⟪g (Φ x) (DΦ(x) u), DΦ(x) u⟫`. -/
noncomputable def pullQuad (Φ : E → E) (g : E → E →L[ℝ] E) (x u : E) : ℝ :=
  ⟪g (Φ x) (fderiv ℝ Φ x u), fderiv ℝ Φ x u⟫

omit [CompleteSpace E] in
@[simp] lemma pullQuad_id (g : E → E →L[ℝ] E) (x u : E) : pullQuad id g x u = ⟪g x u, u⟫ := by
  simp [pullQuad]

/-- The pulled-back form is analytic in `x` wherever `Φ` is analytic near `x` and `g` is analytic
at `Φ x`. -/
lemma analyticAt_pullQuad {Φ : E → E} {g : E → E →L[ℝ] E} {W : Set E}
    (hΦ : AnalyticOnNhd ℝ Φ W) {x : E} (hx : x ∈ W) (hg : AnalyticAt ℝ g (Φ x)) (u : E) :
    AnalyticAt ℝ (fun z => pullQuad Φ g z u) x := by
  have hD : AnalyticAt ℝ (fun z => fderiv ℝ Φ z u) x :=
    ((ContinuousLinearMap.apply ℝ E u).analyticAt _).comp_of_eq (hΦ.fderiv x hx) rfl
  have hgΦ : AnalyticAt ℝ (fun z => g (Φ z)) x := hg.comp_of_eq (hΦ x hx) rfl
  have happ : AnalyticAt ℝ (fun z => g (Φ z) (fderiv ℝ Φ z u)) x :=
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).analyticAt_bilinear _).comp_of_eq (hgΦ.prod hD) rfl
  have hin := ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).analyticAt_bilinear _).comp_of_eq
    (happ.prod hD) rfl
  exact hin.congr (Eventually.of_forall fun z => by
    simp only [Function.comp_apply, pullQuad]; exact innerSL_apply_apply ℝ _ _)

/-- **Analytic continuation of a metric identity.** On a connected open `W` where `Φ, Ψ` are
analytic and `g`, `ĝ` are analytic along `Φ(W)`, `Ψ(W)`: if `Ψ^*ĝ = Φ^*g` near one point of `W`,
then `Ψ^*ĝ = Φ^*g` on all of `W`. -/
theorem pullQuad_eqOn_of_eventuallyEq {W : Set E} (hWc : IsPreconnected W) {Φ Ψ : E → E}
    {g gh : E → E →L[ℝ] E} (hΦ : AnalyticOnNhd ℝ Φ W) (hΨ : AnalyticOnNhd ℝ Ψ W)
    (hg : ∀ x ∈ W, AnalyticAt ℝ g (Φ x)) (hgh : ∀ x ∈ W, AnalyticAt ℝ gh (Ψ x)) {p : E}
    (hp : p ∈ W) (hloc : ∀ᶠ x in 𝓝 p, ∀ u, pullQuad Ψ gh x u = pullQuad Φ g x u) :
    ∀ x ∈ W, ∀ u, pullQuad Ψ gh x u = pullQuad Φ g x u := by
  intro x hx u
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => analyticAt_pullQuad hΨ hz (hgh z hz) u)
    (fun z hz => analyticAt_pullQuad hΦ hz (hg z hz) u) hWc hp (hloc.mono fun z h => h u) hx

/-- **The form used for rigidity:** `ĝ = Φ^*g` near `p` ⇒ on all of `W`. -/
theorem metric_eq_pullQuad_on_of_eventuallyEq {W : Set E} (hWc : IsPreconnected W) {Φ : E → E}
    {g gh : E → E →L[ℝ] E} (hΦ : AnalyticOnNhd ℝ Φ W)
    (hg : ∀ x ∈ W, AnalyticAt ℝ g (Φ x)) (hgh : AnalyticOnNhd ℝ gh W) {p : E} (hp : p ∈ W)
    (hloc : ∀ᶠ x in 𝓝 p, ∀ u, ⟪gh x u, u⟫ = pullQuad Φ g x u) :
    ∀ x ∈ W, ∀ u, ⟪gh x u, u⟫ = pullQuad Φ g x u := by
  have hid : AnalyticOnNhd ℝ (id : E → E) W := fun z _ => analyticAt_id
  intro x hx u
  have h := pullQuad_eqOn_of_eventuallyEq hWc hΦ hid hg (fun z hz => hgh z hz) hp
    (hloc.mono fun z h u => by rw [pullQuad_id]; exact h u) x hx u
  rwa [pullQuad_id] at h

end MathlibExt.Analysis.Scattering.PullbackContinuation
