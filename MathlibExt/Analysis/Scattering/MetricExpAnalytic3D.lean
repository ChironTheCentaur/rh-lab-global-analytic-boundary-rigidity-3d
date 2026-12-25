/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncAnalytic3D
public import MathlibExt.Analysis.Scattering.MetricExpDiffeo3D

/-!
# The exponential map of an analytic metric is an analytic diffeomorphism (BR2-global, rung 3a)

For a cometric `G = g⁻¹` on `ℝ³` that is real analytic on an open set `U ⊆ closedBall 0 R`, the
polar exponential map `metricExp p` (`MetricExpDiffeo3D`) is real analytic on its whole domain
`metricExpDomain p U`, origin included, and on a simple domain its inverse is real analytic on `U`.

* `analyticAt_lowFlow`, `analyticAt_lowFlow_of_trajectory`: the low-energy geodesic flow (the flow
  of `H + 1/2`, used for `exp_p` near `0`) is analytic in `(t, q)`, the instance of
  `AnalyticFlow` / `AnalyticFlowGlobal` for `lowHam`;
* `analyticAt_metricExp_zero`: `exp_p` is analytic at `0` if `G` is analytic at `p`;
* `analyticAt_metricExp`: `exp_p` is analytic at `ξ ≠ 0` if `G` is analytic along the unit
  geodesic from `(p, ξ / N(ξ))` up to time `N(ξ)` and that segment stays in the open ball;
* `analyticOnNhd_metricExp`: `exp_p` is analytic on `metricExpDomain p U` if `G` is analytic on `U`;
* `analyticOnNhd_metricExp_symm`: under the hypotheses of `bijOn_metricExp_expDomain` (no conjugate
  points, convexity, non-trapping, simple connectivity) the inverse `exp_p⁻¹ : U → D_p` is analytic
  on `U` (Mathlib's analytic inverse function theorem `OpenPartialHomeomorph.analyticAt_symm'`).

This is the input for the global step of real-analytic boundary rigidity (Lassas–Sharafutdinov–
Uhlmann 2003): the candidate isometry `exp^g ∘ L ∘ (exp^ĝ)⁻¹` is analytic. Known mathematics; this
file is a formalization only.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.MetricExpAnalytic3D

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.BncAnalytic3D

noncomputable section

local notation "E3" => Ed 3
local notation "P3" => Phase 3

variable {G : E3 → E3 →L[ℝ] E3}

lemma analyticAt_lowHam {q : P3} (hGa : AnalyticAt ℝ G q.1) : AnalyticAt ℝ (lowHam G) q :=
  (analyticAt_metricHam hGa).add analyticAt_const

variable (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG in
/-- The cut-off low-energy field is analytic inside the ball and on the band, where `G` is. -/
theorem analyticAt_lowCutoffField {q : P3} (hGa : AnalyticAt ℝ G q.1) (hq : ‖q.1‖ < R)
    (hH : lowHam G q ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    AnalyticAt ℝ (hamCutoffField (lowHam G) hR) q := by
  have hcont : Continuous (lowHam G) := (contDiff_lowHam hG).continuous
  have hopen : IsOpen ({z : P3 | ‖z.1‖ < R} ∩ lowHam G ⁻¹' Ioo (3 / 8 : ℝ) (5 / 8)) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_Ioo.preimage hcont)
  have hev : hamField (lowHam G) =ᶠ[𝓝 q] hamCutoffField (lowHam G) hR := by
    filter_upwards [hopen.mem_nhds ⟨hq, hH⟩] with z hz
    exact (hamCutoffField_eq_field _ hR hz.1.le (Ioo_subset_Icc_self hz.2)).symm
  exact (analyticAt_hamField (analyticAt_lowHam hGa)).congr hev

/-- The cut-off low-energy field as a continuous map. -/
def lowFieldC : C(P3, P3) :=
  ⟨hamCutoffField (lowHam G) hR, (contDiff_hamCutoffField (contDiff_lowHam hG) hR).continuous⟩

lemma continuous_lowFlow : Continuous fun p : ℝ × P3 => lowFlow hG hR p.1 p.2 :=
  (hamFlow_contDiff (contDiff_lowHam hG) hR (isCoerciveOn_lowHam hG R) 0).continuous.comp
    continuous_swap

/-- **The low-energy flow is analytic at `t = 0`** wherever `G` is, in the ball, on the band. -/
theorem analyticAt_lowFlow {q₀ : P3} (hGa : AnalyticAt ℝ G q₀.1) (hq : ‖q₀.1‖ < R)
    (hH : lowHam G q₀ ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    AnalyticAt ℝ (fun p : ℝ × P3 => lowFlow hG hR p.1 p.2) (0, q₀) := by
  refine MathlibExt.Analysis.ODE.AnalyticFlow.analyticAt_flow (lowFieldC hG hR)
    (analyticAt_lowCutoffField hG hR hGa hq hH) (fun t q => lowFlow hG hR t q)
    (continuous_lowFlow hG hR) (fun q => hamFlow_zero _ _ _ q) ?_
  intro t q
  exact hamFlow_hasDerivAt (contDiff_lowHam hG) hR (isCoerciveOn_lowHam hG R) q t

/-- **The low-energy flow is analytic at every time `T`** along a trajectory that stays in the
ball over points where `G` is analytic. -/
theorem analyticAt_lowFlow_of_trajectory {q₀ : P3} {T : ℝ}
    (hGa : ∀ τ ∈ uIcc 0 T, AnalyticAt ℝ G (lowFlow hG hR τ q₀).1)
    (hq : ∀ τ ∈ uIcc 0 T, ‖(lowFlow hG hR τ q₀).1‖ < R)
    (hH : lowHam G q₀ ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    AnalyticAt ℝ (fun p : ℝ × P3 => lowFlow hG hR p.1 p.2) (T, q₀) := by
  refine MathlibExt.Analysis.ODE.AnalyticFlowGlobal.analyticAt_flow_of_trajectory
    (continuous_lowFlow hG hR) (fun q => hamFlow_zero _ _ _ q)
    (fun s t q => hamFlow_add _ _ _ s t q)
    (U := {q : P3 | AnalyticAt ℝ G q.1 ∧ ‖q.1‖ < R ∧ lowHam G q ∈ Ioo (3 / 8 : ℝ) (5 / 8)})
    (fun q hq => analyticAt_lowFlow hG hR hq.1 hq.2.1 hq.2.2) (fun τ hτ => ?_)
  refine ⟨hGa τ hτ, hq τ hτ, ?_⟩
  change lowHam G (hamFlow _ hR _ τ q₀) ∈ _
  rw [hamFlow_ham (contDiff_lowHam hG) hR (isCoerciveOn_lowHam hG R) q₀ τ]; exact hH

/-! ## `exp_p` at the origin -/

/-- **`exp_p` is analytic at the origin** if `G` is analytic at `p`, `|p| < R`. -/
theorem analyticAt_metricExp_zero {p : E3} (hGa : AnalyticAt ℝ G p) (hp : ‖p‖ < R) :
    AnalyticAt ℝ (metricExp hG hR p) 0 := by
  have hH : lowHam G (p, 0) ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
    simp only [lowHam, metricHam, map_zero, inner_zero_left]; norm_num
  have hF := analyticAt_lowFlow_of_trajectory hG hR (q₀ := (p, 0)) (T := 1)
    (fun τ _ => by rw [lowFlow_zero_momentum]; exact hGa)
    (fun τ _ => by rw [lowFlow_zero_momentum]; exact hp) hH
  have hin : AnalyticAt ℝ (fun ξ : E3 => ((1 : ℝ), ((p, ξ) : P3))) 0 :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hc : AnalyticAt ℝ (fun ξ : E3 => lowFlow hG hR 1 (p, ξ)) 0 :=
    hF.comp_of_eq hin (by simp)
  have h1 : AnalyticAt ℝ (fun ξ : E3 => (lowFlow hG hR 1 (p, ξ)).1) 0 :=
    analyticAt_fst.comp_of_eq hc rfl
  exact h1.congr (metricExp_eventuallyEq_lowFlow hG hR hp).symm

/-! ## `exp_p` away from the origin -/

lemma analyticAt_inner_cometric (p ξ : E3) :
    AnalyticAt ℝ (fun ξ : E3 => ⟪ξ, G p ξ⟫) ξ := by
  have h := analyticAt_bilin (innerSL ℝ) (analyticAt_id (z := ξ))
    (analyticAt_clm (G p) analyticAt_id)
  exact h.congr (Eventually.of_forall fun z => innerSL_apply_apply ℝ _ _)

include hG in
lemma analyticAt_metricNorm (p : E3) {ξ : E3} (hξ : ξ ≠ 0) :
    AnalyticAt ℝ (metricNorm G p) ξ := by
  have hpos := hG.pos p ξ hξ
  have hl := ((analyticAt_log hpos).comp_of_eq (analyticAt_inner_cometric p ξ) rfl).mul
    (analyticAt_const (v := (1 / 2 : ℝ)))
  have he := analyticAt_rexp.comp_of_eq hl rfl
  have hev : (fun z : E3 => Real.exp (Real.log ⟪z, G p z⟫ * (1 / 2))) =ᶠ[𝓝 ξ] metricNorm G p := by
    have hU : IsOpen {z : E3 | 0 < ⟪z, G p z⟫} :=
      isOpen_lt continuous_const (contDiff_inner_cometric p).continuous
    filter_upwards [hU.mem_nhds hpos] with z hz
    change Real.exp (Real.log ⟪z, G p z⟫ * (1 / 2)) = Real.sqrt ⟪z, G p z⟫
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz]
  exact he.congr hev

include hG in
lemma analyticAt_metricDir (p : E3) {ξ : E3} (hξ : ξ ≠ 0) :
    AnalyticAt ℝ (metricDir G p) ξ :=
  ((analyticAt_metricNorm hG p hξ).inv (metricNorm_pos hG hξ).ne').smul analyticAt_id

/-- **`exp_p` is analytic at `ξ ≠ 0`** if `G` is analytic along the unit geodesic from
`(p, ξ / N(ξ))` up to time `N(ξ)` and that segment stays in the open ball. -/
theorem analyticAt_metricExp {p ξ : E3} (hξ : ξ ≠ 0)
    (hGa : ∀ s ∈ Icc 0 (metricNorm G p ξ),
      AnalyticAt ℝ G (metricFlow hG hR s (p, metricDir G p ξ)).1)
    (hq : ∀ s ∈ Icc 0 (metricNorm G p ξ), ‖(metricFlow hG hR s (p, metricDir G p ξ)).1‖ < R) :
    AnalyticAt ℝ (metricExp hG hR p) ξ := by
  have hN := metricNorm_pos hG (p := p) hξ
  rw [← uIcc_of_le hN.le] at hGa hq
  have hH : metricHam G (p, metricDir G p ξ) ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_metricDir hG hξ]; norm_num
  have hF := analyticAt_metricFlow_of_trajectory hG hR hGa hq hH
  have hin : AnalyticAt ℝ (fun z : E3 => (metricNorm G p z, ((p, metricDir G p z) : P3))) ξ :=
    (analyticAt_metricNorm hG p hξ).prod (analyticAt_const.prod (analyticAt_metricDir hG p hξ))
  have hc : AnalyticAt ℝ (fun z : E3 => metricFlow hG hR (metricNorm G p z) (p, metricDir G p z))
      ξ := hF.comp_of_eq hin rfl
  exact analyticAt_fst.comp_of_eq hc rfl

/-! ## `exp_p` on its domain, and its inverse -/

include hR in
/-- The unit geodesic of a domain point stays in `U` up to time `N(ξ)`. -/
lemma metricFlow_mem_of_mem_polarDomain {U : Set E3} {p ξ : E3} (hp : p ∈ U)
    (hξ : ξ ∈ metricPolarDomain hG hR p U) {s : ℝ} (hs : s ∈ Icc 0 (metricNorm G p ξ)) :
    (metricFlow hG hR s (p, metricDir G p ξ)).1 ∈ U := by
  have hN := metricNorm_pos hG (p := p) hξ.1
  rcases hs.1.eq_or_lt with h0 | hpos
  · rw [← h0, metricFlow_zero]; exact hp
  · have hu : s / metricNorm G p ξ ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos hpos hN, (div_le_one hN).2 hs.2⟩
    have h := hξ.2 _ hu
    rwa [metricExp_smul hG hR p ξ hu.1, div_mul_cancel₀ _ hN.ne'] at h

/-- **`exp_p` is analytic on its whole domain** if `G` is analytic on the open `U`. -/
theorem analyticOnNhd_metricExp {U : Set E3} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R)
    (hGa : AnalyticOnNhd ℝ G U) {p : E3} (hp : p ∈ U) :
    AnalyticOnNhd ℝ (metricExp hG hR p) (metricExpDomain hG hR p U) := by
  have hpR := norm_lt_of_mem_open_subset hR hUo hUb hp
  rintro ξ (rfl | hξ)
  · exact analyticAt_metricExp_zero hG hR (hGa p hp) hpR
  · have hmem := fun s hs => metricFlow_mem_of_mem_polarDomain hG hR hp hξ (s := s) hs
    exact analyticAt_metricExp hG hR hξ.1 (fun s hs => hGa _ (hmem s hs))
      (fun s hs => norm_lt_of_mem_open_subset hR hUo hUb (hmem s hs))

/-- **The inverse of `exp_p` is analytic on `U`.** Under the hypotheses of
`bijOn_metricExp_expDomain` and analyticity of `G` on `U`, `exp_p : D_p → U` is a real-analytic
diffeomorphism. -/
theorem analyticOnNhd_metricExp_symm {U : Set E3} {T : ℝ} (hUo : IsOpen U)
    (hUb : U ⊆ closedBall 0 R) (hUs : IsSimplyConnected U)
    (hconj : MetricNoConjugatePointsOn hG hR U) (hconv : IsMetricPolarConvexOn hG hR U)
    (hNT : IsMetricNonTrappingOn hG hR U T) (hGa : AnalyticOnNhd ℝ G U) {p : E3} (hp : p ∈ U) :
    AnalyticOnNhd ℝ (invFunOn (metricExp hG hR p) (metricExpDomain hG hR p U)) U := by
  have hpR := norm_lt_of_mem_open_subset hR hUo hUb hp
  have hB := bijOn_metricExp_expDomain hG hR hUo hUb hUs hconj hconv hNT hp
  have hD := isOpen_metricExpDomain hG hR hUo hp hpR
  have hA := analyticOnNhd_metricExp hG hR hUo hUb hGa hp
  intro y hy
  set v := invFunOn (metricExp hG hR p) (metricExpDomain hG hR p U) y
  have hv : v ∈ metricExpDomain hG hR p U := hB.surjOn.mapsTo_invFunOn hy
  have hfv : metricExp hG hR p v = y := hB.surjOn.rightInvOn_invFunOn hy
  obtain ⟨f', hf'⟩ := exists_hasStrictFDerivAt_metricExp hG hR hconj hp hpR v hv
  have hcd : ContDiffAt ℝ 1 (metricExp hG hR p) v := (hA v hv).contDiffAt.of_le le_top
  have hn0 : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := by norm_num
  have hf'' := hf'.hasFDerivAt
  set e := hcd.toOpenPartialHomeomorph (metricExp hG hR p) hf'' hn0
  have hsrc0 : v ∈ e.source := hcd.mem_toOpenPartialHomeomorph_source hf'' hn0
  have hsymm : AnalyticAt ℝ e.symm (e v) :=
    e.analyticAt_symm' hsrc0 (hA v hv) hf''.fderiv
  change AnalyticAt ℝ e.symm (metricExp hG hR p v) at hsymm
  rw [hfv] at hsymm
  refine hsymm.congr ?_
  -- near `y`, the global inverse agrees with the local inverse
  have hsrc : e.source ∩ metricExpDomain hG hR p U ∈ 𝓝 v :=
    inter_mem (e.open_source.mem_nhds hsrc0) (hD.mem_nhds hv)
  have hmap : e '' (e.source ∩ metricExpDomain hG hR p U) ∈ 𝓝 y := by
    rw [← hfv]
    exact e.image_mem_nhds hsrc0 hsrc
  filter_upwards [hmap] with z hz
  obtain ⟨w, ⟨hws, hwD⟩, rfl⟩ := hz
  have hwe : e w = metricExp hG hR p w := rfl
  rw [e.left_inv hws, hwe, hB.injOn.leftInvOn_invFunOn hwD]

end

end MathlibExt.Analysis.Scattering.MetricExpAnalytic3D
