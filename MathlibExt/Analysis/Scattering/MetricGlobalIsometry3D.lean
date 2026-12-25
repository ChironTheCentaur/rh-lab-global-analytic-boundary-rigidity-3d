/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricExpAnalytic3D
public import MathlibExt.Analysis.Scattering.MetricIsometryFlow
public import MathlibExt.Analysis.Scattering.PullbackContinuation

/-!
# A local isometry of analytic metrics extends along the exponential map (BR2-global, rung 3c-2)

Let `ĝ` (cometric `Ĝ`) be real analytic on an open `Û ⊆ closedBall 0 R` on which it is simple, and
`g` (cometric `G`) real analytic on an open `U ⊆ closedBall 0 R`. Let `Ψ` be a `C²` local isometry
near `p ∈ Û`: `ĝ = Ψ^*g` on an open `V ∋ p`, with `Ψ p ∈ U`. Put

  `λ ζ = g(Ψ p) (DΨ(p) (Ĝ(p) ζ))`  (the cotangent lift at `p`, linear in `ζ`),
  `Φ x = exp^g_{Ψ p} (λ ((exp^ĝ_p)⁻¹ x))`.

Then on the region `W` of points `x ∈ Û` whose `ĝ`-geodesic from `p` corresponds under `λ` to a
`g`-geodesic from `Ψ p` that stays in `U` (`isoRegion`), `ĝ = Φ^*g` (`metric_eq_pullQuad_isoMap`).

The region is chosen so that no hypothesis about where `exp^g ∘ λ` lands is needed: `W` is the
image under `exp^ĝ_p` of the star-shaped set `D̂_p ∩ λ⁻¹ D_{Ψ p}`, hence connected; `Φ` is
analytic there (rung 3a); `Φ = Ψ` near `p` (rung 3b, isometries commute with `exp`); so
`ĝ = Φ^*g` near `p`, and the identity theorem (rung 3c-1) carries it over `W`.
When the exponential domains correspond (`λ D̂_p ⊆ D_{Ψ p}`), `W = Û` (`isoRegion_eq`).

Known mathematics (the analytic continuation step of Lassas–Sharafutdinov–Uhlmann 2003);
formalization only.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricExpAnalytic3D
  MathlibExt.Analysis.Scattering.MetricIsometryFlow
  MathlibExt.Analysis.Scattering.PullbackContinuation
  MathlibExt.Analysis.Scattering.BncAnalytic3D

noncomputable section

local notation "E3" => Ed 3

/-- The cotangent lift at `p` as a continuous linear map: `ζ ↦ g(Ψ p) (DΨ(p) (Ĝ(p) ζ))`. -/
def liftL (Gh g : E3 → E3 →L[ℝ] E3) (Ψ : E3 → E3) (p : E3) : E3 →L[ℝ] E3 :=
  (g (Ψ p)).comp ((fderiv ℝ Ψ p).comp (Gh p))

lemma liftL_apply (Gh g : E3 → E3 →L[ℝ] E3) (Ψ : E3 → E3) (p ζ : E3) :
    liftL Gh g Ψ p ζ = (coLift Gh g Ψ (p, ζ)).2 := rfl

variable {G g Gh gh : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ}
  (hR : 0 < R)

/-- The region of `Û` reached through geodesics from `p` that `λ` sends to `g`-geodesics in `U`. -/
def isoRegion (Ψ : E3 → E3) (p : E3) (Uh U : Set E3) : Set E3 :=
  {x | x ∈ Uh ∧ liftL Gh g Ψ p (invFunOn (metricExp hGh hR p) (metricExpDomain hGh hR p Uh) x) ∈
    metricExpDomain hG hR (Ψ p) U}

/-- The candidate global isometry `Φ = exp^g_{Ψ p} ∘ λ ∘ (exp^ĝ_p)⁻¹`. -/
def isoMap (Ψ : E3 → E3) (p : E3) (Uh : Set E3) (x : E3) : E3 :=
  metricExp hG hR (Ψ p)
    (liftL Gh g Ψ p (invFunOn (metricExp hGh hR p) (metricExpDomain hGh hR p Uh) x))

include hGh in
/-- Short geodesics from `p` stay in any neighbourhood of `p`. -/
lemma exists_flow_mem_of_small {p : E3} (hp : ‖p‖ < R) {O : Set E3} (hO : O ∈ 𝓝 p) :
    ∃ δ > 0, ∀ ζ : E3, ‖ζ‖ < δ → ζ ≠ 0 → ∀ s ∈ Icc 0 (metricNorm Gh p ζ),
      (metricFlow hGh hR s (p, metricDir Gh p ζ)).1 ∈ O := by
  have hc := (continuous_metricExp hGh hR hp).continuousAt (x := (0 : E3))
  rw [ContinuousAt, metricExp_zero] at hc
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (hc hO)
  refine ⟨δ, hδ, fun ζ hζ hζ0 s hs => ?_⟩
  have hN := metricNorm_pos hGh (p := p) hζ0
  rcases hs.1.eq_or_lt with h0 | hpos
  · rw [← h0, metricFlow_zero]; exact mem_of_mem_nhds hO
  · have hu : 0 < s / metricNorm Gh p ζ := div_pos hpos hN
    have hu1 : s / metricNorm Gh p ζ ≤ 1 := (div_le_one hN).2 hs.2
    have hmem : (s / metricNorm Gh p ζ) • ζ ∈ ball (0 : E3) δ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hu.le]
      calc s / metricNorm Gh p ζ * ‖ζ‖ ≤ 1 * ‖ζ‖ := by gcongr
        _ < δ := by rwa [one_mul]
    have h := hsub hmem
    simp only [mem_preimage] at h
    rwa [metricExp_smul hGh hR p ζ hu, div_mul_cancel₀ _ hN.ne'] at h

variable (hg : IsCometric g) (hgh : IsCometric gh)
  (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3)
  (hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ E3)
  (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ E3)
  (hGhgh : ∀ x, (Gh x).comp (gh x) = ContinuousLinearMap.id ℝ E3)

include hG hg hGh hgh hgG hGg hghGh hGhgh in
/-- **`Φ = Ψ` near `p`:** the candidate isometry agrees with the local isometry near `p`. -/
theorem isoMap_eventuallyEq {Uh : Set E3} {T : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R)
    (hUhs : IsSimplyConnected Uh) (hconj : MetricNoConjugatePointsOn hGh hR Uh)
    (hconv : IsMetricPolarConvexOn hGh hR Uh) (hNT : IsMetricNonTrappingOn hGh hR Uh T)
    {p : E3} (hp : p ∈ Uh) {Ψ : E3 → E3} {V : Set E3} (hVo : IsOpen V) (hpV : p ∈ V)
    (hΨ : ∀ y ∈ V, ContDiffAt ℝ 2 Ψ y)
    (hpb : ∀ y ∈ V, ∀ u u' : E3, ⟪gh y u, u'⟫ = ⟪g (Ψ y) (fderiv ℝ Ψ y u), fderiv ℝ Ψ y u'⟫)
    (hΨR : ‖Ψ p‖ < R) :
    isoMap hG hGh hR (g := g) Ψ p Uh =ᶠ[𝓝 p] Ψ := by
  have hpR := norm_lt_of_mem_open_subset hR hUho hUhb hp
  have hB := bijOn_metricExp_expDomain hGh hR hUho hUhb hUhs hconj hconv hNT hp
  set inv := invFunOn (metricExp hGh hR p) (metricExpDomain hGh hR p Uh) with hinv
  have hinvc : ContinuousAt inv p :=
    ((contDiffOn_metricExp_symm hGh hR hUho hUhb hUhs hconj hconv hNT hp le_rfl).continuousOn.mono
      subset_rfl).continuousAt (hUho.mem_nhds hp)
  have hinv0 : inv p = 0 := by
    have h0 : (0 : E3) ∈ metricExpDomain hGh hR p Uh := mem_insert _ _
    have := hB.injOn.leftInvOn_invFunOn h0
    rwa [metricExp_zero] at this
  -- a neighbourhood of `p` inside `V`, the ball, and `Ψ⁻¹` of the ball
  have hΨc : ContinuousAt Ψ p := (hΨ p hpV).continuousAt
  set O : Set E3 := V ∩ {y | ‖y‖ < R} ∩ Ψ ⁻¹' {z | ‖z‖ < R} with hOdef
  have hO : O ∈ 𝓝 p := inter_mem (inter_mem (hVo.mem_nhds hpV)
    ((isOpen_lt continuous_norm continuous_const).mem_nhds hpR))
    (hΨc.preimage_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hΨR))
  obtain ⟨δ, hδ, hflow⟩ := exists_flow_mem_of_small hGh hR hpR hO
  have hsmall : ∀ᶠ x in 𝓝 p, inv x ∈ ball (0 : E3) δ := by
    have := hinvc.preimage_mem_nhds (by rw [hinv0]; exact ball_mem_nhds _ hδ)
    exact this
  filter_upwards [hsmall, hUho.mem_nhds hp] with x hx hxU
  have hxe : metricExp hGh hR p (inv x) = x := hB.surjOn.rightInvOn_invFunOn hxU
  simp only [isoMap, ← hinv]
  by_cases hz : inv x = 0
  · rw [hz, map_zero, metricExp_zero, ← hxe, hz, metricExp_zero]
  · have hζ : ‖inv x‖ < δ := by simpa using hx
    have hm := hflow (inv x) hζ hz
    have h := map_metricExp hGh hgh hG hg hghGh hGhgh hgG hGg hVo hΨ hpb hR hz
      (fun s hs => (hm s hs).1.1) (fun s hs => (hm s hs).1.2.le) (fun s hs => (hm s hs).2.le)
    rw [hxe] at h
    rw [h, liftL_apply]

include hG hg hGh hgh hgG hGg hghGh hGhgh in
/-- **Global isometry by analytic continuation.** On the connected region `isoRegion` of `Û`,
`ĝ = Φ^*g` for `Φ = exp^g_{Ψ p} ∘ λ ∘ (exp^ĝ_p)⁻¹`, given only: `ĝ` analytic and simple on `Û`,
`g` analytic on `U`, and `ĝ = Ψ^*g` near `p` for a `C²` map `Ψ` with `Ψ p ∈ U`. -/
theorem metric_eq_pullQuad_isoMap {Uh U : Set E3} {T : ℝ} (hUho : IsOpen Uh)
    (hUhb : Uh ⊆ closedBall 0 R) (hUhs : IsSimplyConnected Uh)
    (hconj : MetricNoConjugatePointsOn hGh hR Uh) (hconv : IsMetricPolarConvexOn hGh hR Uh)
    (hNT : IsMetricNonTrappingOn hGh hR Uh T) (hgha : AnalyticOnNhd ℝ gh Uh)
    (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R) (hga : AnalyticOnNhd ℝ g U)
    {p : E3} (hp : p ∈ Uh) {Ψ : E3 → E3} {V : Set E3} (hVo : IsOpen V) (hpV : p ∈ V)
    (hΨ : ∀ y ∈ V, ContDiffAt ℝ 2 Ψ y)
    (hpb : ∀ y ∈ V, ∀ u u' : E3, ⟪gh y u, u'⟫ = ⟪g (Ψ y) (fderiv ℝ Ψ y u), fderiv ℝ Ψ y u'⟫)
    (hΨU : Ψ p ∈ U) :
    p ∈ isoRegion hG hGh hR (g := g) Ψ p Uh U ∧ IsOpen (isoRegion hG hGh hR (g := g) Ψ p Uh U) ∧
      ∀ x ∈ isoRegion hG hGh hR (g := g) Ψ p Uh U, ∀ u : E3,
        ⟪gh x u, u⟫ = pullQuad (isoMap hG hGh hR (g := g) Ψ p Uh) g x u := by
  have hpR := norm_lt_of_mem_open_subset hR hUho hUhb hp
  have hΨR := norm_lt_of_mem_open_subset hR hUo hUb hΨU
  have hB := bijOn_metricExp_expDomain hGh hR hUho hUhb hUhs hconj hconv hNT hp
  set inv := invFunOn (metricExp hGh hR p) (metricExpDomain hGh hR p Uh) with hinv
  set L := liftL Gh g Ψ p with hL
  set Dh := metricExpDomain hGh hR p Uh with hDh
  set D := metricExpDomain hG hR (Ψ p) U with hD
  set W := isoRegion hG hGh hR (g := g) Ψ p Uh U with hW
  have hinvc : ContinuousOn inv Uh :=
    (contDiffOn_metricExp_symm hGh hR hUho hUhb hUhs hconj hconv hNT hp le_rfl).continuousOn
  have hinv0 : inv p = 0 := by
    have := hB.injOn.leftInvOn_invFunOn (mem_insert (0 : E3) _)
    rwa [metricExp_zero] at this
  have hDo : IsOpen D := isOpen_metricExpDomain hG hR hUo hΨU hΨR
  -- `W` is open, contains `p`, and is preconnected
  have hpW : p ∈ W := ⟨hp, by
    change L (inv p) ∈ D
    rw [hinv0, map_zero]; exact mem_insert _ _⟩
  have hWo : IsOpen W := hinvc.isOpen_inter_preimage hUho (hDo.preimage L.continuous)
  have hWimg : W = metricExp hGh hR p '' (Dh ∩ L ⁻¹' D) := by
    ext x; constructor
    · rintro ⟨hxU, hxD⟩
      exact ⟨inv x, ⟨hB.surjOn.mapsTo_invFunOn hxU, hxD⟩, hB.surjOn.rightInvOn_invFunOn hxU⟩
    · rintro ⟨ζ, ⟨hζ, hζD⟩, rfl⟩
      refine ⟨hB.mapsTo hζ, ?_⟩
      have h1 := hB.injOn.leftInvOn_invFunOn hζ
      change L (invFunOn (metricExp hGh hR p) Dh (metricExp hGh hR p ζ)) ∈ D
      rw [h1]; exact hζD
  have hWc : IsPreconnected W := by
    rw [hWimg]
    have hS : StarConvex ℝ 0 (Dh ∩ L ⁻¹' D) :=
      (starConvex_metricExpDomain hGh hR p Uh).inter
        (StarConvex.linear_preimage (L : E3 →ₗ[ℝ] E3)
          (by simpa using starConvex_metricExpDomain hG hR (Ψ p) U))
    have h0 : (0 : E3) ∈ Dh ∩ L ⁻¹' D := ⟨mem_insert _ _, by
      change L 0 ∈ D; rw [map_zero]; exact mem_insert _ _⟩
    exact (hS.isPathConnected h0).isConnected.isPreconnected.image _
      (continuous_metricExp hGh hR hpR).continuousOn
  -- analyticity
  have hGha : AnalyticOnNhd ℝ Gh Uh := fun x hx => analyticAt_of_comp_eq_id hghGh (hgha x hx)
  have hGa : AnalyticOnNhd ℝ G U := fun x hx => analyticAt_of_comp_eq_id hgG (hga x hx)
  have hinva := analyticOnNhd_metricExp_symm hGh hR hUho hUhb hUhs hconj hconv hNT hGha hp
  have hexpa := analyticOnNhd_metricExp hG hR hUo hUb hGa hΨU
  have hΦa : AnalyticOnNhd ℝ (isoMap hG hGh hR (g := g) Ψ p Uh) W := fun x hx =>
    (hexpa _ hx.2).comp_of_eq ((L.analyticAt _).comp_of_eq (hinva x hx.1) rfl) rfl
  have hgΦ : ∀ x ∈ W, AnalyticAt ℝ g (isoMap hG hGh hR (g := g) Ψ p Uh x) := fun x hx =>
    hga _ (mapsTo_metricExp_expDomain hG hR hΨU hx.2)
  -- local agreement near `p`, from `Φ = Ψ` near `p` and `ĝ = Ψ^*g` on `V`
  have hEq := isoMap_eventuallyEq hG hGh hR hg hgh hgG hGg hghGh hGhgh hUho hUhb hUhs hconj hconv
    hNT hp hVo hpV hΨ hpb hΨR
  have hloc : ∀ᶠ x in 𝓝 p, ∀ u,
      ⟪gh x u, u⟫ = pullQuad (isoMap hG hGh hR (g := g) Ψ p Uh) g x u := by
    filter_upwards [hEq.eventuallyEq_nhds, hEq, hVo.mem_nhds hpV] with x hx hx0 hxV u
    rw [pullQuad, hx.fderiv_eq, hx0, hpb x hxV, real_inner_comm]
  refine ⟨hpW, hWo, ?_⟩
  exact metric_eq_pullQuad_on_of_eventuallyEq hWc hΦa hgΦ (fun x hx => hgha x hx.1) hpW hloc

/-- When the exponential domains correspond, the region is all of `Û`. -/
lemma isoRegion_eq {Ψ : E3 → E3} {p : E3} {Uh U : Set E3}
    (hdom : ∀ ζ ∈ metricExpDomain hGh hR p Uh, liftL Gh g Ψ p ζ ∈ metricExpDomain hG hR (Ψ p) U)
    {T : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R) (hUhs : IsSimplyConnected Uh)
    (hconj : MetricNoConjugatePointsOn hGh hR Uh) (hconv : IsMetricPolarConvexOn hGh hR Uh)
    (hNT : IsMetricNonTrappingOn hGh hR Uh T) (hp : p ∈ Uh) :
    isoRegion hG hGh hR (g := g) Ψ p Uh U = Uh := by
  have hB := bijOn_metricExp_expDomain hGh hR hUho hUhb hUhs hconj hconv hNT hp
  ext x
  exact ⟨fun h => h.1, fun hx => ⟨hx, hdom _ (hB.surjOn.mapsTo_invFunOn hx)⟩⟩

end

end MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D
