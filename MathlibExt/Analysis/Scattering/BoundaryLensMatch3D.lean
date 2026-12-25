/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D
public import MathlibExt.Analysis.Scattering.MetricFirstVariation3D

/-!
# The exponential domains match from boundary lens data (BR2-global, rungs 4b and 4c)

Rung 3c-2 (`MetricGlobalIsometry3D`) extends a local isometry `Ψ` near `p` to
`Φ = exp^g_{Ψ p} ∘ λ ∘ (exp^ĝ_p)⁻¹` on the region where the `λ`-matched `g`-geodesics stay in
`g`'s simple set. Here the base point is a point `y` of the open bottom face `x₀ = -L/2` of the
cube `Q = Q_L`, both metrics are simple on open sets containing the closed cube, and `λ` is any
linear map `A` that matches the **lens data at `y`**: inward unit covectors go to inward unit
covectors with the same travel time through `Q`. (From equal boundary distances, the travel times
agree by `unitTravelTime_eq_of_boundaryDist_eq_tangential`.)

## Main results
* `inward_of_chord_mem_closure`: a unit geodesic from a bottom-face point that stays in the closed
  cube starts with velocity `x₀`-component `≥ 0`.
* `chord_mem_closure_of_lens`: for every `x` of the closed cube, the `g`-geodesic segment from `y`
  along `A ((exp^ĝ_y)⁻¹ x)` stays in the closed cube. Strictly inward directions: lens data.
  The rest (directions tangent to the face): density and closedness.
* `bijOn_lensMap`, `closure_subset_isoRegion_and_bijOn`: the closed cube lies in the iso region
  and `Φ = exp^g_y ∘ λ ∘ (exp^ĝ_y)⁻¹` is a bijection of it (rung 4c, onto).
* `travelTime_eq_of_riemDist_eq`, `exitPoint_eq_of_riemDist_eq`: equal boundary distances match
  the lens data (travel time and exit point) at `y`.
* `isoMap_eq_self_of_mem_frontier`: `Φ = id` on `∂Q`, given a strictly convex bottom face at `y`.
* `exists_isometry_of_riemDist_eq_face`: all of it, from a local isometry at `y`.

Known mathematics (Lassas–Sharafutdinov–Uhlmann 2003); formalization only.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BoundaryLensMatch3D

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D
  MathlibExt.Analysis.Scattering.PullbackContinuation

noncomputable section

local notation "E3" => Ed 3

/-! ## Inward start of a chord -/

section Inward

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The `x₀`-component of the position along the flow has derivative `(G y θ)₀` at time `0`. -/
lemma hasDerivAt_flow_coord0 {y θ : E3} (hyR : ‖y‖ ≤ R) (hθ : metricHam G (y, θ) = 1 / 2) :
    HasDerivAt (fun s => (metricFlow hG hR s (y, θ)).1 0) ((G y θ) 0) 0 := by
  have h := hamFlow_hasDerivAt_field (contDiff_metricHam hG.smooth) hR
    (isCoerciveOn_metricHam hG R) (q := (y, θ)) (by rw [hθ]; norm_num) (t := 0)
    (by rw [hamFlow_zero]; exact hyR)
  set P : (E3 × E3) →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 3)).comp
    (ContinuousLinearMap.fst ℝ E3 E3)
  have h2 := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  rw [hamFlow_zero] at h2
  convert h2 using 1
  · rfl
  · change ((G y θ) 0) = (hamField (metricHam G) (y, θ)).1 0
    rw [show (hamField (metricHam G) (y, θ)).1 = momGrad (metricHam G) (y, θ) from rfl,
      momGrad_metricHam hG]

/-- A unit geodesic from a point of the bottom face `x₀ = -L/2` that stays in the closed cube for
a positive time starts with `x₀`-velocity `(G y θ)₀ ≥ 0`. -/
lemma inward_of_chord_mem_closure {L : ℝ} {y θ : E3} (hy : y 0 = -(L / 2)) (hyR : ‖y‖ ≤ R)
    (hθ : metricHam G (y, θ) = 1 / 2) {T : ℝ} (hT : 0 < T)
    (hin : ∀ t ∈ Icc 0 T, (metricFlow hG hR t (y, θ)).1 ∈ closure (openCube 3 L)) :
    0 ≤ (G y θ) 0 := by
  by_contra hneg
  push Not at hneg
  have hd := hasDerivAt_flow_coord0 hG hR hyR hθ
  have hsl := hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • ((metricFlow hG hR (0 + t) (y, θ)).1 0 -
      (metricFlow hG hR 0 (y, θ)).1 0) < 0 := hsl (Iio_mem_nhds hneg)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < T := nhdsWithin_le_nhds (Iio_mem_nhds hT)
  obtain ⟨t, ⟨ht, htT⟩, htpos⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  have htpos' : (0 : ℝ) < t := htpos
  rw [zero_add, metricFlow_zero, smul_eq_mul] at ht
  have hlt : (metricFlow hG hR t (y, θ)).1 0 < y 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ t⁻¹ * ((metricFlow hG hR t (y, θ)).1 0 - y 0) :=
      mul_nonneg (inv_nonneg.2 htpos'.le) (by linarith)
    linarith
  have hmem := closure_openCube_subset L (hin t ⟨htpos'.le, htT.le⟩) 0
  have := neg_abs_le ((metricFlow hG hR t (y, θ)).1 0)
  linarith

end Inward

/-! ## The matched exponential domain -/

section Domain

variable {G Gh : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ}
  (hR : 0 < R)

/-- Covectors at `y` whose `g`-geodesic segment `s ↦ exp_y(s ξ)`, `s ∈ [0, 1]`, stays in `K`. -/
def segIn (y : E3) (K : Set E3) : Set E3 :=
  {ξ | ∀ s ∈ Icc (0 : ℝ) 1, metricExp hG hR y (s • ξ) ∈ K}

lemma isClosed_segIn {y : E3} (hyR : ‖y‖ < R) {K : Set E3} (hK : IsClosed K) :
    IsClosed (segIn hG hR y K) := by
  have : segIn hG hR y K = ⋂ s ∈ Icc (0 : ℝ) 1, (fun ξ => metricExp hG hR y (s • ξ)) ⁻¹' K := by
    ext; simp [segIn]
  rw [this]
  exact isClosed_biInter fun s _ =>
    hK.preimage ((continuous_metricExp hG hR hyR).comp (continuous_const_smul s))

lemma faceSign_false : faceSign false = -1 := by simp [faceSign]

include hG hGh in
/-- **The matched domain contains the cube.** Let `ĝ` be simple on an open `Û ⊇ Q̄` and
cube-convex, both metrics band non-trapping, `y` a point of the bottom face, and `A` a linear map
sending `ĝ`-unit covectors at `y` to `g`-unit ones, scaling the inward velocity component by
`a > 0`, and preserving travel times of inward unit data (the lens data at `y`). Then for every
`x ∈ Q̄` the `g`-geodesic segment from `y` along `A ((exp^ĝ_y)⁻¹ x)` stays in `Q̄`. -/
theorem chord_mem_closure_of_lens {L : ℝ} (hL : 0 < L) (hRL : Real.sqrt 3 * L / 2 ≤ R)
    {Uh : Set E3} {Th : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R)
    (hUhs : IsSimplyConnected Uh) (hconjh : MetricNoConjugatePointsOn hGh hR Uh)
    (hconvh : IsMetricPolarConvexOn hGh hR Uh) (hNTh : IsMetricNonTrappingOn hGh hR Uh Th)
    (hQUh : closure (openCube 3 L) ⊆ Uh) (hcubeh : IsMetricCubeConvex hGh hR L)
    (hNTbh : IsNonTrappingBandMetric hGh hR L (1 / 2) (1 / 2))
    (hNTb : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2))
    {y : E3} (hy : y ∈ openFace L 0 false) (hyR : ‖y‖ < R)
    (A : E3 →L[ℝ] E3) (hA1 : ∀ θ, metricHam G (y, A θ) = metricHam Gh (y, θ))
    {a : ℝ} (ha : 0 < a) (hA3 : ∀ θ, (G y (A θ)) 0 = a * (Gh y θ) 0)
    (hlens : ∀ θ, (y, θ) ∈ unitInflow (G := Gh) L →
      metricTravelTime hGh hR L (y, θ) = metricTravelTime hG hR L (y, A θ)) :
    ∀ x ∈ closure (openCube 3 L),
      A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x) ∈
        segIn hG hR y (closure (openCube 3 L)) := by
  set Q := closure (openCube 3 L) with hQ
  set inv := invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) with hinv
  have hyQ : y ∈ Q := frontier_subset_closure (openFace_subset_frontier hL 0 false hy)
  have hyUh := hQUh hyQ
  have hB := bijOn_metricExp_expDomain hGh hR hUho hUhb hUhs hconjh hconvh hNTh hyUh
  have hinvc : ContinuousOn inv Uh :=
    (contDiffOn_metricExp_symm hGh hR hUho hUhb hUhs hconjh hconvh hNTh hyUh le_rfl).continuousOn
  have hDo : IsOpen (metricExpDomain hGh hR y Uh) := isOpen_metricExpDomain hGh hR hUho hyUh hyR
  have hy0 : y 0 = -(L / 2) := by
    have h := hy.1; rw [faceSign_false] at h; linarith
  have hyO : y ∉ openCube 3 L := not_mem_openCube_of_mem_openFace hy
  have hdom : ∀ x ∈ Uh, inv x ∈ metricExpDomain hGh hR y Uh ∧ metricExp hGh hR y (inv x) = x :=
    fun x hx => ⟨hB.surjOn.mapsTo_invFunOn hx, hB.surjOn.rightInvOn_invFunOn hx⟩
  have hne0 : ∀ x ∈ Uh, x ≠ y → inv x ≠ 0 := fun x hx hxy h => by
    have := (hdom x hx).2; rw [h, metricExp_zero] at this; exact hxy this.symm
  have hpol : ∀ x ∈ Uh, x ≠ y → inv x ∈ metricPolarDomain hGh hR y Uh := fun x hx hxy =>
    (hdom x hx).1.resolve_left (hne0 x hx hxy)
  -- the `ĝ`-geodesic from `y` towards `x` stays in the ball
  have hball : ∀ x ∈ Uh, x ≠ y → ∀ t ∈ Icc 0 (metricNorm Gh y (inv x)),
      ‖(metricFlow hGh hR t (y, metricDir Gh y (inv x))).1‖ ≤ R := by
    intro x hx hxy t ht
    have hN := metricNorm_pos hGh (p := y) (hne0 x hx hxy)
    rcases ht.1.eq_or_lt with h0 | hpos
    · rw [← h0, metricFlow_zero]; exact hyR.le
    · have hs : t / metricNorm Gh y (inv x) ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos hpos hN, (div_le_one hN).2 ht.2⟩
      have h := (hpol x hx hxy).2 _ hs
      rw [metricExp_smul hGh hR _ _ hs.1, div_mul_cancel₀ _ hN.ne'] at h
      exact mem_closedBall_zero_iff.1 (hUhb h)
  -- the `ĝ`-chord from `y` to `x ∈ Q̄` stays in `Q̄`
  have hchordh : ∀ x ∈ Q, x ≠ y → ∀ t ∈ Icc 0 (metricNorm Gh y (inv x)),
      (metricFlow hGh hR t (y, metricDir Gh y (inv x))).1 ∈ Q := by
    intro x hx hxy t ht
    have hN := metricNorm_pos hGh (p := y) (hne0 x (hQUh hx) hxy)
    have hθ := metricHam_metricDir hGh (p := y) (hne0 x (hQUh hx) hxy)
    have hend :
        (metricFlow hGh hR (metricNorm Gh y (inv x)) (y, metricDir Gh y (inv x))).1 ∈ Q := by
      have h : metricExp hGh hR y (inv x) =
          (metricFlow hGh hR (metricNorm Gh y (inv x)) (y, metricDir Gh y (inv x))).1 := rfl
      rw [← h, (hdom x (hQUh hx)).2]; exact hx
    exact hcubeh.closed y _ hθ _ hN.le (hball x (hQUh hx) hxy) hyQ hend t ht
  -- no outward start
  have hnn : ∀ x ∈ Q, x ≠ y → 0 ≤ (Gh y (inv x)) 0 := by
    intro x hx hxy
    have hζ0 := hne0 x (hQUh hx) hxy
    have hN := metricNorm_pos hGh (p := y) hζ0
    have hθ := metricHam_metricDir hGh (p := y) hζ0
    have h := inward_of_chord_mem_closure hGh hR hy0 hyR.le hθ hN (hchordh x hx hxy)
    have hζ : inv x = metricNorm Gh y (inv x) • metricDir Gh y (inv x) :=
      (smul_metricDir hGh y (inv x)).symm
    rw [hζ, map_smul, PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hN.le h
  -- strictly inward directions: the lens data
  have hgood : ∀ x ∈ openCube 3 L, 0 < (Gh y (inv x)) 0 → A (inv x) ∈ segIn hG hR y Q := by
    intro x hx hpos s hs
    have hxU := hQUh (subset_closure hx)
    have hxy : x ≠ y := fun h => hyO (h ▸ hx)
    have hζ0 := hne0 x hxU hxy
    set N := metricNorm Gh y (inv x) with hNdef
    set θ := metricDir Gh y (inv x) with hθdef
    have hN : 0 < N := metricNorm_pos hGh (p := y) hζ0
    have hθ : metricHam Gh (y, θ) = 1 / 2 := metricHam_metricDir hGh (p := y) hζ0
    have hζθ : inv x = N • θ := (smul_metricDir hGh y (inv x)).symm
    have hθpos : 0 < (Gh y θ) 0 := by
      have h : (Gh y (inv x)) 0 = N * (Gh y θ) 0 := by
        rw [hζθ, map_smul, PiLp.smul_apply, smul_eq_mul]
      rw [h] at hpos
      exact pos_of_mul_pos_right hpos hN.le
    have hq : (y, θ) ∈ unitInflow (G := Gh) L :=
      ⟨⟨0, false, hy, by rw [momGrad_metricHam hGh, faceSign_false]; linarith⟩,
        by rw [hθ]; exact ⟨le_rfl, le_rfl⟩⟩
    have hballN : ∀ t ∈ Icc 0 N, ‖(metricFlow hGh hR t (y, θ)).1‖ ≤ R := hball x hxU hxy
    have hendN : (metricFlow hGh hR N (y, θ)).1 = x := (hdom x hxU).2
    have hinh : ∀ t ∈ Ioo 0 N, (metricFlow hGh hR t (y, θ)).1 ∈ openCube 3 L :=
      hcubeh.inflow (y, θ) hq N hballN (by rw [hendN]; exact subset_closure hx)
    obtain ⟨-, -, -, -, hendh⟩ := inflowChordH_of_mem (contDiff_metricHam hGh.smooth) hR
      (isCoerciveOn_metricHam hGh R) hL hNTbh hq
    have hτpos : 0 < metricTravelTime hGh hR L (y, θ) :=
      travelTimeH_pos (contDiff_metricHam hGh.smooth) hR (isCoerciveOn_metricHam hGh R) hL hRL
        (by norm_num) (by norm_num) hNTbh hq
    have hendh' : (metricFlow hGh hR (metricTravelTime hGh hR L (y, θ)) (y, θ)).1 ∉
        openCube 3 L := by
      have h := hendh
      rw [(isOpen_openCube L).frontier_eq] at h
      exact h.2
    have hNτ : N < metricTravelTime hGh hR L (y, θ) := by
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with hlt | heq
      · exact hendh' (hinh _ ⟨hτpos, hlt⟩)
      · rw [heq, hendN] at hendh'; exact hendh' hx
    -- the matched `g`-datum
    have hAθ : metricHam G (y, A θ) = 1 / 2 := by rw [hA1, hθ]
    have hq' : (y, A θ) ∈ unitInflow (G := G) L :=
      ⟨⟨0, false, hy, by
          rw [momGrad_metricHam hG, faceSign_false]
          change -1 * (G y (A θ)) 0 < 0
          rw [hA3]; nlinarith⟩,
        by rw [hAθ]; exact ⟨le_rfl, le_rfl⟩⟩
    have hτeq := hlens θ hq
    obtain ⟨-, -, -, hinside, -⟩ := inflowChordH_of_mem (contDiff_metricHam hG.smooth) hR
      (isCoerciveOn_metricHam hG R) hL hNTb hq'
    rcases hs.1.eq_or_lt with h0 | hspos
    · rw [← h0, zero_smul, metricExp_zero]; exact hyQ
    · have hsA : s • A (inv x) = (s * N) • A θ := by rw [hζθ, map_smul, smul_smul]
      rw [hsA, metricExp_smul hG hR _ _ (mul_pos hspos hN), metricNorm_eq_one hAθ,
        metricDir_eq_self hAθ, mul_one]
      have ht : s * N ∈ Ioo 0 (metricTravelTime hG hR L (y, A θ)) :=
        ⟨mul_pos hspos hN, by rw [← hτeq]; nlinarith [hs.2]⟩
      exact subset_closure (hinside _ ht)
  -- density of the strictly inward points
  set S := {x | x ∈ openCube 3 L ∧ 0 < (Gh y (inv x)) 0} with hS
  have hdense : openCube 3 L ⊆ closure S := by
    intro x hx
    have hxU := hQUh (subset_closure hx)
    have hxy : x ≠ y := fun h => hyO (h ▸ hx)
    rcases (hnn x (subset_closure hx) hxy).lt_or_eq with hpos | hzero
    · exact subset_closure ⟨hx, hpos⟩
    set ζ := inv x
    set e : E3 := EuclideanSpace.single 0 1 with he
    have he0 : e ≠ 0 := by simp [e]
    have hepos : 0 < (Gh y e) 0 := by
      have h := hGh.pos y e he0
      simpa [e, EuclideanSpace.inner_single_left] using h
    set f : ℝ → E3 := fun ε => metricExp hGh hR y (ζ + ε • e) with hf
    have hlin : Continuous fun ε : ℝ => ζ + ε • e := continuous_const.add
      (continuous_id.smul continuous_const)
    have hfc : Continuous f := (continuous_metricExp hGh hR hyR).comp hlin
    have hf0 : f 0 = x := by simp only [f, zero_smul, add_zero]; exact (hdom x hxU).2
    have hlim : Tendsto f (𝓝[>] 0) (𝓝 x) := by
      rw [← hf0]; exact hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ζ + ε • e ∈ metricExpDomain hGh hR y Uh := by
      have h := hlin.continuousAt (x := 0) |>.preimage_mem_nhds
        (hDo.mem_nhds (by simp only [zero_smul, add_zero]; exact (hdom x hxU).1))
      exact nhdsWithin_le_nhds h
    have hO : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ∈ openCube 3 L :=
      hlim ((isOpen_openCube L).mem_nhds hx)
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hD, hO, self_mem_nhdsWithin] with ε hεD hεO hεpos
    refine ⟨hεO, ?_⟩
    have hinvε : inv (f ε) = ζ + ε • e := hB.injOn.leftInvOn_invFunOn hεD
    rw [hinvε, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← hzero]
    have : (0 : ℝ) < ε := hεpos
    nlinarith
  -- closedness
  intro x hx
  have hxc : x ∈ closure S := by
    have h := closure_mono hdense hx
    rwa [closure_closure] at h
  have hxU := hQUh hx
  have hFc : ContinuousAt (fun z => A (inv z)) x :=
    A.continuous.continuousAt.comp ((hinvc x hxU).continuousAt (hUho.mem_nhds hxU))
  have hsub : (fun z => A (inv z)) '' S ⊆ segIn hG hR y Q := by
    rintro _ ⟨z, hz, rfl⟩; exact hgood z hz.1 hz.2
  exact (isClosed_segIn hG hR hyR isClosed_closure).closure_subset_iff.2 hsub
    (hFc.continuousWithinAt.mem_closure_image hxc)

end Domain

/-! ## The matched map is a bijection of the cube -/

section Bij

variable {G Gh : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ}
  (hR : 0 < R)

/-- The matched map `Φ = exp^g_y ∘ A ∘ (exp^ĝ_y)⁻¹`, the inverse taken on `Û`. -/
def lensMap (y : E3) (Uh : Set E3) (A : E3 →L[ℝ] E3) (x : E3) : E3 :=
  metricExp hG hR y (A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x))

/-- A segment that stays in `K ⊆ U` lies in the exponential domain of `U`. -/
lemma mem_metricExpDomain_of_segIn {y : E3} {K U : Set E3} (hKU : K ⊆ U) {ξ : E3}
    (hξ : ξ ∈ segIn hG hR y K) : ξ ∈ metricExpDomain hG hR y U := by
  by_cases h0 : ξ = 0
  · rw [h0]; exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨h0, fun s hs => hKU (hξ s ⟨hs.1.le, hs.2⟩)⟩

include hG hGh in
/-- **`(exp^g_y)⁻¹ ∘ Φ = A ∘ (exp^ĝ_y)⁻¹` on `K`.** If for every `x ∈ K` the segment along
`A ((exp^ĝ_y)⁻¹ x)` stays in `K ⊆ U`, and `exp^g_y` is injective on its domain in `U`. -/
lemma invFunOn_lensMap {U : Set E3} {T : ℝ} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R)
    (hUs : IsSimplyConnected U) (hconj : MetricNoConjugatePointsOn hG hR U)
    (hconv : IsMetricPolarConvexOn hG hR U) (hNT : IsMetricNonTrappingOn hG hR U T)
    {y : E3} (hyU : y ∈ U) {Uh K : Set E3} (hKU : K ⊆ U) {A : E3 →L[ℝ] E3}
    (hseg : ∀ x ∈ K, A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x) ∈
      segIn hG hR y K) {x : E3} (hx : x ∈ K) :
    invFunOn (metricExp hG hR y) (metricExpDomain hG hR y U) (lensMap hG hGh hR y Uh A x) =
      A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x) :=
  (bijOn_metricExp_expDomain hG hR hUo hUb hUs hconj hconv hNT hyU).injOn.leftInvOn_invFunOn
    (mem_metricExpDomain_of_segIn hG hR hKU (hseg x hx))

include hG hGh in
/-- **The reversed map inverts `Φ` on `K`.** With `A' ∘ A = id`, `Φ' ∘ Φ = id` on `K`, where
`Φ' = exp^ĝ_y ∘ A' ∘ (exp^g_y)⁻¹`. -/
lemma lensMap_lensMap {U : Set E3} {T : ℝ} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R)
    (hUs : IsSimplyConnected U) (hconj : MetricNoConjugatePointsOn hG hR U)
    (hconv : IsMetricPolarConvexOn hG hR U) (hNT : IsMetricNonTrappingOn hG hR U T)
    {Uh : Set E3} {Th : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R)
    (hUhs : IsSimplyConnected Uh) (hconjh : MetricNoConjugatePointsOn hGh hR Uh)
    (hconvh : IsMetricPolarConvexOn hGh hR Uh) (hNTh : IsMetricNonTrappingOn hGh hR Uh Th)
    {y : E3} (hyU : y ∈ U) (hyUh : y ∈ Uh) {K : Set E3} (hKU : K ⊆ U) (hKUh : K ⊆ Uh)
    {A A' : E3 →L[ℝ] E3} (hAA : ∀ v, A' (A v) = v)
    (hseg : ∀ x ∈ K, A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x) ∈
      segIn hG hR y K) {x : E3} (hx : x ∈ K) :
    lensMap hGh hG hR y U A' (lensMap hG hGh hR y Uh A x) = x := by
  rw [lensMap, invFunOn_lensMap hG hGh hR hUo hUb hUs hconj hconv hNT hyU hKU hseg hx, hAA]
  exact (bijOn_metricExp_expDomain hGh hR hUho hUhb hUhs hconjh hconvh hNTh
    hyUh).surjOn.rightInvOn_invFunOn
    (hKUh hx)

include hG hGh in
/-- **`Φ` is a bijection of `K`**, given the matched segments in both directions and
`A' ∘ A = id = A ∘ A'`. -/
theorem bijOn_lensMap {U : Set E3} {T : ℝ} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R)
    (hUs : IsSimplyConnected U) (hconj : MetricNoConjugatePointsOn hG hR U)
    (hconv : IsMetricPolarConvexOn hG hR U) (hNT : IsMetricNonTrappingOn hG hR U T)
    {Uh : Set E3} {Th : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R)
    (hUhs : IsSimplyConnected Uh) (hconjh : MetricNoConjugatePointsOn hGh hR Uh)
    (hconvh : IsMetricPolarConvexOn hGh hR Uh) (hNTh : IsMetricNonTrappingOn hGh hR Uh Th)
    {y : E3} (hyU : y ∈ U) (hyUh : y ∈ Uh) {K : Set E3} (hKU : K ⊆ U) (hKUh : K ⊆ Uh)
    {A A' : E3 →L[ℝ] E3} (hAA : ∀ v, A' (A v) = v) (hAA' : ∀ v, A (A' v) = v)
    (hseg : ∀ x ∈ K, A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x) ∈
      segIn hG hR y K)
    (hseg' : ∀ w ∈ K, A' (invFunOn (metricExp hG hR y) (metricExpDomain hG hR y U) w) ∈
      segIn hGh hR y K) :
    BijOn (lensMap hG hGh hR y Uh A) K K := by
  have hmap : MapsTo (lensMap hG hGh hR y Uh A) K K := fun x hx =>
    by simpa [lensMap] using hseg x hx 1 ⟨zero_le_one, le_rfl⟩
  have hmap' : MapsTo (lensMap hGh hG hR y U A') K K := fun w hw =>
    by simpa [lensMap] using hseg' w hw 1 ⟨zero_le_one, le_rfl⟩
  refine InvOn.bijOn ⟨fun x hx => ?_, fun w hw => ?_⟩ hmap hmap'
  · exact lensMap_lensMap hG hGh hR hUo hUb hUs hconj hconv hNT hUho hUhb hUhs hconjh hconvh
      hNTh hyU hyUh hKU hKUh hAA hseg hx
  · exact lensMap_lensMap hGh hG hR hUho hUhb hUhs hconjh hconvh hNTh hUo hUb hUs hconj hconv
      hNT hyUh hyU hKUh hKU hAA' hseg' hw

end Bij

/-! ## The cotangent lift of a boundary-fixing local isometry -/

section Lift

open MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D

variable {G g Gh gh : E3 → E3 →L[ℝ] E3}

/-- If `Ψ` is the identity along the line `t ↦ y + t v` near `t = 0`, then `DΨ(y) v = v`. -/
lemma fderiv_apply_of_eq_on_line {Ψ : E3 → E3} {y v : E3} (hΨd : DifferentiableAt ℝ Ψ y)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), Ψ (y + t • v) = y + t • v) : fderiv ℝ Ψ y v = v := by
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ y) (y + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hΨd.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => Ψ (y + t • v)) (fderiv ℝ Ψ y v) 0 := hΨ'.comp_hasDerivAt 0 hl
  have h2 : HasDerivAt (fun t : ℝ => Ψ (y + t • v)) v 0 := hl.congr_of_eventuallyEq h
  exact h1.unique h2

/-- The basis vector `e_j`. -/
abbrev eb (j : Fin 3) : E3 := EuclideanSpace.single j (1 : ℝ)

lemma eb_apply (j i : Fin 3) : eb j i = if i = j then 1 else 0 := by
  simp [eb, EuclideanSpace.single]

lemma decomp_eb (v : E3) : v = v 0 • eb 0 + (v 1 • eb 1 + v 2 • eb 2) := by
  ext i; fin_cases i <;> simp

/-- **The cotangent lift at a boundary point.** Let `ĝ = Ψ^*g` at `y` (`Ψ y = y`), `Ψ` fix the
face `x₀ = -L/2` near `y` and keep the side `x₀ ≥ -L/2`. Then `λ = g(y) DΨ(y) Ĝ(y)` satisfies
`⟨λ θ, DΨ u⟩ = ⟨θ, u⟩`, maps `ĝ`-unit covectors to `g`-unit covectors, keeps the tangential
components and scales the normal velocity component by some `a > 0`. -/
theorem liftL_props {L : ℝ} {y : E3} (hy0 : y 0 = -(L / 2)) {Ψ : E3 → E3} {V : Set E3}
    (hVo : IsOpen V) (hyV : y ∈ V) (hΨy : Ψ y = y) (hΨd : DifferentiableAt ℝ Ψ y)
    (hpb : ∀ u u' : E3, ⟪gh y u, u'⟫ = ⟪g (Ψ y) (fderiv ℝ Ψ y u), fderiv ℝ Ψ y u'⟫)
    (hfix : ∀ z ∈ V, z 0 = -(L / 2) → Ψ z = z)
    (hin : ∀ z ∈ V, -(L / 2) ≤ z 0 → -(L / 2) ≤ (Ψ z) 0)
    (hgh : IsCometric gh) (hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ E3)
    (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ E3) :
    (∀ θ u, ⟪liftL Gh g Ψ y θ, fderiv ℝ Ψ y u⟫ = ⟪θ, u⟫) ∧
      (∀ θ, metricHam G (y, liftL Gh g Ψ y θ) = metricHam Gh (y, θ)) ∧
      (∀ θ : E3, ∀ j : Fin 3, j ≠ 0 → liftL Gh g Ψ y θ j = θ j) ∧
      ∃ a > 0, ∀ θ, (G y (liftL Gh g Ψ y θ)) 0 = a * (Gh y θ) 0 := by
  set D := fderiv ℝ Ψ y with hD
  set A := liftL Gh g Ψ y with hA
  have hAapp : ∀ θ, A θ = g y (D (Gh y θ)) := fun θ => by
    simp [hA, liftL, hΨy, hD]
  have hK : ∀ θ u, ⟪A θ, D u⟫ = ⟪θ, u⟫ := fun θ u => by
    have h := hpb (Gh y θ) u
    have hgg : gh y (Gh y θ) = θ := by
      simpa using congrArg (fun f : E3 →L[ℝ] E3 => f θ) (hghGh y)
    rw [hgg, hΨy] at h
    rw [hAapp, h]
  have hGA : ∀ θ, G y (A θ) = D (Gh y θ) := fun θ => by
    rw [hAapp]; simpa using congrArg (fun f : E3 →L[ℝ] E3 => f (D (Gh y θ))) (hGg y)
  -- `DΨ e_j = e_j` along the face
  have htanD : ∀ j : Fin 3, j ≠ 0 → D (eb j) = eb j := by
    intro j hj
    refine fderiv_apply_of_eq_on_line hΨd ?_
    have hc : Continuous fun t : ℝ => y + t • eb j := continuous_const.add
      (continuous_id.smul continuous_const)
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • eb j ∈ V :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hVo.mem_nhds hyV)
    filter_upwards [hmem] with t ht
    refine hfix _ ht ?_
    simp [hj.symm, hy0]
  refine ⟨hK, fun θ => ?_, fun θ j hj => ?_, ?_⟩
  · simp only [metricHam]
    rw [hGA, hK]
  · have h := hK θ (eb j)
    rw [htanD j hj] at h
    simpa [eb, EuclideanSpace.inner_single_right] using h
  -- the normal component
  set w := D (eb 0) with hw
  have hD0 : ∀ v : E3, (D v) 0 = v 0 * w 0 := by
    intro v
    conv_lhs => rw [decomp_eb v]
    simp only [map_add, map_smul, htanD 1 (by decide), htanD 2 (by decide), PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, eb_apply]
    simp [← hw]
  have ha0 : 0 ≤ w 0 := by
    have hc : Continuous fun t : ℝ => y + t • eb 0 := continuous_const.add
      (continuous_id.smul continuous_const)
    have hl : HasDerivAt (fun t : ℝ => y + t • eb 0) (eb 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb 0)).const_add y
    have hΨ' : HasFDerivAt Ψ D (y + (0 : ℝ) • eb 0) := by
      rw [zero_smul, add_zero]; exact hΨd.hasFDerivAt
    have hf := ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hΨ'.comp_hasDerivAt 0 hl))
    have hsl := hf.tendsto_slope_zero_right
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • eb 0 ∈ V :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hVo.mem_nhds hyV)
    refine ge_of_tendsto hsl ?_
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htpos
    have htp : (0 : ℝ) < t := htpos
    have h1 := hin _ ht (by simp [hy0]; linarith)
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, hΨy, smul_eq_mul]
    change 0 ≤ t⁻¹ * ((Ψ (y + t • eb 0)) 0 - y 0)
    exact mul_nonneg (inv_nonneg.2 htp.le) (by linarith)
  have hane : w 0 ≠ 0 := by
    intro h0
    set u : E3 := eb 0 - (w 1 • eb 1 + w 2 • eb 2) with hu
    have hDu : D u = 0 := by
      rw [hu, map_sub, map_add, map_smul, map_smul, htanD 1 (by decide), htanD 2 (by decide), ← hw]
      ext i; fin_cases i <;> simp [h0]
    have hu0 : u ≠ 0 := by
      intro h
      have := congrArg (fun v : E3 => v 0) h
      simp [hu] at this
    have hp := hgh.pos y u hu0
    have h := hpb u u
    rw [hDu, map_zero, inner_zero_left, real_inner_comm] at h
    linarith
  refine ⟨w 0, lt_of_le_of_ne ha0 (Ne.symm hane), fun θ => ?_⟩
  rw [hGA, hD0, mul_comm]

/-- The lift is invertible. -/
theorem exists_inverse_liftL {y : E3} {Ψ : E3 → E3}
    (hK : ∀ θ u, ⟪liftL Gh g Ψ y θ, fderiv ℝ Ψ y u⟫ = ⟪θ, u⟫) :
    ∃ A' : E3 →L[ℝ] E3, (∀ v, A' (liftL Gh g Ψ y v) = v) ∧ ∀ v, liftL Gh g Ψ y (A' v) = v := by
  set A := liftL Gh g Ψ y
  have hinj : Injective A := by
    intro θ θ' h
    have : ∀ u, ⟪θ - θ', u⟫ = 0 := fun u => by
      rw [inner_sub_left, ← hK θ u, ← hK θ' u, h, sub_self]
    have h0 := this (θ - θ')
    rw [real_inner_self_eq_norm_sq] at h0
    have : θ - θ' = 0 := by simpa using h0
    exact sub_eq_zero.1 this
  set e := LinearEquiv.ofInjectiveEndo (A : E3 →ₗ[ℝ] E3) hinj
  refine ⟨LinearMap.toContinuousLinearMap (e.symm : E3 →ₗ[ℝ] E3), fun v => ?_, fun v => ?_⟩
  · exact e.symm_apply_apply v
  · exact e.apply_symm_apply v

end Lift

/-! ## From equal boundary distances -/

section Data

open MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D

variable {G Gh : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ}
  (hR : 0 < R)

include hG in
/-- Non-trapping on an open `U ⊇ Q_L` gives band non-trapping on `Q_L`. -/
lemma isNonTrappingBand_of_nonTrappingOn {U : Set E3} {T L : ℝ}
    (hNT : IsMetricNonTrappingOn hG hR U T) (hQU : openCube 3 L ⊆ U) :
    IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2) := by
  intro q hq hE
  have hE' : metricHam G (q.1, q.2) = 1 / 2 := le_antisymm hE.2 hE.1
  obtain ⟨t, ht, hout⟩ := hNT q.1 (hQU hq) q.2 hE'
  exact ⟨t, ht.1.le, fun h => hout (hQU h)⟩

lemma openCube_mono {L₀ L₁ : ℝ} (h : L₀ ≤ L₁) : openCube 3 L₀ ⊆ openCube 3 L₁ :=
  fun _ hx i => (hx i).trans_le (by linarith)

lemma clmMetric_mulVec {g : E3 → E3 →L[ℝ] E3}
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) (x v : E3) :
    (clmMetric g x).mulVec (G x v).ofLp = v.ofLp := by
  rw [clmMetric, clmToMat_mulVec]
  simpa using congrArg (fun f : E3 →L[ℝ] E3 => (f v).ofLp) (hgG x)

include hG hGh in
/-- **Equal boundary distances match the lens data at a face point.** With both metrics simple
on open sets containing a larger closed cube `Q̄_{L'}`, cube-convex, and `d_g = d_ĝ` on
`∂Q × ∂Q`, an inward `ĝ`-unit covector `θ` at `y` and an inward `g`-unit covector `θ'` at `y`
with the same tangential components have the same travel time. -/
theorem travelTime_eq_of_riemDist_eq {g gh : E3 → E3 →L[ℝ] E3} (hgc : Continuous g)
    (hghc : Continuous gh)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3)
    (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ E3)
    {L L' : ℝ} (hL : 0 < L) (hLL : L < L') (hRL : Real.sqrt 3 * L / 2 ≤ R)
    {U Uh : Set E3} (hU : IsMetricSimpleOn hG hR U) (hUh : IsMetricSimpleOn hGh hR Uh)
    (hQU : closure (openCube 3 L') ⊆ U) (hQUh : closure (openCube 3 L') ⊆ Uh)
    {T Th : ℝ} (hNT : IsMetricNonTrappingOn hG hR U T) (hNTh : IsMetricNonTrappingOn hGh hR Uh Th)
    (hcube : IsMetricCubeConvex hG hR L) (hcubeh : IsMetricCubeConvex hGh hR L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (clmMetric gh) p p' =
        riemDist (closure (openCube 3 L)) (clmMetric g) p p')
    {y θh θ : E3} (hq : (y, θh) ∈ unitInflow (G := Gh) L) (hq' : (y, θ) ∈ unitInflow (G := G) L)
    (htan : ∀ i s, y ∈ openFace L i s → ∀ j, j ≠ i → θ j = θh j) :
    metricTravelTime hGh hR L (y, θh) = metricTravelTime hG hR L (y, θ) := by
  have hcl : closure (openCube 3 L) ⊆ closure (openCube 3 L') :=
    (closure_openCube_subset_openCube_of_lt hLL).trans subset_closure
  have hQLU : closure (openCube 3 L) ⊆ U := hcl.trans hQU
  have hQLUh : closure (openCube 3 L) ⊆ Uh := hcl.trans hQUh
  have hoU : ∀ {L₀}, L₀ ≤ L' → openCube 3 L₀ ⊆ U := fun h =>
    (openCube_mono h).trans (subset_closure.trans hQU)
  have hoUh : ∀ {L₀}, L₀ ≤ L' → openCube 3 L₀ ⊆ Uh := fun h =>
    (openCube_mono h).trans (subset_closure.trans hQUh)
  have hb := isNonTrappingBand_of_nonTrappingOn hG hR hNT (hoU hLL.le)
  have hbh := isNonTrappingBand_of_nonTrappingOn hGh hR hNTh (hoUh hLL.le)
  have hb' := isNonTrappingBand_of_nonTrappingOn hG hR hNT (hoU le_rfl)
  have hbh' := isNonTrappingBand_of_nonTrappingOn hGh hR hNTh (hoUh le_rfl)
  have hmg := clmMetric_mulVec hgG
  have hmgh := clmMetric_mulVec hghGh
  have hmin := metricChordsMinimize_of_isMetricSimpleOn hG hR (by norm_num) hL hRL
    (continuous_clmMetric hgc) hmg hb hU hLL hQU hb'
  have hminh := metricChordsMinimize_of_isMetricSimpleOn hGh hR (by norm_num) hL hRL
    (continuous_clmMetric hghc) hmgh hbh hUh hLL hQUh hbh'
  have hfv := hasBoundaryFirstVariation_of_simple hG hR hL hRL hb hU hQLU hcube hmg
  have hfvh := hasBoundaryFirstVariation_of_simple hGh hR hL hRL hbh hUh hQLUh hcubeh hmgh
  exact unitTravelTime_eq_of_boundaryDist_eq_tangential (by norm_num) hGh hG hR hL hRL hmgh hmg
    hbh hb hminh hmin hfvh hfv hdist hq hq' rfl htan

/-- The first-variation step of `unitTravelTime_eq_of_boundaryDist_eq_tangential`, keeping its
by-product: the two inward unit data have the **same exit point**. -/
lemma exitPoint_eq_of_boundaryDist_eq_tangential {G₁ G₂ : E3 → E3 →L[ℝ] E3}
    (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂) {L : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt 3 * L / 2 ≤ R) {g₁ g₂ : AnisotropicCalderon3D.AnisoMatR 3}
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp)
    (hNT₂ : IsNonTrappingBandMetric hG₂ hR L (1 / 2) (1 / 2))
    (hmin₂ : MetricChordsMinimize hG₂ hR g₂ L)
    (hfv₁ : HasBoundaryFirstVariation hG₁ hR g₁ L) (hfv₂ : HasBoundaryFirstVariation hG₂ hR g₂ L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) g₁ p p' = riemDist (closure (openCube 3 L)) g₂ p p')
    {q q' : Phase 3} (hq : q ∈ unitInflow (G := G₁) L) (hq' : q' ∈ unitInflow (G := G₂) L)
    (hx : q'.1 = q.1)
    (htan : ∀ i s, q.1 ∈ openFace L i s → ∀ j, j ≠ i → q'.2 j = q.2 j) :
    metricExitPoint hG₁ hR L q = metricExitPoint hG₂ hR L q' := by
  obtain ⟨⟨i, s, hface, hinw⟩, hE⟩ := hq
  have hfr : q.1 ∈ frontier (openCube 3 L) := openFace_subset_frontier hL i s hface
  have htan' := htan i s hface
  set y₂ := metricExitPoint hG₂ hR L q'
  have hy₂ : y₂ ∈ frontier (openCube 3 L) := metricExitPoint_mem_frontier hG₂ hR hL hNT₂ hq'
  have hne : y₂ ≠ q.1 := by
    intro hyx
    have hpos := travelTimeH_pos (contDiff_metricHam hG₂.smooth) hR (isCoerciveOn_metricHam hG₂ R)
      hL hRL (by norm_num) (by norm_num) hNT₂ hq'
    have h1 := metricTravelTime_eq_riemDist hG₂ hR (by norm_num) hL hRL hg₂ hNT₂ hmin₂ hq'
    change 0 < metricTravelTime hG₂ hR L q' at hpos
    rw [show metricExitPoint hG₂ hR L q' = q'.1 by rw [hx]; exact hyx] at h1
    have h0 := riemDist_self_le (hx ▸ hfr) (g := g₂)
    linarith
  have hp₂ := hfv₂.exit_partials q' hq' i s (hx ▸ hface)
  have hp₁ : HasFacePartials g₁ L i q.1 y₂ (-q.2) := by
    intro j hj
    have h2 := hp₂ j hj
    rw [hx] at h2
    simp only [PiLp.neg_apply, htan' j hj] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [eventually_mem_openFace hface hj] with h hh
    exact hdist _ (openFace_subset_frontier hL i s hh) _ hy₂
  obtain ⟨η, hηE, hηtan, hcase⟩ := hfv₁.partials_exit i s q.1 hface y₂ hy₂ hne (-q.2) hp₁
  have hE' : metricHam G₁ (q.1, q.2) = 1 / 2 := le_antisymm hE.2 hE.1
  have hin : faceSign s * (G₁ q.1 q.2) i < 0 := by rwa [momGrad_metricHam hG₁] at hinw
  have hηt : ∀ j, j ≠ i → η j = q.2 j := fun j hj => by
    have := hηtan j hj; simp only [PiLp.neg_apply] at this; linarith
  have hηin : faceSign s * (G₁ q.1 η) i < 0 ∨ (G₁ q.1 η) i = 0 := by
    rcases hcase with ⟨⟨⟨i', s', hface', hinw'⟩, -⟩, -⟩ | h
    · obtain ⟨rfl, rfl⟩ := openFace_unique hL hface hface'
      left; rwa [momGrad_metricHam hG₁] at hinw'
    · exact Or.inr h
  have hηeq : η = q.2 := eq_of_tangential_eq hG₁ hE' hηE hηt hin hηin
  rcases hcase with ⟨-, h⟩ | h
  · rw [hηeq] at h; exact h
  · exfalso; rw [hηeq] at h; rw [h, mul_zero] at hin; exact lt_irrefl _ hin

include hG hGh in
/-- **Equal boundary distances match the exit points** (same setting as
`travelTime_eq_of_riemDist_eq`). -/
theorem exitPoint_eq_of_riemDist_eq {g gh : E3 → E3 →L[ℝ] E3} (hgc : Continuous g)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3)
    (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ E3)
    {L L' : ℝ} (hL : 0 < L) (hLL : L < L') (hRL : Real.sqrt 3 * L / 2 ≤ R)
    {U Uh : Set E3} (hU : IsMetricSimpleOn hG hR U) (hUh : IsMetricSimpleOn hGh hR Uh)
    (hQU : closure (openCube 3 L') ⊆ U) (hQUh : closure (openCube 3 L') ⊆ Uh)
    {T Th : ℝ} (hNT : IsMetricNonTrappingOn hG hR U T) (hNTh : IsMetricNonTrappingOn hGh hR Uh Th)
    (hcube : IsMetricCubeConvex hG hR L) (hcubeh : IsMetricCubeConvex hGh hR L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (clmMetric gh) p p' =
        riemDist (closure (openCube 3 L)) (clmMetric g) p p')
    {y θh θ : E3} (hq : (y, θh) ∈ unitInflow (G := Gh) L) (hq' : (y, θ) ∈ unitInflow (G := G) L)
    (htan : ∀ i s, y ∈ openFace L i s → ∀ j, j ≠ i → θ j = θh j) :
    metricExitPoint hGh hR L (y, θh) = metricExitPoint hG hR L (y, θ) := by
  have hcl : closure (openCube 3 L) ⊆ closure (openCube 3 L') :=
    (closure_openCube_subset_openCube_of_lt hLL).trans subset_closure
  have hQLU : closure (openCube 3 L) ⊆ U := hcl.trans hQU
  have hQLUh : closure (openCube 3 L) ⊆ Uh := hcl.trans hQUh
  have hoU : ∀ {L₀}, L₀ ≤ L' → openCube 3 L₀ ⊆ U := fun h =>
    (openCube_mono h).trans (subset_closure.trans hQU)
  have hoUh : ∀ {L₀}, L₀ ≤ L' → openCube 3 L₀ ⊆ Uh := fun h =>
    (openCube_mono h).trans (subset_closure.trans hQUh)
  have hb := isNonTrappingBand_of_nonTrappingOn hG hR hNT (hoU hLL.le)
  have hbh := isNonTrappingBand_of_nonTrappingOn hGh hR hNTh (hoUh hLL.le)
  have hb' := isNonTrappingBand_of_nonTrappingOn hG hR hNT (hoU le_rfl)
  have hmg := clmMetric_mulVec hgG
  have hmgh := clmMetric_mulVec hghGh
  have hmin := metricChordsMinimize_of_isMetricSimpleOn hG hR (by norm_num) hL hRL
    (continuous_clmMetric hgc) hmg hb hU hLL hQU hb'
  have hfv := hasBoundaryFirstVariation_of_simple hG hR hL hRL hb hU hQLU hcube hmg
  have hfvh := hasBoundaryFirstVariation_of_simple hGh hR hL hRL hbh hUh hQLUh hcubeh hmgh
  exact exitPoint_eq_of_boundaryDist_eq_tangential hR hGh hG hL hRL hmg hb hmin hfvh hfv hdist
    hq hq' rfl htan

include hG hGh in
/-- **The extended isometry is a bijection of the cube (rungs 4b + 4c).** Let `g`, `ĝ` be simple
on open sets `U`, `Û` containing a larger closed cube `Q̄_{L'}`, both cube-convex on `Q_L`, with
`d_g = d_ĝ` on `∂Q × ∂Q`. Let `Ψ` fix a bottom-face point `y` and the face near `y`, keep the side
`x₀ ≥ -L/2`, and satisfy `ĝ = Ψ^*g` at `y`. Then the closed cube lies in the iso region of
`MetricGlobalIsometry3D` (base point `y`), and the candidate isometry
`Φ = exp^g_y ∘ λ ∘ (exp^ĝ_y)⁻¹` is a bijection of the closed cube onto itself. -/
theorem closure_subset_isoRegion_and_bijOn {g gh : E3 → E3 →L[ℝ] E3} (hg : IsCometric g)
    (hgh : IsCometric gh)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3)
    (hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ E3)
    (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ E3)
    {L L' : ℝ} (hL : 0 < L) (hLL : L < L') (hRL : Real.sqrt 3 * L / 2 ≤ R)
    {U : Set E3} {T : ℝ} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R) (hUs : IsSimplyConnected U)
    (hconj : MetricNoConjugatePointsOn hG hR U) (hconv : IsMetricPolarConvexOn hG hR U)
    (hNT : IsMetricNonTrappingOn hG hR U T)
    {Uh : Set E3} {Th : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R)
    (hUhs : IsSimplyConnected Uh) (hconjh : MetricNoConjugatePointsOn hGh hR Uh)
    (hconvh : IsMetricPolarConvexOn hGh hR Uh) (hNTh : IsMetricNonTrappingOn hGh hR Uh Th)
    (hQU : closure (openCube 3 L') ⊆ U) (hQUh : closure (openCube 3 L') ⊆ Uh)
    (hcube : IsMetricCubeConvex hG hR L) (hcubeh : IsMetricCubeConvex hGh hR L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (clmMetric gh) p p' =
        riemDist (closure (openCube 3 L)) (clmMetric g) p p')
    {y : E3} (hy : y ∈ openFace L 0 false) {Ψ : E3 → E3} {V : Set E3} (hVo : IsOpen V)
    (hyV : y ∈ V) (hΨy : Ψ y = y) (hΨd : DifferentiableAt ℝ Ψ y)
    (hpb : ∀ u u' : E3, ⟪gh y u, u'⟫ = ⟪g (Ψ y) (fderiv ℝ Ψ y u), fderiv ℝ Ψ y u'⟫)
    (hfix : ∀ z ∈ V, z 0 = -(L / 2) → Ψ z = z)
    (hin : ∀ z ∈ V, -(L / 2) ≤ z 0 → -(L / 2) ≤ (Ψ z) 0) :
    closure (openCube 3 L) ⊆ isoRegion hG hGh hR (g := g) Ψ y Uh U ∧
      BijOn (isoMap hG hGh hR (g := g) Ψ y Uh) (closure (openCube 3 L))
        (closure (openCube 3 L)) := by
  set Q := closure (openCube 3 L) with hQ
  have hcl : Q ⊆ closure (openCube 3 L') :=
    (closure_openCube_subset_openCube_of_lt hLL).trans subset_closure
  have hQLU : Q ⊆ U := hcl.trans hQU
  have hQLUh : Q ⊆ Uh := hcl.trans hQUh
  have hyQ : y ∈ Q := frontier_subset_closure (openFace_subset_frontier hL 0 false hy)
  have hyU := hQLU hyQ
  have hyUh := hQLUh hyQ
  have hyR : ‖y‖ < R := norm_lt_of_mem_open_subset hR hUho hUhb hyUh
  have hy0 : y 0 = -(L / 2) := by
    have h := hy.1; rw [faceSign_false] at h; linarith
  have hSU := isMetricSimpleOn_of_noConjugatePoints hG hR hUo hUb hUs hconj hconv hNT
  have hSUh := isMetricSimpleOn_of_noConjugatePoints hGh hR hUho hUhb hUhs hconjh hconvh hNTh
  have hb := isNonTrappingBand_of_nonTrappingOn hG hR hNT (subset_closure.trans hQLU)
  have hbh := isNonTrappingBand_of_nonTrappingOn hGh hR hNTh (subset_closure.trans hQLUh)
  obtain ⟨hK, hA1, htanA, a, ha, hA3⟩ :=
    liftL_props hy0 hVo hyV hΨy hΨd hpb hfix hin hgh hGg hghGh (G := G) (Gh := Gh)
  obtain ⟨A', hA'A, hAA'⟩ := exists_inverse_liftL hK
  set A := liftL Gh g Ψ y with hA
  have hface : ∀ i s, y ∈ openFace L i s → i = 0 := fun i s h =>
    ((openFace_unique hL hy h).1).symm
  -- the lens data, both directions
  have hlens : ∀ θ, (y, θ) ∈ unitInflow (G := Gh) L →
      metricTravelTime hGh hR L (y, θ) = metricTravelTime hG hR L (y, A θ) := by
    intro θ hq
    have hθ : metricHam Gh (y, θ) = 1 / 2 := le_antisymm hq.2.2 hq.2.1
    obtain ⟨⟨i, s, hfi, hinw⟩, -⟩ := hq
    obtain rfl := hface i s hfi
    obtain ⟨-, rfl⟩ := openFace_unique hL hy hfi
    rw [momGrad_metricHam hGh, faceSign_false] at hinw
    have hq' : (y, A θ) ∈ unitInflow (G := G) L :=
      ⟨⟨0, false, hy, by
          rw [momGrad_metricHam hG, faceSign_false]
          change -1 * (G y (A θ)) 0 < 0
          rw [hA3]; change -1 * (Gh y θ) 0 < 0 at hinw; nlinarith⟩,
        by rw [hA1, hθ]; exact ⟨le_rfl, le_rfl⟩⟩
    exact travelTime_eq_of_riemDist_eq hG hGh hR hg.smooth.continuous hgh.smooth.continuous hgG
      hghGh hL hLL hRL hSU hSUh hQU hQUh hNT hNTh hcube hcubeh hdist ⟨⟨0, false, hy, by
        rw [momGrad_metricHam hGh, faceSign_false]; exact hinw⟩, by rw [hθ]; exact ⟨le_rfl, le_rfl⟩⟩
      hq' (fun i s hfi j hj => by obtain rfl := hface i s hfi; exact htanA θ j hj)
  have hA1' : ∀ θ, metricHam Gh (y, A' θ) = metricHam G (y, θ) := fun θ => by
    rw [← hA1, hAA']
  have hA3' : ∀ θ, (Gh y (A' θ)) 0 = a⁻¹ * (G y θ) 0 := fun θ => by
    have h := hA3 (A' θ); rw [hAA'] at h; rw [h]; field_simp
  have htanA' : ∀ θ : E3, ∀ j : Fin 3, j ≠ 0 → A' θ j = θ j := fun θ j hj => by
    have h := htanA (A' θ) j hj; rw [hAA'] at h; exact h.symm
  have hlens' : ∀ θ, (y, θ) ∈ unitInflow (G := G) L →
      metricTravelTime hG hR L (y, θ) = metricTravelTime hGh hR L (y, A' θ) := by
    intro θ hq
    have hθ : metricHam G (y, θ) = 1 / 2 := le_antisymm hq.2.2 hq.2.1
    have hq0 := hq
    obtain ⟨⟨i, s, hfi, hinw⟩, -⟩ := hq
    obtain rfl := hface i s hfi
    obtain ⟨-, rfl⟩ := openFace_unique hL hy hfi
    rw [momGrad_metricHam hG, faceSign_false] at hinw
    have hq' : (y, A' θ) ∈ unitInflow (G := Gh) L :=
      ⟨⟨0, false, hy, by
          rw [momGrad_metricHam hGh, faceSign_false]
          change -1 * (Gh y (A' θ)) 0 < 0
          rw [hA3']; change -1 * (G y θ) 0 < 0 at hinw
          have : 0 < a⁻¹ := inv_pos.2 ha
          nlinarith⟩,
        by rw [hA1', hθ]; exact ⟨le_rfl, le_rfl⟩⟩
    exact travelTime_eq_of_riemDist_eq hGh hG hR hgh.smooth.continuous hg.smooth.continuous hghGh
      hgG hL hLL hRL hSUh hSU hQUh hQU hNTh hNT hcubeh hcube
      (fun p hp p' hp' => (hdist p hp p' hp').symm) hq0 hq'
      (fun i s hfi j hj => by obtain rfl := hface i s hfi; exact htanA' θ j hj)
  -- the matched segments, both directions
  have hseg := chord_mem_closure_of_lens hG hGh hR hL hRL hUho hUhb hUhs hconjh hconvh hNTh hQLUh
    hcubeh hbh hb hy hyR A hA1 ha hA3 hlens
  have hseg' := chord_mem_closure_of_lens hGh hG hR hL hRL hUo hUb hUs hconj hconv hNT hQLU
    hcube hb hbh hy hyR A' hA1' (inv_pos.2 ha) hA3' hlens'
  have hiso : isoMap hG hGh hR (g := g) Ψ y Uh = lensMap hG hGh hR y Uh A := by
    funext x; simp only [isoMap, lensMap, hΨy, hA]
  refine ⟨fun x hx => ⟨hQLUh hx, ?_⟩, ?_⟩
  · rw [hΨy]; exact mem_metricExpDomain_of_segIn hG hR hQLU (hseg x hx)
  · rw [hiso]
    exact bijOn_lensMap hG hGh hR hUo hUb hUs hconj hconv hNT hUho hUhb hUhs hconjh hconvh hNTh
      hyU hyUh hQLU hQLUh hA'A hAA' hseg hseg'

include hG hGh in
/-- **The extended isometry fixes the boundary (rung 4c).** In the setting of
`closure_subset_isoRegion_and_bijOn`, assume moreover that the bottom face is strictly convex for
`ĝ` at `y`: no `ĝ`-geodesic from `y` that starts tangent to the face stays in the closed cube.
Then `Φ = id` on `∂Q`: a boundary point `z` is the exit point of the inward `ĝ`-datum from `y`
towards it, equal boundary distances make it the exit point of the matched `g`-datum too, and the
travel times agree. -/
theorem isoMap_eq_self_of_mem_frontier {g gh : E3 → E3 →L[ℝ] E3} (hg : IsCometric g)
    (hgh : IsCometric gh)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3)
    (hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ E3)
    (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ E3)
    {L L' : ℝ} (hL : 0 < L) (hLL : L < L') (hRL : Real.sqrt 3 * L / 2 ≤ R)
    {U : Set E3} {T : ℝ} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R) (hUs : IsSimplyConnected U)
    (hconj : MetricNoConjugatePointsOn hG hR U) (hconv : IsMetricPolarConvexOn hG hR U)
    (hNT : IsMetricNonTrappingOn hG hR U T)
    {Uh : Set E3} {Th : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R)
    (hUhs : IsSimplyConnected Uh) (hconjh : MetricNoConjugatePointsOn hGh hR Uh)
    (hconvh : IsMetricPolarConvexOn hGh hR Uh) (hNTh : IsMetricNonTrappingOn hGh hR Uh Th)
    (hQU : closure (openCube 3 L') ⊆ U) (hQUh : closure (openCube 3 L') ⊆ Uh)
    (hcube : IsMetricCubeConvex hG hR L) (hcubeh : IsMetricCubeConvex hGh hR L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (clmMetric gh) p p' =
        riemDist (closure (openCube 3 L)) (clmMetric g) p p')
    {y : E3} (hy : y ∈ openFace L 0 false)
    (hstrict : ∀ θ, metricHam Gh (y, θ) = 1 / 2 → (Gh y θ) 0 = 0 → ∀ T > 0,
      ¬ ∀ t ∈ Icc 0 T, (metricFlow hGh hR t (y, θ)).1 ∈ closure (openCube 3 L))
    {Ψ : E3 → E3} {V : Set E3} (hVo : IsOpen V)
    (hyV : y ∈ V) (hΨy : Ψ y = y) (hΨd : DifferentiableAt ℝ Ψ y)
    (hpb : ∀ u u' : E3, ⟪gh y u, u'⟫ = ⟪g (Ψ y) (fderiv ℝ Ψ y u), fderiv ℝ Ψ y u'⟫)
    (hfix : ∀ z ∈ V, z 0 = -(L / 2) → Ψ z = z)
    (hin : ∀ z ∈ V, -(L / 2) ≤ z 0 → -(L / 2) ≤ (Ψ z) 0) :
    ∀ z ∈ frontier (openCube 3 L), isoMap hG hGh hR (g := g) Ψ y Uh z = z := by
  set Q := closure (openCube 3 L) with hQ
  have hcl : Q ⊆ closure (openCube 3 L') :=
    (closure_openCube_subset_openCube_of_lt hLL).trans subset_closure
  have hQLU : Q ⊆ U := hcl.trans hQU
  have hQLUh : Q ⊆ Uh := hcl.trans hQUh
  have hyQ : y ∈ Q := frontier_subset_closure (openFace_subset_frontier hL 0 false hy)
  have hyUh := hQLUh hyQ
  have hyR : ‖y‖ < R := norm_lt_of_mem_open_subset hR hUho hUhb hyUh
  have hy0 : y 0 = -(L / 2) := by
    have h := hy.1; rw [faceSign_false] at h; linarith
  have hSU := isMetricSimpleOn_of_noConjugatePoints hG hR hUo hUb hUs hconj hconv hNT
  have hSUh := isMetricSimpleOn_of_noConjugatePoints hGh hR hUho hUhb hUhs hconjh hconvh hNTh
  obtain ⟨-, hA1, htanA, a, ha, hA3⟩ :=
    liftL_props hy0 hVo hyV hΨy hΨd hpb hfix hin hgh hGg hghGh (G := G) (Gh := Gh)
  set A := liftL Gh g Ψ y with hA
  have hface : ∀ i s, y ∈ openFace L i s → i = 0 := fun i s h =>
    ((openFace_unique hL hy h).1).symm
  have hB := bijOn_metricExp_expDomain hGh hR hUho hUhb hUhs hconjh hconvh hNTh hyUh
  set inv := invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) with hinv
  intro z hz
  have hzQ : z ∈ Q := frontier_subset_closure hz
  have hzU := hQLUh hzQ
  have hzO : z ∉ openCube 3 L := by
    have h := hz; rw [(isOpen_openCube L).frontier_eq] at h; exact h.2
  have hdz : inv z ∈ metricExpDomain hGh hR y Uh ∧ metricExp hGh hR y (inv z) = z :=
    ⟨hB.surjOn.mapsTo_invFunOn hzU, hB.surjOn.rightInvOn_invFunOn hzU⟩
  have hiso : isoMap hG hGh hR (g := g) Ψ y Uh z = metricExp hG hR y (A (inv z)) := by
    simp only [isoMap, hΨy, hA, hinv]
  rw [hiso]
  by_cases hzy : z = y
  · have h0 : inv y = 0 := by
      have := hB.injOn.leftInvOn_invFunOn (mem_insert (0 : E3) _)
      rwa [metricExp_zero] at this
    rw [hzy, h0, map_zero, metricExp_zero]
  have hζ0 : inv z ≠ 0 := fun h => by
    have := hdz.2; rw [h, metricExp_zero] at this; exact hzy this.symm
  have hpol : inv z ∈ metricPolarDomain hGh hR y Uh := hdz.1.resolve_left hζ0
  set N := metricNorm Gh y (inv z) with hNdef
  set θ := metricDir Gh y (inv z) with hθdef
  have hN : 0 < N := metricNorm_pos hGh (p := y) hζ0
  have hθ : metricHam Gh (y, θ) = 1 / 2 := metricHam_metricDir hGh (p := y) hζ0
  have hζθ : inv z = N • θ := (smul_metricDir hGh y (inv z)).symm
  have hball : ∀ t ∈ Icc 0 N, ‖(metricFlow hGh hR t (y, θ)).1‖ ≤ R := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | hpos
    · rw [← h0, metricFlow_zero]; exact hyR.le
    · have hs : t / N ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hpos hN, (div_le_one hN).2 ht.2⟩
      have h := hpol.2 _ hs
      rw [metricExp_smul hGh hR _ _ hs.1, div_mul_cancel₀ _ hN.ne'] at h
      exact mem_closedBall_zero_iff.1 (hUhb h)
  have hendN : (metricFlow hGh hR N (y, θ)).1 = z := hdz.2
  have hchord : ∀ t ∈ Icc 0 N, (metricFlow hGh hR t (y, θ)).1 ∈ Q :=
    hcubeh.closed y θ hθ N hN.le hball hyQ (by rw [hendN]; exact hzQ)
  have hnn := inward_of_chord_mem_closure hGh hR hy0 hyR.le hθ hN hchord
  have hpos : 0 < (Gh y θ) 0 :=
    lt_of_le_of_ne hnn fun h => hstrict θ hθ h.symm N hN hchord
  have hq : (y, θ) ∈ unitInflow (G := Gh) L :=
    ⟨⟨0, false, hy, by rw [momGrad_metricHam hGh, faceSign_false]; linarith⟩,
      by rw [hθ]; exact ⟨le_rfl, le_rfl⟩⟩
  have hinh := hcubeh.inflow (y, θ) hq N hball (by rw [hendN]; exact hzQ)
  have hτ : metricTravelTime hGh hR L (y, θ) = N :=
    metricTravelTime_eq_of_inside hGh hR hN hinh (by rw [hendN]; exact hzO)
  have hexh : metricExitPoint hGh hR L (y, θ) = z := by
    rw [metricExitPoint, hτ, hendN]
  have hAθ : metricHam G (y, A θ) = 1 / 2 := by rw [hA1, hθ]
  have hq' : (y, A θ) ∈ unitInflow (G := G) L :=
    ⟨⟨0, false, hy, by
        rw [momGrad_metricHam hG, faceSign_false]
        change -1 * (G y (A θ)) 0 < 0
        rw [hA3]; nlinarith⟩,
      by rw [hAθ]; exact ⟨le_rfl, le_rfl⟩⟩
  have htan : ∀ i s, y ∈ openFace L i s → ∀ j, j ≠ i → A θ j = θ j := fun i s hfi j hj => by
    obtain rfl := hface i s hfi; exact htanA θ j hj
  have hex := exitPoint_eq_of_riemDist_eq hG hGh hR hg.smooth.continuous hgG hghGh hL hLL hRL
    hSU hSUh hQU hQUh hNT hNTh hcube hcubeh hdist hq hq' htan
  have hτg := travelTime_eq_of_riemDist_eq hG hGh hR hg.smooth.continuous hgh.smooth.continuous
    hgG hghGh hL hLL hRL hSU hSUh hQU hQUh hNT hNTh hcube hcubeh hdist hq hq' htan
  have hAζ : A (inv z) = N • A θ := by rw [hζθ, map_smul]
  rw [hAζ, metricExp_smul hG hR _ _ hN, metricNorm_eq_one hAθ, metricDir_eq_self hAθ, mul_one,
    ← hexh, hex, metricExitPoint, ← hτg, hτ]

/-- A bijection of `closure K` onto itself that fixes `frontier K` pointwise is a bijection of the
open set `K` onto itself. -/
lemma bijOn_of_bijOn_closure_of_fix {K : Set E3} (hK : IsOpen K) {Φ : E3 → E3}
    (hB : BijOn Φ (closure K) (closure K)) (hfix : ∀ z ∈ frontier K, Φ z = z) : BijOn Φ K K := by
  have hfr : ∀ z ∈ closure K, z ∉ K → z ∈ frontier K := fun z hz hzK => by
    rw [hK.frontier_eq]; exact ⟨hz, hzK⟩
  have hnot : ∀ z ∈ frontier K, z ∉ K := fun z hz => by
    rw [hK.frontier_eq] at hz; exact hz.2
  refine ⟨fun x hx => ?_, hB.injOn.mono subset_closure, fun w hw => ?_⟩
  · by_contra hΦx
    have hmem := hB.mapsTo (subset_closure hx)
    have h1 := hfix _ (hfr _ hmem hΦx)
    have := hB.injOn hmem (subset_closure hx) h1
    exact hΦx (by rw [this]; exact hx)
  · obtain ⟨x, hx, rfl⟩ := hB.surjOn (subset_closure hw)
    by_cases hxK : x ∈ K
    · exact ⟨x, hxK, rfl⟩
    · exact absurd (hfix x (hfr x hx hxK) ▸ hw) (hnot x (hfr x hx hxK))

include hG hGh in
/-- **Global analytic boundary rigidity from a bottom-face base point (rungs 4b + 4c).** Let `g`,
`ĝ` be real-analytic metrics, simple on open sets `U`, `Û` containing a larger closed cube
`Q̄_{L'}`, cube-convex on `Q = Q_L`, with equal boundary distance functions on `∂Q × ∂Q`, the
bottom face strictly `ĝ`-convex at a bottom-face point `y`. Let `Ψ` be a `C²` local isometry
`ĝ = Ψ^*g` on an open `V ∋ y` that fixes the bottom face in `V` and keeps the side `x₀ ≥ -L/2`.
Then there is `Φ`, a bijection of the closed cube and of the open cube onto themselves, equal to
the identity on `∂Q`, with `ĝ = Φ^*g` on an open set containing the closed cube. -/
theorem exists_isometry_of_riemDist_eq_face {g gh : E3 → E3 →L[ℝ] E3} (hg : IsCometric g)
    (hgh : IsCometric gh)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3)
    (hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ E3)
    (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ E3)
    (hGhgh : ∀ x, (Gh x).comp (gh x) = ContinuousLinearMap.id ℝ E3)
    {L L' : ℝ} (hL : 0 < L) (hLL : L < L') (hRL : Real.sqrt 3 * L / 2 ≤ R)
    {U : Set E3} {T : ℝ} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R) (hUs : IsSimplyConnected U)
    (hconj : MetricNoConjugatePointsOn hG hR U) (hconv : IsMetricPolarConvexOn hG hR U)
    (hNT : IsMetricNonTrappingOn hG hR U T) (hga : AnalyticOnNhd ℝ g U)
    {Uh : Set E3} {Th : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R)
    (hUhs : IsSimplyConnected Uh) (hconjh : MetricNoConjugatePointsOn hGh hR Uh)
    (hconvh : IsMetricPolarConvexOn hGh hR Uh) (hNTh : IsMetricNonTrappingOn hGh hR Uh Th)
    (hgha : AnalyticOnNhd ℝ gh Uh)
    (hQU : closure (openCube 3 L') ⊆ U) (hQUh : closure (openCube 3 L') ⊆ Uh)
    (hcube : IsMetricCubeConvex hG hR L) (hcubeh : IsMetricCubeConvex hGh hR L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (clmMetric gh) p p' =
        riemDist (closure (openCube 3 L)) (clmMetric g) p p')
    {y : E3} (hy : y ∈ openFace L 0 false)
    (hstrict : ∀ θ, metricHam Gh (y, θ) = 1 / 2 → (Gh y θ) 0 = 0 → ∀ T > 0,
      ¬ ∀ t ∈ Icc 0 T, (metricFlow hGh hR t (y, θ)).1 ∈ closure (openCube 3 L))
    {Ψ : E3 → E3} {V : Set E3} (hVo : IsOpen V) (hyV : y ∈ V) (hΨy : Ψ y = y)
    (hΨ : ∀ z ∈ V, ContDiffAt ℝ 2 Ψ z)
    (hpb : ∀ z ∈ V, ∀ u u' : E3, ⟪gh z u, u'⟫ = ⟪g (Ψ z) (fderiv ℝ Ψ z u), fderiv ℝ Ψ z u'⟫)
    (hfix : ∀ z ∈ V, z 0 = -(L / 2) → Ψ z = z)
    (hin : ∀ z ∈ V, -(L / 2) ≤ z 0 → -(L / 2) ≤ (Ψ z) 0) :
    ∃ Φ : E3 → E3, BijOn Φ (closure (openCube 3 L)) (closure (openCube 3 L)) ∧
      (∀ z ∈ frontier (openCube 3 L), Φ z = z) ∧ BijOn Φ (openCube 3 L) (openCube 3 L) ∧
      ∃ O, IsOpen O ∧ closure (openCube 3 L) ⊆ O ∧
        ∀ x ∈ O, ∀ u : E3, ⟪gh x u, u⟫ = pullQuad Φ g x u := by
  have hΨd : DifferentiableAt ℝ Ψ y := (hΨ y hyV).differentiableAt (by norm_num)
  obtain ⟨hsub, hbij⟩ := closure_subset_isoRegion_and_bijOn hG hGh hR hg hgh hgG hGg hghGh hL hLL
    hRL hUo hUb hUs hconj hconv hNT hUho hUhb hUhs hconjh hconvh hNTh hQU hQUh hcube hcubeh hdist
    hy hVo hyV hΨy hΨd (hpb y hyV) hfix hin
  have hfr := isoMap_eq_self_of_mem_frontier hG hGh hR hg hgh hgG hGg hghGh hL hLL hRL hUo hUb hUs
    hconj hconv hNT hUho hUhb hUhs hconjh hconvh hNTh hQU hQUh hcube hcubeh hdist hy hstrict hVo
    hyV hΨy hΨd (hpb y hyV) hfix hin
  have hyQ : y ∈ closure (openCube 3 L) :=
    frontier_subset_closure (openFace_subset_frontier hL 0 false hy)
  have hcl : closure (openCube 3 L) ⊆ closure (openCube 3 L') :=
    (closure_openCube_subset_openCube_of_lt hLL).trans subset_closure
  have hyUh : y ∈ Uh := hQUh (hcl hyQ)
  have hΨU : Ψ y ∈ U := by rw [hΨy]; exact hQU (hcl hyQ)
  obtain ⟨-, hWo, hW⟩ := metric_eq_pullQuad_isoMap hG hGh hR hg hgh hgG hGg hghGh hGhgh hUho hUhb
    hUhs hconjh hconvh hNTh hgha hUo hUb hga hyUh hVo hyV hΨ hpb hΨU
  exact ⟨_, hbij, hfr, bijOn_of_bijOn_closure_of_fix (isOpen_openCube L) hbij hfr, _, hWo, hsub,
    hW⟩

end Data

end

end MathlibExt.Analysis.Scattering.BoundaryLensMatch3D
