/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncMetricFlow3D
public import MathlibExt.Analysis.Scattering.MetricExpDiffeo3D

/-!
# Local isometries map geodesics to geodesics and commute with `exp` (BR2-global, rung 3b)

Let `g, ĝ` be smooth metrics on `ℝᵈ` with cometrics `G = g⁻¹`, `Ĝ = ĝ⁻¹`, and let `Ψ` be `C²` on an
open set `V` with `g = Ψ^*ĝ` on `V`:

  `⟪g y u, u'⟫ = ⟪ĝ (Ψ y) (DΨ(y) u), DΨ(y) u'⟫`  for `y ∈ V`.

The **cotangent lift** sends `(y, η)` to `(Ψ y, ĝ(Ψ y) (DΨ(y) (G(y) η)))`: the point moves by `Ψ`,
the velocity `G(y) η` is pushed forward by `DΨ(y)`, and the result is turned back into a covector
by `ĝ`. No inverse of `DΨ` is used.

* `hasDerivAt_coLift`: the lift of a solution of `g`'s Hamilton equations that sits in `V` solves
  `ĝ`'s Hamilton equations (route: Hamilton ⇒ Euler–Lagrange for `g`, transport through `Ψ` using
  the symmetry of the second derivative of `Ψ`, `BncMetricFlow3D.hamilton_of_eulerLagrange` back to
  Hamilton for `ĝ`; `DΨ(y)` is onto because `g` is positive definite);
* `metricHam_coLift`: the lift preserves the energy;
* `coLift_metricFlow`: the lift conjugates the two geodesic flows while the trajectory stays in `V`
  and both trajectories stay in `closedBall 0 R`;
* `map_metricExp`: `Ψ (exp^g_p ζ) = exp^ĝ_{Ψ p} (ĝ(Ψ p) (DΨ(p) (G(p) ζ)))` along a segment in `V`.

Standard Riemannian geometry (an isometry maps geodesics to geodesics); formalization only. Input
to the global step of real-analytic boundary rigidity (Lassas–Sharafutdinov–Uhlmann 2003).
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.MetricIsometryFlow

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.BncMetricFlow3D

noncomputable section

variable {d : ℕ}

/-- The cotangent lift `(y, η) ↦ (Ψ y, ĝ(Ψ y) (DΨ(y) (G(y) η)))`. -/
def coLift (G gh : Ed d → Ed d →L[ℝ] Ed d) (Ψ : Ed d → Ed d) (q : Phase d) : Phase d :=
  (Ψ q.1, gh (Ψ q.1) (fderiv ℝ Ψ q.1 (G q.1 q.2)))

variable {G g Gh gh : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (hg : IsCometric g)
  (hGh : IsCometric Gh) (hgh : IsCometric gh)
  (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ (Ed d))
  (hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ (Ed d))
  (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ (Ed d))
  (hGhgh : ∀ x, (Gh x).comp (gh x) = ContinuousLinearMap.id ℝ (Ed d))
  {Ψ : Ed d → Ed d} {V : Set (Ed d)} (hVo : IsOpen V) (hΨ : ∀ y ∈ V, ContDiffAt ℝ 2 Ψ y)
  (hpb : ∀ y ∈ V, ∀ u u' : Ed d,
    ⟪g y u, u'⟫ = ⟪gh (Ψ y) (fderiv ℝ Ψ y u), fderiv ℝ Ψ y u'⟫)

lemma comp_apply_eq_self {A B : Ed d →L[ℝ] Ed d} (h : A.comp B = ContinuousLinearMap.id ℝ (Ed d))
    (u : Ed d) : A (B u) = u := by
  simpa using congrArg (fun L : Ed d →L[ℝ] Ed d => L u) h

include hgG hpb in
/-- The lifted covector pairs with `DΨ(y) b` as `η` pairs with `b`. -/
lemma inner_coLift {y : Ed d} (hy : y ∈ V) (η b : Ed d) :
    ⟪gh (Ψ y) (fderiv ℝ Ψ y (G y η)), fderiv ℝ Ψ y b⟫ = ⟪η, b⟫ := by
  rw [← hpb y hy, comp_apply_eq_self (hgG y)]

include hG hgG hGg in
/-- **Hamilton ⇒ Euler–Lagrange:** the momentum equation `η̇ = -∂_x H` read through `g`. -/
lemma inner_neg_posGrad (hgd : Differentiable ℝ g) (q : Phase d) (b : Ed d) :
    ⟪-posGrad (metricHam G) q, b⟫ = 1 / 2 * ⟪G q.1 q.2, fderiv ℝ g q.1 b (G q.1 q.2)⟫ := by
  rw [inner_neg_left, inner_posGrad_metricHam hG, fderiv_cometric_eq hG hgd hgG hGg]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, inner_neg_right]
  rw [← hG.symm]
  ring

lemma differentiableAt_of_contDiffAt_two {f : Ed d → Ed d} {y : Ed d} (h : ContDiffAt ℝ 2 f y) :
    DifferentiableAt ℝ f y :=
  h.differentiableAt (by norm_num)

lemma differentiableAt_fderiv_of_contDiffAt_two {f : Ed d → Ed d} {y : Ed d}
    (h : ContDiffAt ℝ 2 f y) : DifferentiableAt ℝ (fderiv ℝ f) y :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

include hg hgh hVo hΨ hpb in
/-- **The derivative of the metric through `Ψ`:** along `y + s b`,
`½ ⟪w, ∂_b g(y) w⟫ = ½ ⟪∂_{DΨ b} ĝ (DΨ w), DΨ w⟫ + ⟪ĝ (DΨ w), D²Ψ(y)[b] w⟫`. -/
lemma half_inner_fderiv_metric {y : Ed d} (hy : y ∈ V) (b w : Ed d) :
    1 / 2 * ⟪w, fderiv ℝ g y b w⟫ =
      1 / 2 * ⟪fderiv ℝ gh (Ψ y) (fderiv ℝ Ψ y b) (fderiv ℝ Ψ y w), fderiv ℝ Ψ y w⟫ +
        ⟪gh (Ψ y) (fderiv ℝ Ψ y w), fderiv ℝ (fderiv ℝ Ψ) y b w⟫ := by
  have hl : HasDerivAt (fun s : ℝ => y + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add y
  have hgl : HasDerivAt (fun s : ℝ => g (y + s • b)) (fderiv ℝ g y b) 0 :=
    ((hg.smooth.differentiable (by simp)) y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have f1 := (hgl.clm_apply (hasDerivAt_const (0 : ℝ) w)).inner ℝ (hasDerivAt_const (0 : ℝ) w)
  have hΨy := hΨ y hy
  have hΨl : HasDerivAt (fun s : ℝ => Ψ (y + s • b)) (fderiv ℝ Ψ y b) 0 :=
    (differentiableAt_of_contDiffAt_two hΨy).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hDl : HasDerivAt (fun s : ℝ => fderiv ℝ Ψ (y + s • b)) (fderiv ℝ (fderiv ℝ Ψ) y b) 0 :=
    (differentiableAt_fderiv_of_contDiffAt_two hΨy).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp)
  have hU := hDl.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have hM : HasDerivAt (fun s : ℝ => gh (Ψ (y + s • b))) (fderiv ℝ gh (Ψ y) (fderiv ℝ Ψ y b)) 0 :=
    ((hgh.smooth.differentiable (by simp)) (Ψ y)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hΨl
      (by simp)
  have k1 := (hM.clm_apply hU).inner ℝ hU
  have hev : (fun s : ℝ => ⟪gh (Ψ (y + s • b)) (fderiv ℝ Ψ (y + s • b) w),
      fderiv ℝ Ψ (y + s • b) w⟫) =ᶠ[𝓝 0] fun s : ℝ => ⟪g (y + s • b) w, w⟫ := by
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • b ∈ V :=
      hl.continuousAt.preimage_mem_nhds (by simpa using hVo.mem_nhds hy)
    filter_upwards [hmem] with s hs
    exact (hpb _ hs w w).symm
  have huniq := (k1.congr_of_eventuallyEq hev.symm).unique f1
  simp only [zero_smul, add_zero, map_zero, inner_zero_right, zero_add] at huniq
  have hs := hgh.symm (Ψ y) (fderiv ℝ (fderiv ℝ Ψ) y b w) (fderiv ℝ Ψ y w)
  rw [inner_add_left] at huniq
  have h2 := real_inner_comm (fderiv ℝ (fderiv ℝ Ψ) y b w) (gh (Ψ y) (fderiv ℝ Ψ y w))
  have h3 := real_inner_comm w (fderiv ℝ g y b w)
  linarith

include hG hg hgh hGh hgG hGg hghGh hGhgh hVo hΨ hpb in
/-- **The lift of a `g`-geodesic is a `ĝ`-geodesic**, at every time `t` at which the curve solves
`g`'s Hamilton equations inside `V`. -/
theorem hasDerivAt_coLift {q : ℝ → Phase d} {t : ℝ}
    (hq : HasDerivAt q (hamField (metricHam G) (q t)) t) (hV : (q t).1 ∈ V) :
    HasDerivAt (fun s => coLift G gh Ψ (q s))
      (hamField (metricHam Gh) (coLift G gh Ψ (q t))) t := by
  set y : ℝ → Ed d := fun s => (q s).1 with hydef
  set η : ℝ → Ed d := fun s => (q s).2 with hηdef
  have hy : HasDerivAt y (G (y t) (η t)) t := by
    have h := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hq
    change HasDerivAt (fun s => (q s).1) _ t
    simpa [Function.comp_def, hamField, momGrad_metricHam hG] using h
  have hη : HasDerivAt η (-posGrad (metricHam G) (q t)) t := by
    have h := (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hq
    change HasDerivAt (fun s => (q s).2) _ t
    simpa [Function.comp_def, hamField] using h
  set w : Ed d := G (y t) (η t) with hwdef
  have hΨt := hΨ (y t) hV
  have hx : HasDerivAt (fun s => Ψ (y s)) (fderiv ℝ Ψ (y t) w) t :=
    (differentiableAt_of_contDiffAt_two hΨt).hasFDerivAt.comp_hasDerivAt t hy
  have hDs : HasDerivAt (fun s => fderiv ℝ Ψ (y s)) (fderiv ℝ (fderiv ℝ Ψ) (y t) w) t :=
    (differentiableAt_fderiv_of_contDiffAt_two hΨt).hasFDerivAt.comp_hasDerivAt t hy
  have hGs : HasDerivAt (fun s => G (y s)) (fderiv ℝ G (y t) w) t :=
    ((hG.smooth.differentiable (by simp)) (y t)).hasFDerivAt.comp_hasDerivAt t hy
  have hw := hGs.clm_apply hη
  have hv := hDs.clm_apply hw
  have hM : HasDerivAt (fun s => gh (Ψ (y s))) (fderiv ℝ gh (Ψ (y t)) (fderiv ℝ Ψ (y t) w)) t :=
    ((hgh.smooth.differentiable (by simp)) (Ψ (y t))).hasFDerivAt.comp_hasDerivAt t hx
  obtain ⟨ξ', hξ⟩ : ∃ ξ', HasDerivAt
      (fun s => gh (Ψ (y s)) (fderiv ℝ Ψ (y s) (G (y s) (η s)))) ξ' t := ⟨_, hM.clm_apply hv⟩
  set v : Ed d := fderiv ℝ Ψ (y t) w with hvdef
  -- `DΨ(y t)` is onto: it is injective since `g` is positive definite
  have hinj : Function.Injective (fderiv ℝ Ψ (y t) : Ed d →ₗ[ℝ] Ed d) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    by_contra hb0
    have h1 := hpb (y t) hV b b
    have hb' : fderiv ℝ Ψ (y t) b = 0 := hb
    rw [hb', map_zero, inner_zero_left, real_inner_comm] at h1
    exact (hg.pos (y t) b hb0).ne' h1
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  have hEL : ∀ a, ⟪ξ', a⟫ = 1 / 2 * ⟪v, fderiv ℝ gh (Ψ (y t)) a v⟫ := by
    intro a
    obtain ⟨b, rfl⟩ := hsurj a
    change ⟪ξ', fderiv ℝ Ψ (y t) b⟫ = 1 / 2 * ⟪v, fderiv ℝ gh (Ψ (y t)) (fderiv ℝ Ψ (y t) b) v⟫
    -- differentiate `⟪ξ̂ s, DΨ(y s) b⟫ = ⟪η s, b⟫` at `t`
    have hF := hξ.inner ℝ (hDs.clm_apply (hasDerivAt_const t b))
    have hE := hη.inner ℝ (hasDerivAt_const t b)
    have hev : (fun s => ⟪η s, b⟫) =ᶠ[𝓝 t] fun s =>
        ⟪gh (Ψ (y s)) (fderiv ℝ Ψ (y s) (G (y s) (η s))), fderiv ℝ Ψ (y s) b⟫ := by
      filter_upwards [hy.continuousAt.preimage_mem_nhds (hVo.mem_nhds hV)] with s hs
      exact (inner_coLift hgG hpb hs (η s) b).symm
    have huniq := (hF.congr_of_eventuallyEq hev).unique hE
    simp only [map_zero, add_zero, inner_zero_right, zero_add] at huniq
    have hA := inner_neg_posGrad hG hgG hGg (hg.smooth.differentiable (by simp)) (q t) b
    have hB := half_inner_fderiv_metric hg hgh hVo hΨ hpb hV b w
    have hsym := (hΨt.isSymmSndFDerivAt (by simp)) w b
    change ⟪-posGrad (metricHam G) (q t), b⟫ = 1 / 2 * ⟪w, fderiv ℝ g (y t) b w⟫ at hA
    rw [hsym] at huniq
    have h4 := real_inner_comm v (fderiv ℝ gh (Ψ (y t)) (fderiv ℝ Ψ (y t) b) v)
    linarith
  exact hamilton_of_eulerLagrange hGh (hgh.smooth.differentiable (by simp)) hghGh hGhgh hx hξ rfl
    hEL

include hGhgh hgG hpb in
/-- **The lift preserves the energy.** -/
lemma metricHam_coLift {q : Phase d} (hq : q.1 ∈ V) :
    metricHam Gh (coLift G gh Ψ q) = metricHam G q := by
  simp only [metricHam, coLift]
  rw [comp_apply_eq_self (hGhgh _), inner_coLift hgG hpb hq]

include hG hg hgh hGh hgG hGg hghGh hGhgh hVo hΨ hpb in
/-- **The lift conjugates the geodesic flows**, while the `g`-trajectory stays in `V` and both
trajectories stay in `closedBall 0 R`. -/
theorem coLift_metricFlow {R : ℝ} (hR : 0 < R) {q₀ : Phase d} {T : ℝ}
    (hband : metricHam G q₀ ∈ Icc (3 / 8 : ℝ) (5 / 8))
    (hV : ∀ s ∈ Icc 0 T, (metricFlow hG hR s q₀).1 ∈ V)
    (hball : ∀ s ∈ Icc 0 T, ‖(metricFlow hG hR s q₀).1‖ ≤ R)
    (hballh : ∀ s ∈ Icc 0 T, ‖Ψ (metricFlow hG hR s q₀).1‖ ≤ R) :
    ∀ s ∈ Icc 0 T, coLift G gh Ψ (metricFlow hG hR s q₀) =
      metricFlow hGh hR s (coLift G gh Ψ q₀) := by
  by_cases hT : 0 ≤ T
  swap
  · intro s hs; exact absurd (hs.1.trans hs.2) hT
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hq0V : q₀.1 ∈ V := by simpa [metricFlow_zero] using hV 0 h0
  have hbandh : metricHam Gh (coLift G gh Ψ q₀) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_coLift hgG hGhgh hpb hq0V]; exact hband
  refine hamFlow_eq_of_hamilton (contDiff_metricHam hGh.smooth) hR (isCoerciveOn_metricHam hGh R)
    hbandh (γ := fun s => coLift G gh Ψ (metricFlow hG hR s q₀)) (by simp [metricFlow_zero])
    fun s hs => ⟨hballh s hs, ?_⟩
  have hd := hamFlow_hasDerivAt_field (contDiff_metricHam hG.smooth) hR
    (isCoerciveOn_metricHam hG R) hband (hball s hs)
  exact hasDerivAt_coLift hG hg hGh hgh hgG hGg hghGh hGhgh hVo hΨ hpb hd (hV s hs)

include hG hg hgh hGh hgG hGg hghGh hGhgh hVo hΨ hpb in
/-- **Local isometries commute with the exponential map.** If the unit `g`-geodesic from
`(p, ζ / N(ζ))` stays in `V` up to time `N(ζ)`, and it and its image stay in `closedBall 0 R`, then
`Ψ (exp^g_p ζ) = exp^ĝ_{Ψ p} (ĝ(Ψ p) (DΨ(p) (G(p) ζ)))`. -/
theorem map_metricExp {R : ℝ} (hR : 0 < R) {p ζ : Ed d} (hζ : ζ ≠ 0)
    (hV : ∀ s ∈ Icc 0 (metricNorm G p ζ), (metricFlow hG hR s (p, metricDir G p ζ)).1 ∈ V)
    (hball : ∀ s ∈ Icc 0 (metricNorm G p ζ), ‖(metricFlow hG hR s (p, metricDir G p ζ)).1‖ ≤ R)
    (hballh : ∀ s ∈ Icc 0 (metricNorm G p ζ),
      ‖Ψ (metricFlow hG hR s (p, metricDir G p ζ)).1‖ ≤ R) :
    Ψ (metricExp hG hR p ζ) = metricExp hGh hR (Ψ p) (coLift G gh Ψ (p, ζ)).2 := by
  set N := metricNorm G p ζ with hNdef
  have hN : 0 < N := metricNorm_pos hG hζ
  have hband : metricHam G (p, metricDir G p ζ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_metricDir hG hζ]; norm_num
  have hpV : p ∈ V := by simpa [metricFlow_zero] using hV 0 ⟨le_rfl, hN.le⟩
  have hc := coLift_metricFlow hG hg hGh hgh hgG hGg hghGh hGhgh hVo hΨ hpb hR hband hV hball
    hballh N ⟨hN.le, le_rfl⟩
  set ℓ : Ed d := (coLift G gh Ψ (p, ζ)).2 with hℓ
  -- the lift of the unit direction is the unit direction of the lift
  have hNh : metricNorm Gh (Ψ p) ℓ = N := by
    have hE := metricHam_coLift hgG hGhgh hpb (q := (p, ζ)) hpV
    simp only [metricHam, coLift] at hE
    rw [metricNorm, hNdef, metricNorm, hℓ]
    simp only [coLift]
    congr 1
    linarith
  have hdir : (coLift G gh Ψ (p, metricDir G p ζ)).2 = metricDir Gh (Ψ p) ℓ := by
    simp only [coLift, metricDir, map_smul]
    change (metricNorm G p ζ)⁻¹ • ℓ = (metricNorm Gh (Ψ p) ℓ)⁻¹ • ℓ
    rw [hNh]
  have hlift : coLift G gh Ψ (p, metricDir G p ζ) = (Ψ p, metricDir Gh (Ψ p) ℓ) :=
    Prod.ext rfl hdir
  rw [metricExp, metricExp, hNh, ← hlift, ← hc]
  rfl

end

end MathlibExt.Analysis.Scattering.MetricIsometryFlow
