/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PullbackCube3D

/-!
# Simplicity hypotheses along an isometry (BR2-global example, rung b')

Let `Φ : ℝ³ → ℝ³` be smooth with injective derivative, and `gs = Φ^* gt`
(`⟪gs(y) u, u'⟫ = ⟪gt(Φ y) DΦ u, DΦ u'⟫`). If `gt` has no conjugate points, is polar convex and
non-trapping on `U`, then so does `gs` on `Φ⁻¹ U`, provided `closure U` and its preimage lie in
the open ball `ball 0 R` of the cut-off flow.

Standard Riemannian geometry (isometries carry geodesics to geodesics), written for the
non-vacuity example of `BoundaryRigidityGlobal3D.exists_isometry_of_riemDist_eq`.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.MetricSimpleTransport3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricIsometryFlow

noncomputable section

local notation "E3" => Ed 3

variable {Gs gs Gt gt : E3 → E3 →L[ℝ] E3} (hGs : IsCometric Gs) (hgs : IsCometric gs)
  (hGt : IsCometric Gt) (hgt : IsCometric gt)
  (hgsGs : ∀ x, (gs x).comp (Gs x) = ContinuousLinearMap.id ℝ E3)
  (hGsgs : ∀ x, (Gs x).comp (gs x) = ContinuousLinearMap.id ℝ E3)
  (hgtGt : ∀ x, (gt x).comp (Gt x) = ContinuousLinearMap.id ℝ E3)
  (hGtgt : ∀ x, (Gt x).comp (gt x) = ContinuousLinearMap.id ℝ E3)
  {Φ : E3 → E3} (hΦ : ContDiff ℝ 2 Φ) (hDΦ : ∀ x, Injective (fderiv ℝ Φ x))
  (hpb : ∀ y u u' : E3, ⟪gs y u, u'⟫ = ⟪gt (Φ y) (fderiv ℝ Φ y u), fderiv ℝ Φ y u'⟫)
  {R : ℝ} (hR : 0 < R)

/-! ## The lifted covector -/

/-- `ℓ_p ξ = gt(Φ p) DΦ(p) Gs(p) ξ`, the covector part of the lift. -/
def liftL (Gs gt : E3 → E3 →L[ℝ] E3) (Φ : E3 → E3) (p : E3) : E3 →L[ℝ] E3 :=
  (gt (Φ p)).comp ((fderiv ℝ Φ p).comp (Gs p))

lemma liftL_apply (p ξ : E3) : liftL Gs gt Φ p ξ = (coLift Gs gt Φ (p, ξ)).2 := rfl

include hgsGs hGtgt hDΦ in
lemma injective_liftL (p : E3) : Injective (liftL Gs gt Φ p) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => ?_
  have h1 : fderiv ℝ Φ p (Gs p ξ) = 0 := by
    have := congrArg (Gt (Φ p)) h
    rw [map_zero] at this
    rw [← this]
    change _ = ((Gt (Φ p)).comp (gt (Φ p))) _
    rw [hGtgt]; rfl
  have h2 : Gs p ξ = 0 := hDΦ p (by rw [h1, map_zero])
  have h3 := congrArg (gs p) h2
  rw [map_zero, ← ContinuousLinearMap.comp_apply, hgsGs] at h3
  exact h3

include hgsGs hGtgt hDΦ in
lemma surjective_liftL (p : E3) : Surjective (liftL Gs gt Φ p) :=
  LinearMap.injective_iff_surjective.1 (injective_liftL hgsGs hGtgt hDΦ p)

/-! ## Exponential maps along `Φ` -/

include hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb in
/-- `Φ (exp^s_p ζ) = exp^t_{Φ p} (ℓ_p ζ)` when the segment and its image stay in
`closedBall 0 R`. -/
lemma map_exp {p ζ : E3} (hζ : ζ ≠ 0)
    (hb : ∀ t ∈ Icc 0 (metricNorm Gs p ζ),
      ‖(metricFlow hGs hR t (p, metricDir Gs p ζ)).1‖ ≤ R ∧
        ‖Φ (metricFlow hGs hR t (p, metricDir Gs p ζ)).1‖ ≤ R) :
    Φ (metricExp hGs hR p ζ) = metricExp hGt hR (Φ p) (liftL Gs gt Φ p ζ) :=
  map_metricExp hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt isOpen_univ (fun _ _ => hΦ.contDiffAt)
    (fun y _ => hpb y) hR hζ (fun _ _ => trivial) (fun t ht => (hb t ht).1)
    (fun t ht => (hb t ht).2)

/-! ## Non-trapping -/

include hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb in
/-- **Non-trapping is transported** to the preimage. -/
theorem nonTrapping_transport {U : Set E3} (hUb : ∀ y ∈ U, ‖y‖ ≤ R)
    (hUhb : ∀ x, Φ x ∈ U → ‖x‖ ≤ R) {T : ℝ} (hNT : IsMetricNonTrappingOn hGt hR U T) :
    IsMetricNonTrappingOn hGs hR (Φ ⁻¹' U) T := by
  intro p hp θ hθ
  by_contra hcon
  push Not at hcon
  have hin : ∀ s ∈ Icc 0 T, Φ (metricFlow hGs hR s (p, θ)).1 ∈ U := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst h; simpa [metricFlow_zero] using hp
    · exact hcon s ⟨h, hs.2⟩
  have hband : metricHam Gs (p, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [hθ]; constructor <;> norm_num
  have hl := coLift_metricFlow hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt isOpen_univ
    (fun y _ => hΦ.contDiffAt) (fun y _ => hpb y) hR (q₀ := (p, θ)) (T := T) hband
    (fun _ _ => trivial) (fun s hs => hUhb _ (hin s hs)) (fun s hs => hUb _ (hin s hs))
  have hen : metricHam Gt (coLift Gs gt Φ (p, θ)) = 1 / 2 := by
    rw [metricHam_coLift (V := univ) hgsGs hGtgt (fun y _ => hpb y) trivial, hθ]
  obtain ⟨t, ht, hout⟩ := hNT (coLift Gs gt Φ (p, θ)).1 hp (coLift Gs gt Φ (p, θ)).2 hen
  apply hout
  have h := congrArg Prod.fst (hl t (Ioc_subset_Icc_self ht))
  change (metricFlow hGt hR t (coLift Gs gt Φ (p, θ))).1 ∈ U
  rw [← h]
  exact hin t (Ioc_subset_Icc_self ht)

/-! ## Polar convexity -/

include hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb in
/-- Along a segment whose image lies in a set `W` mapped into `closedBall 0 R` with preimage in
`closedBall 0 R`, every point of the segment maps to the matching point of the lifted segment. -/
lemma map_exp_smul {W : Set E3} (hWb : ∀ y ∈ W, ‖y‖ ≤ R) (hWhb : ∀ x, Φ x ∈ W → ‖x‖ ≤ R)
    {p ξ : E3} (hξ : ξ ≠ 0)
    (hpos : ∀ t ∈ Icc 0 (metricNorm Gs p ξ), Φ (metricFlow hGs hR t (p, metricDir Gs p ξ)).1 ∈ W)
    {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) :
    Φ (metricExp hGs hR p (c • ξ)) = metricExp hGt hR (Φ p) (c • liftL Gs gt Φ p ξ) := by
  have hN : 0 < metricNorm Gs p ξ := metricNorm_pos hGs hξ
  rw [← map_smul]
  refine map_exp hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hR (smul_ne_zero hc.1.ne' hξ)
    fun t ht => ?_
  rw [metricNorm_smul p ξ hc.1.le] at ht
  rw [metricDir_smul hGs p ξ hc.1]
  have ht' : t ∈ Icc 0 (metricNorm Gs p ξ) :=
    ⟨ht.1, ht.2.trans (by nlinarith [hc.2])⟩
  exact ⟨hWhb _ (hpos t ht'), hWb _ (hpos t ht')⟩

include hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hDΦ hpb in
/-- **Polar convexity is transported** to the preimage. -/
theorem polarConvex_transport {U : Set E3} (hUb : ∀ y ∈ closure U, ‖y‖ ≤ R)
    (hUhb : ∀ x, Φ x ∈ closure U → ‖x‖ ≤ R) (hC : IsMetricPolarConvexOn hGt hR U) :
    IsMetricPolarConvexOn hGs hR (Φ ⁻¹' U) := by
  have hcl : closure (Φ ⁻¹' U) ⊆ Φ ⁻¹' closure U :=
    closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hΦ.continuous)
  intro p hp ξ hξ hseg hend
  have hN : 0 < metricNorm Gs p ξ := metricNorm_pos hGs hξ
  have hpos : ∀ t ∈ Icc 0 (metricNorm Gs p ξ),
      Φ (metricFlow hGs hR t (p, metricDir Gs p ξ)).1 ∈ closure U := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h; simpa [metricFlow_zero] using subset_closure (s := U) hp
    · have hc : t / metricNorm Gs p ξ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
      have := hcl (hseg _ hc)
      rwa [mem_preimage, metricExp_smul hGs hR p ξ hc.1, div_mul_cancel₀ t hN.ne'] at this
  have hmap := fun c (hc : c ∈ Ioc (0 : ℝ) 1) =>
    map_exp_smul hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hR hUb hUhb hξ hpos hc
  have hℓ : liftL Gs gt Φ p ξ ≠ 0 := fun h =>
    hξ (injective_liftL hgsGs hGtgt hDΦ p (by rw [h, map_zero]))
  intro s hs
  have h1 := hC (Φ p) hp _ hℓ (fun c hc => by rw [← hmap c hc]; exact hcl (hseg c hc))
    (by
      have h := hmap 1 ⟨one_pos, le_rfl⟩
      rw [one_smul, one_smul] at h
      rw [← h]; exact hend) s hs
  rw [← hmap s hs] at h1
  exact h1

/-! ## No conjugate points -/

include hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hDΦ hpb in
/-- **No conjugate points is transported** to the preimage: near a point of the polar domain,
`Φ ∘ exp^s_p = exp^t_{Φ p} ∘ ℓ_p`, and `DΦ`, `ℓ_p` are invertible. -/
theorem noConjugatePoints_transport {U : Set E3} (hUb : ∀ y ∈ closure U, ‖y‖ < R)
    (hUhb : ∀ x, Φ x ∈ closure U → ‖x‖ < R) (hNC : MetricNoConjugatePointsOn hGt hR U) :
    MetricNoConjugatePointsOn hGs hR (Φ ⁻¹' U) := by
  intro p hp ξ hξ
  obtain ⟨hξ0, hseg⟩ := hξ
  have hN : 0 < metricNorm Gs p ξ := metricNorm_pos hGs hξ0
  have hin : ∀ t ∈ Icc 0 (metricNorm Gs p ξ),
      Φ (metricFlow hGs hR t (p, metricDir Gs p ξ)).1 ∈ U := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h; simpa [metricFlow_zero] using hp
    · have hc : t / metricNorm Gs p ξ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
      have := hseg _ hc
      rwa [mem_preimage, metricExp_smul hGs hR p ξ hc.1, div_mul_cancel₀ t hN.ne'] at this
  -- the segment, by its fraction `u ∈ [0, 1]`, as a function of the covector
  set F : E3 → ℝ → E3 :=
    fun ζ u => (metricFlow hGs hR (u * metricNorm Gs p ζ) (p, metricDir Gs p ζ)).1 with hFdef
  have hFc : ∀ u : ℝ, ContinuousAt (fun z : E3 × ℝ => F z.1 z.2) (ξ, u) := by
    intro u
    have hflow := (metricFlow_contDiff hGs hR 0).continuous
    have hN' := (contDiffAt_metricNorm hGs p hξ0 0).continuousAt
    have hD' := (contDiffAt_metricDir hGs p hξ0 0).continuousAt
    have hin' : ContinuousAt (fun z : E3 × ℝ =>
        (((p, metricDir Gs p z.1), z.2 * metricNorm Gs p z.1) : Phase 3 × ℝ)) (ξ, u) := by
      refine ContinuousAt.prodMk (ContinuousAt.prodMk continuousAt_const ?_) ?_
      · exact ContinuousAt.comp (x := (ξ, u)) (f := Prod.fst) hD' continuousAt_fst
      · exact continuousAt_snd.mul
          (ContinuousAt.comp (x := (ξ, u)) (f := Prod.fst) hN' continuousAt_fst)
    exact continuous_fst.continuousAt.comp (hflow.continuousAt.comp hin')
  have hF1 : ∀ u ∈ Icc (0 : ℝ) 1, Φ (F ξ u) ∈ U := fun u hu =>
    hin _ ⟨mul_nonneg hu.1 hN.le, by nlinarith [hu.2]⟩
  have hev : ∀ᶠ ζ in 𝓝 ξ, ∀ u ∈ Icc (0 : ℝ) 1, ‖F ζ u‖ < R ∧ ‖Φ (F ζ u)‖ < R :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      ((hFc u).norm.eventually_lt continuousAt_const (hUhb _ (subset_closure (hF1 u hu)))).and
        ((hΦ.continuous.continuousAt.comp (hFc u)).norm.eventually_lt continuousAt_const
          (hUb _ (subset_closure (hF1 u hu))))
  have hne : ∀ᶠ ζ in 𝓝 ξ, ζ ≠ 0 := isOpen_ne.mem_nhds hξ0
  have hid : (Φ ∘ metricExp hGs hR p) =ᶠ[𝓝 ξ] (metricExp hGt hR (Φ p) ∘ liftL Gs gt Φ p) := by
    filter_upwards [hev, hne] with ζ hζ hζ0
    refine map_exp hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hR hζ0 fun t ht => ?_
    have hNz := metricNorm_pos hGs (p := p) hζ0
    have := hζ (t / metricNorm Gs p ζ) ⟨div_nonneg ht.1 hNz.le, (div_le_one hNz).2 ht.2⟩
    simp only [hFdef, div_mul_cancel₀ t hNz.ne'] at this
    exact ⟨this.1.le, this.2.le⟩
  have hℓ0 : liftL Gs gt Φ p ξ ≠ 0 := fun h =>
    hξ0 (injective_liftL hgsGs hGtgt hDΦ p (by rw [h, map_zero]))
  have hℓPD : liftL Gs gt Φ p ξ ∈ metricPolarDomain hGt hR (Φ p) U := by
    refine ⟨hℓ0, fun c hc => ?_⟩
    rw [← map_exp_smul hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hR
      (fun y hy => (hUb y (subset_closure hy)).le) (fun x hx => (hUhb x (subset_closure hx)).le)
      hξ0 hin hc]
    exact hseg c hc
  have hdS : DifferentiableAt ℝ (metricExp hGs hR p) ξ :=
    (contDiffAt_metricExp hGs hR p hξ0 1).differentiableAt (by simp)
  have hdT : DifferentiableAt ℝ (metricExp hGt hR (Φ p)) (liftL Gs gt Φ p ξ) :=
    (contDiffAt_metricExp hGt hR (Φ p) hℓ0 1).differentiableAt (by simp)
  have hD : fderiv ℝ (Φ ∘ metricExp hGs hR p) ξ =
      fderiv ℝ (metricExp hGt hR (Φ p) ∘ liftL Gs gt Φ p) ξ := hid.fderiv_eq
  rw [fderiv_comp ξ (hΦ.differentiable (by simp) _) hdS,
    fderiv_comp ξ hdT (liftL Gs gt Φ p).differentiableAt, ContinuousLinearMap.fderiv] at hD
  intro y
  obtain ⟨z, hz⟩ := hNC (Φ p) hp _ hℓPD (fderiv ℝ Φ (metricExp hGs hR p ξ) y)
  obtain ⟨w, rfl⟩ := surjective_liftL hgsGs hGtgt hDΦ p z
  refine ⟨w, hDΦ (metricExp hGs hR p ξ) ?_⟩
  have h := congrArg (fun A : E3 →L[ℝ] E3 => A w) hD
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h, hz]

end

end MathlibExt.Analysis.Scattering.MetricSimpleTransport3D
