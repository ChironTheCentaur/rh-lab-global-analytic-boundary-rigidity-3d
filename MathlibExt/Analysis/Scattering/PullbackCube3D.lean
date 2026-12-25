/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WarpedCube3D

/-!
# Pulling a metric back by a diffeomorphism of the cube (BR2-global example, rung d)

For a smooth metric `g` (cometric `G`) and a smooth map `F : ℝ³ → ℝ³` with `DF(x)` invertible
everywhere, the pull-back `ĝ = F^*g`, `ĝ(x) = DF(x)ᵀ g(F x) DF(x)` (`pbMetric`), is again a smooth
metric, with cometric `Ĝ = ĝ⁻¹` (`pbCometric`, through `Ring.inverse`).

Standard Riemannian geometry, written for the non-vacuity example of
`BoundaryRigidityGlobal3D.exists_isometry_of_riemDist_eq`.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.PullbackCube3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D
  MathlibExt.Analysis.Scattering.MetricIsometryFlow
  MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
  MathlibExt.Analysis.Scattering.BncCoordinates3D
  MathlibExt.Analysis.Scattering.BncChartMetric3D
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.ODE.BncGeodesicField

noncomputable section

local notation "E3" => Ed 3

/-! ## The adjoint as a continuous linear map -/

/-- `A ↦ Aᵀ` as a continuous `ℝ`-linear map. -/
def adjL : (E3 →L[ℝ] E3) →L[ℝ] (E3 →L[ℝ] E3) :=
  { toFun := fun A => ContinuousLinearMap.adjoint A
    map_add' := fun A B => by simp
    map_smul' := fun c A => by simp
    cont := ContinuousLinearMap.adjoint.continuous }

lemma adjL_apply (A : E3 →L[ℝ] E3) : adjL A = ContinuousLinearMap.adjoint A := rfl

/-! ## The pull-back metric -/

/-- `ĝ(x) = DF(x)ᵀ g(F x) DF(x)`. -/
def pbMetric (g : E3 → E3 →L[ℝ] E3) (F : E3 → E3) (x : E3) : E3 →L[ℝ] E3 :=
  (adjL (fderiv ℝ F x)).comp ((g (F x)).comp (fderiv ℝ F x))

lemma inner_pbMetric (g : E3 → E3 →L[ℝ] E3) (F : E3 → E3) (x u v : E3) :
    ⟪pbMetric g F x u, v⟫ = ⟪g (F x) (fderiv ℝ F x u), fderiv ℝ F x v⟫ := by
  simp [pbMetric, adjL_apply, ContinuousLinearMap.adjoint_inner_left]

variable {g : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) {F : E3 → E3} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
  (hDF : ∀ x, Injective (fderiv ℝ F x))

include hg hF hDF in
lemma isCometric_pbMetric : IsCometric (pbMetric g F) where
  smooth := by
    have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) := hF.fderiv_right (by simp)
    exact (adjL.contDiff.comp hD).clm_comp ((hg.smooth.comp hF).clm_comp hD)
  symm x u w := by
    rw [inner_pbMetric, real_inner_comm (pbMetric g F x w) u, inner_pbMetric, hg.symm,
      real_inner_comm]
  pos x u hu := by
    rw [real_inner_comm, inner_pbMetric, real_inner_comm]
    exact hg.pos _ _ fun h => hu (hDF x (by rw [h, map_zero]))

/-! ## The inverse field -/

/-- The pointwise inverse `x ↦ m(x)⁻¹` of an operator field. -/
def invField (m : E3 → E3 →L[ℝ] E3) (x : E3) : E3 →L[ℝ] E3 := Ring.inverse (m x)

variable {m : E3 → E3 →L[ℝ] E3} (hm : IsCometric m)

include hm in
lemma isUnit_of_isCometric (x : E3) : IsUnit (m x) := by
  refine ⟨⟨cometricEquiv hm x, (cometricEquiv hm x).symm, ?_, ?_⟩, ?_⟩
  · ext u; simp
  · ext u; simp
  · simp [coe_cometricEquiv]

include hm in
lemma comp_invField (x : E3) : (m x).comp (invField m x) = ContinuousLinearMap.id ℝ E3 := by
  rw [invField]; exact Ring.mul_inverse_cancel _ (isUnit_of_isCometric hm x)

include hm in
lemma invField_comp (x : E3) : (invField m x).comp (m x) = ContinuousLinearMap.id ℝ E3 := by
  rw [invField]; exact Ring.inverse_mul_cancel _ (isUnit_of_isCometric hm x)

set_option synthInstance.maxHeartbeats 400000 in
-- `HasSummableGeomSeries (E3 →L[ℝ] E3)` needs more than the default instance budget here.
include hm in
lemma isCometric_invField : IsCometric (invField m) where
  smooth := by
    rw [contDiff_iff_contDiffAt]; intro x
    obtain ⟨u, hu⟩ := isUnit_of_isCometric hm x
    have h := contDiffAt_ringInverse ℝ (n := (⊤ : ℕ∞)) u
    rw [hu] at h
    exact h.comp x hm.smooth.contDiffAt
  symm x u w := by
    have h1 : ∀ v, m x (invField m x v) = v := fun v => by
      rw [← ContinuousLinearMap.comp_apply, comp_invField hm]; rfl
    calc ⟪invField m x u, w⟫ = ⟪invField m x u, m x (invField m x w)⟫ := by rw [h1]
      _ = ⟪m x (invField m x u), invField m x w⟫ := (hm.symm _ _ _).symm
      _ = ⟪u, invField m x w⟫ := by rw [h1]
  pos x u hu := by
    have h1 : ∀ v, m x (invField m x v) = v := fun v => by
      rw [← ContinuousLinearMap.comp_apply, comp_invField hm]; rfl
    have hne : invField m x u ≠ 0 := fun h => hu (by rw [← h1 u, h, map_zero])
    have := hm.pos x _ hne
    rw [h1, real_inner_comm] at this
    exact this

/-! ## A smooth bijection with invertible derivative has a smooth inverse -/

/-- An injective endomorphism of `ℝ³` as a continuous linear equivalence. -/
def equivOfInj (A : E3 →L[ℝ] E3) (hA : Injective A) : E3 ≃L[ℝ] E3 :=
  (LinearEquiv.ofBijective (A : E3 →ₗ[ℝ] E3)
    ⟨hA, LinearMap.injective_iff_surjective.1 hA⟩).toContinuousLinearEquiv

lemma coe_equivOfInj (A : E3 →L[ℝ] E3) (hA : Injective A) :
    (equivOfInj A hA : E3 →L[ℝ] E3) = A := by ext x; rfl

include hF hDF in
/-- **Smooth inverse.** If `F` is smooth with injective derivative everywhere and `Fi` is a
two-sided inverse, then `Fi` is smooth. -/
lemma contDiff_inverse {Fi : E3 → E3} (hFFi : ∀ y, F (Fi y) = y) (hFiF : ∀ x, Fi (F x) = x) :
    ContDiff ℝ (⊤ : ℕ∞) Fi := by
  rw [contDiff_iff_contDiffAt]; intro y
  set x := Fi y
  have hfa : ContDiffAt ℝ (⊤ : ℕ∞) F x := hF.contDiffAt
  have hf' : HasFDerivAt F ((equivOfInj _ (hDF x) : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3) x := by
    rw [coe_equivOfInj]; exact (hF.differentiable (by simp) x).hasFDerivAt
  have hloc := hfa.to_localInverse hf' (by simp)
  have hs := hfa.hasStrictFDerivAt hf' (by simp)
  have hev : Fi =ᶠ[𝓝 (F x)] hfa.localInverse hf' (by simp) := by
    filter_upwards [hs.eventually_right_inverse] with z hz
    change Fi z = hs.localInverse F _ x z
    conv_lhs => rw [← hz]
    exact hFiF _
  rw [show y = F x from (hFFi y).symm]
  exact hloc.congr_of_eventuallyEq hev

/-! ## Boundary distances of the pull-back -/

include hg hF in
/-- **The pull-back has the same boundary distances** when `F` maps the closed cube onto itself,
fixes its boundary and has a `C¹` left inverse. -/
theorem riemDist_pbMetric_eq {L : ℝ} {Fi : E3 → E3} (hFi : ContDiff ℝ 1 Fi)
    (hFiF : ∀ x, Fi (F x) = x) (hQ : F '' closure (openCube 3 L) = closure (openCube 3 L))
    (hbd : ∀ z ∈ frontier (openCube 3 L), F z = z) :
    ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (clmMetric (pbMetric g F)) p p' =
        riemDist (closure (openCube 3 L)) (clmMetric g) p p' := by
  intro p hp p' hp'
  have hcg : Continuous (clmMetric g) := continuous_clmMetric hg.smooth.continuous
  rw [riemDist_congr (B := pullbackMetric F (clmMetric g)) (fun x _ u => by
      rw [quadF_clmMetric, quadF_pullback_clmMetric, inner_pbMetric]),
    riemDist_pullback_image hcg (hF.of_le (by simp)) hFi.contDiffOn (subset_univ _)
      (fun x _ => hFiF x) (frontier_subset_closure hp) (frontier_subset_closure hp'),
    hQ, hbd p hp, hbd p' hp']

/-! ## Flows at two radii -/

/-- The cut-off flow does not depend on the radius while the trajectory stays in the smaller
ball. -/
lemma metricFlow_eq_of_le {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R R' : ℝ} (hR : 0 < R)
    (hR' : 0 < R') (hRR : R ≤ R') {q : Phase 3} (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8))
    {T : ℝ} (hball : ∀ s ∈ Icc 0 T, ‖(metricFlow hG hR s q).1‖ ≤ R) :
    ∀ s ∈ Icc 0 T, metricFlow hG hR' s q = metricFlow hG hR s q := by
  intro s hs
  refine (hamFlow_eq_of_hamilton (contDiff_metricHam hG.smooth) hR'
    (isCoerciveOn_metricHam hG R') hq (γ := fun s => metricFlow hG hR s q)
    (metricFlow_zero hG hR q) (fun s hs => ⟨(hball s hs).trans hRR, ?_⟩) s hs).symm
  exact hamFlow_hasDerivAt_field (contDiff_metricHam hG.smooth) hR
    (isCoerciveOn_metricHam hG R) hq (hball s hs)

/-! ## Transport of cube convexity along a map of the cube -/

section Transport

variable {Gs gs Gt gt : E3 → E3 →L[ℝ] E3} (hGs : IsCometric Gs) (hgs : IsCometric gs)
  (hGt : IsCometric Gt) (hgt : IsCometric gt)
  (hgsGs : ∀ x, (gs x).comp (Gs x) = ContinuousLinearMap.id ℝ E3)
  (hGsgs : ∀ x, (Gs x).comp (gs x) = ContinuousLinearMap.id ℝ E3)
  (hgtGt : ∀ x, (gt x).comp (Gt x) = ContinuousLinearMap.id ℝ E3)
  (hGtgt : ∀ x, (Gt x).comp (gt x) = ContinuousLinearMap.id ℝ E3)
  {Φ : E3 → E3} (hΦ : ContDiff ℝ 2 Φ)
  (hpb : ∀ y u u' : E3, ⟪gs y u, u'⟫ = ⟪gt (Φ y) (fderiv ℝ Φ y u), fderiv ℝ Φ y u'⟫)
  {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (hRR : R ≤ R')
  (hball : ∀ x : E3, ‖x‖ ≤ R → ‖Φ x‖ ≤ R')

include hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hRR hball in
/-- Positions of the lifted trajectory are the images of the source positions. -/
lemma fst_metricFlow_coLift {q : Phase 3} (hq : metricHam Gs q ∈ Icc (3 / 8 : ℝ) (5 / 8))
    {T : ℝ} (hb : ∀ s ∈ Icc 0 T, ‖(metricFlow hGs hR s q).1‖ ≤ R) :
    ∀ s ∈ Icc 0 T, (metricFlow hGt hR' s (coLift Gs gt Φ q)).1 = Φ (metricFlow hGs hR s q).1 := by
  have hsR' := metricFlow_eq_of_le hGs hR hR' hRR hq hb
  have hlift := coLift_metricFlow hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt isOpen_univ
    (fun y _ => hΦ.contDiffAt) (fun y _ => hpb y) hR' (q₀ := q) (T := T) hq (fun _ _ => trivial)
    (fun s hs => by rw [hsR' s hs]; exact (hb s hs).trans hRR)
    (fun s hs => by rw [hsR' s hs]; exact hball _ (hb s hs))
  intro s hs
  rw [← hlift s hs, hsR' s hs]
  rfl

include hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hRR hball in
/-- **Cube convexity is transported back along a map of the cube.** If `Φ` maps the closed cube
exactly to itself and the open cube into nothing outside it, fixes each open face and moves
the normal velocity component there by a positive factor, then cube convexity of `gt` (radius
`R'`) gives cube convexity of the pull-back `gs` (radius `R`). -/
theorem isMetricCubeConvex_transport {L : ℝ}
    (hcl : ∀ x, Φ x ∈ closure (openCube 3 L) ↔ x ∈ closure (openCube 3 L))
    (hop : ∀ x, Φ x ∈ openCube 3 L → x ∈ openCube 3 L)
    (hface : ∀ (i : Fin 3) (s : Bool) (y : E3), y ∈ openFace L i s →
      Φ y = y ∧ ∃ c > 0, ∀ v : E3, fderiv ℝ Φ y v i = c * v i)
    (hC : IsMetricCubeConvex hGt hR' L) : IsMetricCubeConvex hGs hR L := by
  have hen : ∀ q : Phase 3, metricHam Gt (coLift Gs gt Φ q) = metricHam Gs q := fun q =>
    metricHam_coLift (V := univ) hgsGs hGtgt (fun y _ => hpb y) trivial
  have hband : ∀ q : Phase 3, metricHam Gs q = 1 / 2 →
      metricHam Gs q ∈ Icc (3 / 8 : ℝ) (5 / 8) := fun q h => by
    rw [h]; constructor <;> norm_num
  refine ⟨fun y θ hH T hT hb hy hyT t ht => ?_, fun q hq T hb hT t ht => ?_⟩
  · have hpos := fst_metricFlow_coLift hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hR hR'
        hRR hball
      (hband _ hH) hb
    have h := hC.closed (coLift Gs gt Φ (y, θ)).1 (coLift Gs gt Φ (y, θ)).2 (by rw [hen]; exact hH)
      T hT (fun s hs => by rw [hpos s hs]; exact hball _ (hb s hs))
      ((hcl y).2 hy)
      (by rw [hpos T ⟨hT, le_rfl⟩]; exact (hcl _).2 hyT) t ht
    rw [hpos t ht] at h
    exact (hcl _).1 h
  · obtain ⟨⟨i, s, hys, hsg⟩, hHq⟩ := hq
    have hH : metricHam Gs q = 1 / 2 := le_antisymm hHq.2 hHq.1
    have hpos := fst_metricFlow_coLift hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hR hR'
        hRR hball
      (hband _ hH) hb
    obtain ⟨hFy, c, hc, hDc⟩ := hface i s q.1 hys
    have hin : coLift Gs gt Φ q ∈ inflowSetH (metricHam Gt) L (1 / 2) (1 / 2) := by
      refine ⟨⟨i, s, by simpa [coLift, hFy] using hys, ?_⟩, by rw [hen, hH]; simp⟩
      have hm : momGrad (metricHam Gt) (coLift Gs gt Φ q) i = c * momGrad (metricHam Gs) q i := by
        rw [momGrad_metricHam hGt, momGrad_metricHam hGs, ← hDc]
        simp only [coLift]
        rw [← ContinuousLinearMap.comp_apply, hGtgt]; rfl
      rw [hm, show faceSign s * (c * momGrad (metricHam Gs) q i) =
        c * (faceSign s * momGrad (metricHam Gs) q i) by ring]
      exact mul_neg_of_pos_of_neg hc hsg
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have h := hC.inflow _ hin T (fun s hs => by rw [hpos s hs]; exact hball _ (hb s hs))
      (by
        by_cases hT0 : 0 ≤ T
        · rw [hpos T ⟨hT0, le_rfl⟩]; exact (hcl _).2 hT
        · exact absurd (ht.1.trans ht.2) (by linarith)) t ht
    rw [hpos t ht'] at h
    exact hop _ h

include hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hRR hball in
/-- **The strict-face hypothesis is transported back along a map of the cube** fixing the face
point `y` and keeping tangent velocities tangent there. -/
theorem not_stays_transport {L : ℝ} (hRL : Real.sqrt 3 * L / 2 ≤ R)
    (hcl : ∀ x, Φ x ∈ closure (openCube 3 L) ↔ x ∈ closure (openCube 3 L)) {y : E3}
    (hfy : Φ y = y) {c : ℝ} (hDc : ∀ v : E3, fderiv ℝ Φ y v 0 = c * v 0)
    (hstr : ∀ θ, metricHam Gt (y, θ) = 1 / 2 → (Gt y θ) 0 = 0 → ∀ T > 0,
      ¬ ∀ t ∈ Icc 0 T, (metricFlow hGt hR' t (y, θ)).1 ∈ closure (openCube 3 L)) :
    ∀ θ, metricHam Gs (y, θ) = 1 / 2 → (Gs y θ) 0 = 0 → ∀ T > 0,
      ¬ ∀ t ∈ Icc 0 T, (metricFlow hGs hR t (y, θ)).1 ∈ closure (openCube 3 L) := by
  intro θ hH h0 T hT hall
  have hb : ∀ s ∈ Icc 0 T, ‖(metricFlow hGs hR s (y, θ)).1‖ ≤ R := fun s hs => by
    have h := norm_le_of_mem_closure_openCube (by norm_num) (hall s hs)
    push_cast at h
    linarith
  have hband : metricHam Gs (y, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [hH]; constructor <;> norm_num
  have hpos := fst_metricFlow_coLift hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hR hR'
    hRR hball hband hb
  set θ' := gt y (fderiv ℝ Φ y (Gs y θ)) with hθ'
  have hco : coLift Gs gt Φ (y, θ) = (y, θ') := by simp [coLift, hfy, hθ']
  have hen : metricHam Gt (y, θ') = 1 / 2 := by
    rw [← hco, metricHam_coLift (V := univ) hgsGs hGtgt (fun y _ => hpb y) trivial, hH]
  have hv : Gt y θ' = fderiv ℝ Φ y (Gs y θ) := by
    rw [hθ', ← ContinuousLinearMap.comp_apply, hGtgt]; rfl
  refine hstr θ' hen (by rw [hv, hDc, h0, mul_zero]) T hT fun t ht => ?_
  have h := hpos t ht
  rw [hco] at h
  rw [h]; exact (hcl _).2 (hall t ht)

end Transport

/-! ## Boundary normal charts under a map fixing the plane `x₀ = 0` -/

section BncTransport

lemma metricFlow_velFlip {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)
    (t : ℝ) (q : Phase 3) : metricFlow hG hR t (velFlip q) = velFlip (metricFlow hG hR (-t) q) := by
  have h := metricFlow_reverse hG hR 0 t q
  simpa [metricFlow_zero] using h

lemma coLift_velFlip (Gs gt : E3 → E3 →L[ℝ] E3) (Φ : E3 → E3) (q : Phase 3) :
    coLift Gs gt Φ (velFlip q) = velFlip (coLift Gs gt Φ q) := by
  simp [coLift, velFlip]

lemma emb_sub_emb (a a' : V2) (t : ℝ) : emb a t - emb a' 0 = emb (a - a') t := by
  ext i; fin_cases i <;> simp [emb]

/-- As `BncCoordinates3D.exists_ball_confined`, for the image of the trajectory under a
continuous map fixing the base point. -/
lemma exists_ball_confined_map {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ}
    (hR : 0 < R) {Ψ : E3 → E3} (hΨ : Continuous Ψ) {p : E3} (hp0 : p 0 = 0) (hΨp : Ψ p = p)
    (hp : ‖p‖ < R) :
    ∃ δ > 0, ∀ x, dist x p < δ → ∀ t ∈ uIcc 0 (x 0),
      ‖Ψ (metricFlow hG hR t (bncDatum G x)).1‖ ≤ R := by
  set Φ : E3 × ℝ → E3 := fun z => Ψ (metricFlow hG hR z.2 (bncDatum G z.1)).1
  have hΦ : Continuous Φ := hΨ.comp ((contDiff_metricFlow_fst hG hR 0).continuous.comp
      (((differentiable_bncDatum hG).continuous.comp continuous_fst).prodMk continuous_snd))
  have hΦp : Φ (p, 0) = p := by
    simp [Φ, metricFlow_zero, bncDatum, gaugeBase_zero_of p hp0, hΨp]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hΦ.continuousAt (R - ‖p‖) (by linarith)
  refine ⟨δ, hδ, fun x hx t ht => ?_⟩
  have ht' : |t| ≤ dist x p := by
    have h1 := abs_sub_left_of_mem_uIcc ht
    simp only [sub_zero] at h1
    have h2 : |x 0| ≤ dist x p := by
      rw [dist_eq_norm]
      have := PiLp.norm_apply_le (x - p) 0
      simpa [hp0, Real.norm_eq_abs] using this
    linarith
  have hz : dist ((x, t) : E3 × ℝ) (p, 0) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt hx (lt_of_le_of_lt ht' hx)
  have := hball hz
  rw [hΦp, dist_eq_norm] at this
  have h3 := norm_le_norm_add_norm_sub' (Φ (x, t)) p
  change ‖Φ (x, t)‖ ≤ R
  linarith [norm_sub_rev (Φ (x, t)) p]

variable {Gs gs Gt gt : E3 → E3 →L[ℝ] E3} (hGs : IsCometric Gs) (hgs : IsCometric gs)
  (hGt : IsCometric Gt) (hgt : IsCometric gt)
  (hgsGs : ∀ x, (gs x).comp (Gs x) = ContinuousLinearMap.id ℝ E3)
  (hGsgs : ∀ x, (Gs x).comp (gs x) = ContinuousLinearMap.id ℝ E3)
  (hgtGt : ∀ x, (gt x).comp (Gt x) = ContinuousLinearMap.id ℝ E3)
  (hGtgt : ∀ x, (Gt x).comp (gt x) = ContinuousLinearMap.id ℝ E3)
  {Φ : E3 → E3} (hΦ : ContDiff ℝ 2 Φ)
  (hpb : ∀ y u u' : E3, ⟪gs y u, u'⟫ = ⟪gt (Φ y) (fderiv ℝ Φ y u), fderiv ℝ Φ y u'⟫)
  {R : ℝ} (hR : 0 < R)

include hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb in
/-- Positions of the lifted trajectory are the images of the source positions, for times of
either sign. -/
lemma fst_metricFlow_coLift_uIcc {q : Phase 3} (hq : metricHam Gs q ∈ Icc (3 / 8 : ℝ) (5 / 8))
    {T : ℝ} (hb : ∀ s ∈ uIcc 0 T, ‖(metricFlow hGs hR s q).1‖ ≤ R)
    (hbh : ∀ s ∈ uIcc 0 T, ‖Φ (metricFlow hGs hR s q).1‖ ≤ R) :
    (metricFlow hGt hR T (coLift Gs gt Φ q)).1 = Φ (metricFlow hGs hR T q).1 := by
  have hl := fun (q : Phase 3) (T : ℝ) (hq : metricHam Gs q ∈ Icc (3 / 8 : ℝ) (5 / 8))
      (hb : ∀ s ∈ Icc 0 T, ‖(metricFlow hGs hR s q).1‖ ≤ R)
      (hbh : ∀ s ∈ Icc 0 T, ‖Φ (metricFlow hGs hR s q).1‖ ≤ R) =>
    coLift_metricFlow hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt isOpen_univ
      (fun y _ => hΦ.contDiffAt) (fun y _ => hpb y) hR (q₀ := q) (T := T) hq
      (fun _ _ => trivial) hb hbh
  rcases le_total 0 T with hT | hT
  · rw [uIcc_of_le hT] at hb hbh
    rw [← hl q T hq hb hbh T ⟨hT, le_rfl⟩]; rfl
  · rw [uIcc_of_ge hT] at hb hbh
    have hq' : metricHam Gs (velFlip q) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
      rwa [metricHam_velFlip]
    have hmem : ∀ s ∈ Icc 0 (-T), -s ∈ Icc T 0 := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hfl : ∀ s, (metricFlow hGs hR s (velFlip q)).1 = (metricFlow hGs hR (-s) q).1 :=
      fun s => by rw [metricFlow_velFlip]; rfl
    have h := hl (velFlip q) (-T) hq' (fun s hs => by rw [hfl]; exact hb _ (hmem s hs))
      (fun s hs => by rw [hfl]; exact hbh _ (hmem s hs)) (-T) ⟨by linarith, le_rfl⟩
    simp only [metricFlow_velFlip, coLift_velFlip, neg_neg] at h
    have h1 := congrArg Prod.fst h
    simpa [coLift, velFlip] using h1.symm

include hGs hgsGs hGtgt hpb in
/-- **The lift of the boundary normal datum.** If `Φ` fixes the plane `x₀ = 0` pointwise and
preserves the coordinate `x₀`, it carries the `gs`-unit conormal datum to the `gt`-one. -/
lemma coLift_bncDatum (hΦd : Differentiable ℝ Φ) (hpl : ∀ z : E3, z 0 = 0 → Φ z = z)
    (h0 : ∀ z : E3, Φ z 0 = z 0) (x : E3) :
    coLift Gs gt Φ (bncDatum Gs x) = bncDatum Gt x := by
  set b := gaugeBase 0 x with hbdef
  have hb0 : b 0 = 0 := by simp [b, gaugeBase, e0]
  have hline : ∀ u : E3, HasDerivAt (fun s : ℝ => b + s • u) u 0 := fun u => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add b
  have hcomp : ∀ u : E3, HasDerivAt (fun s : ℝ => Φ (b + s • u)) (fderiv ℝ Φ b u) 0 := fun u => by
    exact (hΦd b).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline u) (by simp)
  have hDt : ∀ u : E3, u 0 = 0 → fderiv ℝ Φ b u = u := by
    intro u hu
    have hfun : (fun s : ℝ => Φ (b + s • u)) = fun s => b + s • u :=
      funext fun s => hpl _ (by simp [hb0, hu])
    have h2 := hcomp u
    rw [hfun] at h2
    exact h2.unique (hline u)
  have hD0 : ∀ v : E3, fderiv ℝ Φ b v 0 = v 0 := by
    intro v
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hcomp v)
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hline v)
    have hfun : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ∘ (fun s : ℝ => Φ (b + s • v)) =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ∘ (fun s : ℝ => b + s • v) :=
      funext fun s => by simp [h0]
    rw [hfun] at h1
    simpa using h1.unique h2
  have hΦb : Φ b = b := hpl b hb0
  set v := Gs b e0 with hv
  set w := gt b (fderiv ℝ Φ b v) with hw
  set As := ⟪e0, Gs b e0⟫ with hAs
  set At := ⟪e0, Gt b e0⟫ with hAt
  have hAs0 : 0 < As := inner_e0_pos hGs b
  have hgv : gs b v = e0 := by rw [hv, ← ContinuousLinearMap.comp_apply, hgsGs]; rfl
  have hGw : Gt b w = fderiv ℝ Φ b v := by rw [hw, ← ContinuousLinearMap.comp_apply, hGtgt]; rfl
  have hwu : ∀ u : E3, u 0 = 0 → ⟪w, u⟫ = 0 := by
    intro u hu
    have h := hpb b v u
    rw [hΦb, hDt u hu, hgv] at h
    rw [← h]; simp [e0, EuclideanSpace.inner_single_left, hu]
  have hwe : w = w 0 • e0 := by
    ext i; fin_cases i
    · simp [e0]
    · have h := hwu (EuclideanSpace.single 1 1) (by simp)
      simp [EuclideanSpace.inner_single_right] at h
      simp [e0, h]
    · have h := hwu (EuclideanSpace.single 2 1) (by simp)
      simp [EuclideanSpace.inner_single_right] at h
      simp [e0, h]
  have hv0 : v 0 = As := by simp [hv, hAs, e0, EuclideanSpace.inner_single_left]
  have hAt0 : (Gt b e0) 0 = At := by simp [hAt, e0, EuclideanSpace.inner_single_left]
  have hGe : (Gt b w) 0 = w 0 * At := by
    have : Gt b w = w 0 • Gt b e0 := by conv_lhs => rw [hwe]
                                        rw [map_smul]
    rw [this, PiLp.smul_apply, hAt0, smul_eq_mul]
  have h1 : w 0 * At = As := by rw [← hGe, hGw, hD0, hv0]
  have h2 : w 0 * (w 0 * At) = As := by
    have h := hpb b v v
    rw [hΦb, hgv, ← hw, ← hGw] at h
    have hl : ⟪e0, v⟫ = As := by simp [hv0.symm, e0, EuclideanSpace.inner_single_left]
    have hr : ⟪w, Gt b w⟫ = w 0 * (w 0 * At) := by
      rw [show ⟪w, Gt b w⟫ = ⟪w 0 • e0, Gt b w⟫ from congrArg (fun z => ⟪z, Gt b w⟫) hwe,
        real_inner_smul_left, ← hGe]
      simp [e0, EuclideanSpace.inner_single_left]
    rw [← hr, ← h, hl]
  have h3 : w 0 * As = 1 * As := by rw [one_mul]; calc w 0 * As = w 0 * (w 0 * At) := by rw [h1]
    _ = As := h2
  have hw1 : w 0 = 1 := mul_right_cancel₀ hAs0.ne' h3
  have hAt' : At = As := by rw [hw1, one_mul] at h1; exact h1
  have hwe1 : w = e0 := by rw [hwe, hw1, one_smul]
  refine Prod.ext hΦb ?_
  simp only [coLift, bncDatum, ← hbdef, hΦb, map_smul, ← hv, ← hw, hwe1]
  simp only [bncNorm, ← hAs, ← hAt, hAt']

include hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb in
/-- **Boundary normal charts correspond under `Φ`**: near a plane point `p`, the chart of `gt`
is `Φ` after the chart of `gs`, so the two tangential blocks agree. -/
theorem chartTan_eq_of_map (hpl : ∀ z : E3, z 0 = 0 → Φ z = z) (h0 : ∀ z : E3, Φ z 0 = z 0)
    {p : E3} (hp0 : p 0 = 0) (hp : ‖p‖ < R) :
    ∃ ρ > 0, ∀ a : V2, ∀ t : ℝ, dist a (tanPart p) < ρ → |t| < ρ →
      chartTan hGs hR gs a t = chartTan hGt hR gt a t := by
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := exists_ball_confined hGs hR hp0 hp
  obtain ⟨δ₂, hδ₂, hb₂⟩ := exists_ball_confined_map hGs hR hΦd.continuous hp0 (hpl p hp0) hp
  set δ := min δ₁ δ₂
  have hmap : ∀ x, dist x p < δ → Φ (bncMap hGs hR x) = bncMap hGt hR x := by
    intro x hx
    simp only [bncMap]
    rw [← coLift_bncDatum hGs hgsGs hGtgt hpb hΦd hpl h0 x]
    exact (fst_metricFlow_coLift_uIcc hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hR
      (by rw [metricHam_bncDatum hGs]; constructor <;> norm_num)
      (hb₁ x (lt_of_lt_of_le hx (min_le_left _ _)))
      (hb₂ x (lt_of_lt_of_le hx (min_le_right _ _)))).symm
  have hpbeq : ∀ x, dist x p < δ → ∀ u v : E3, pb hGs hR gs x u v = pb hGt hR gt x u v := by
    intro x hx u v
    have hev : (Φ ∘ bncMap hGs hR) =ᶠ[𝓝 x] bncMap hGt hR :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball.2 hx)) fun z hz =>
        hmap z (mem_ball.1 hz)
    have hd : fderiv ℝ (bncMap hGt hR) x =
        (fderiv ℝ Φ (bncMap hGs hR x)).comp (fderiv ℝ (bncMap hGs hR) x) := by
      rw [← hev.fderiv_eq, fderiv_comp x (hΦd _)
        ((contDiff_bncMap hGs hR 1).differentiable (by simp) x)]
    simp only [pb]
    rw [hd, ← hmap x hx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hpb]
  refine ⟨δ / 2, by positivity, fun a t ha ht => ?_⟩
  have hx : dist (emb a t) p < δ := by
    have hp' : emb (tanPart p) 0 = p := by simpa [hp0] using emb_tanPart p
    rw [dist_eq_norm, ← hp', emb_sub_emb]
    have := WarpedCube3D.norm_emb_le (a - tanPart p) t
    rw [← dist_eq_norm] at this
    linarith
  simp only [chartTan, chartEnt, hpbeq _ hx]

include hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb in
/-- **Strict convexity of the plane in boundary normal coordinates is transported** along a map
fixing the plane and the coordinate `x₀`. -/
theorem dNor_neg_of_map (hpl : ∀ z : E3, z 0 = 0 → Φ z = z) (h0 : ∀ z : E3, Φ z 0 = z 0)
    {p : E3} (hp0 : p 0 = 0) (hp : ‖p‖ < R)
    (hconv : ∃ κ > 0, ∀ a : V2, dist a (tanPart p) < κ → ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTan hGt hR gt) a 0 w, w⟫ < 0) :
    ∀ w : V2, w ≠ 0 → ⟪dNor (chartTan hGs hR gs) (tanPart p) 0 w, w⟫ < 0 := by
  obtain ⟨ρ, hρ, hagree⟩ := chartTan_eq_of_map hGs hgs hGt hgt hgsGs hGsgs hgtGt hGtgt hΦ hpb hR
    hpl h0 hp0 hp
  obtain ⟨κ, hκ, hc⟩ := hconv
  intro w hw
  rw [dNor_eq_of_agree hagree (by simpa using hρ)]
  exact hc _ (by simpa using hκ) w hw

end BncTransport

end

end MathlibExt.Analysis.Scattering.PullbackCube3D
