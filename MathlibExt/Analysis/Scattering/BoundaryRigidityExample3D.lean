/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CubeShear3D
public import MathlibExt.Analysis.Scattering.MetricSimpleTransport3D
public import MathlibExt.Analysis.Scattering.MetricSmallBall3D

/-!
# A non-trivial instance of global analytic boundary rigidity on the cube (BR2-global, rung e)

`BoundaryRigidityGlobal3D.exists_isometry_of_riemDist_eq` is not vacuous. Here
`g₀ = dx₀² + (1 + x₀²)(dx₁² + dx₂²)` (`kg k0`) and `ĝ = Φ^* g₀` with the analytic cube shear
`Φ = shear L (L/4)` (`CubeShear3D`). For a small cube `Q = (-L/2, L/2)³`:

* every hypothesis of the theorem holds for the pair `(g₀, ĝ)`: `U` is a small ball on which
  `g₀` is simple (`MetricSmallBall3D`), `U_h = Φ⁻¹ U` (`MetricSimpleTransport3D`), both are
  cube convex with a strictly convex bottom face (`WarpedCube3D`, `PullbackCube3D`);
* the two metrics have the same boundary distances on `∂Q`;
* `ĝ ≠ g₀` at the face point `(0, L/2, 0)`, and the theorem returns an isometry `Q̄ → Q̄`
  fixing `∂Q` that pulls `g₀` back to `ĝ`.

Known mathematics (Lassas–Sharafutdinov–Uhlmann 2003 setting); this file only checks that the
hypotheses of the formal statement can all hold at once, for two different metrics.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric Function Real
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BoundaryRigidityExample3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.BncChartMetric3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D
  MathlibExt.Analysis.Scattering.PullbackContinuation
  MathlibExt.Analysis.ODE.BncGeodesicField
  MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D
  MathlibExt.Analysis.Scattering.WarpedCube3D
  MathlibExt.Analysis.Scattering.PullbackCube3D
  MathlibExt.Analysis.Scattering.CubeShear3D
  MathlibExt.Analysis.Scattering.MetricSimpleTransport3D

noncomputable section

local notation "E3" => Ed 3

/-! ## The shifted shear -/

/-- The shear in the frame that puts the bottom face at `x₀ = 0`. -/
def shearS (L ε : ℝ) (z : E3) : E3 := shear L ε (z - shiftC L) + shiftC L

lemma shiftC_apply_zero (L : ℝ) : shiftC L 0 = L / 2 := by simp [shiftC]

lemma contDiff_shearS (L ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (shearS L ε) :=
  ((contDiff_shear L ε).comp (contDiff_id.sub contDiff_const)).add contDiff_const

lemma fderiv_shearS (L ε : ℝ) (z : E3) :
    fderiv ℝ (shearS L ε) z = fderiv ℝ (shear L ε) (z - shiftC L) := by
  have h1 : HasFDerivAt (fun z : E3 => z - shiftC L) (ContinuousLinearMap.id ℝ E3) z :=
    (hasFDerivAt_id z).sub_const _
  have h2 := (((contDiff_shear L ε).differentiable (by simp) (z - shiftC L)).hasFDerivAt.comp z
    h1).add_const (shiftC L)
  have he : shearS L ε = fun x => (shear L ε ∘ fun z => z - shiftC L) x + shiftC L := rfl
  rw [he, h2.fderiv]; rfl

/-! ## The instance -/

lemma isSimplyConnected_ball {δ : ℝ} (hδ : 0 < δ) : IsSimplyConnected (ball (0 : E3) δ) := by
  have := (convex_ball (0 : E3) δ).contractibleSpace ⟨0, mem_ball_self hδ⟩
  change SimplyConnectedSpace _
  infer_instance

/-- **A non-trivial instance of the global theorem.** There is a cube `Q = (-L/2, L/2)³` and an
analytic metric `ĝ = Φ^* g₀` such that `ĝ` and `g₀` have the same boundary distances on `∂Q`,
`ĝ ≠ g₀` at a point of `Q̄`, and `exists_isometry_of_riemDist_eq` applies to `(g₀, ĝ)`: its
conclusion follows, with every hypothesis discharged. -/
theorem exists_nontrivial_instance :
    ∃ L > 0,
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) (clmMetric (pbMetric (kg k0) (shear L (L / 4)))) p p' =
          riemDist (closure (openCube 3 L)) (clmMetric (kg k0)) p p') ∧
      (∃ x ∈ closure (openCube 3 L), pbMetric (kg k0) (shear L (L / 4)) x ≠ kg k0 x) ∧
      ∃ Φ : E3 → E3, BijOn Φ (closure (openCube 3 L)) (closure (openCube 3 L)) ∧
        (∀ z ∈ frontier (openCube 3 L), Φ z = z) ∧ BijOn Φ (openCube 3 L) (openCube 3 L) ∧
        ∃ O, IsOpen O ∧ closure (openCube 3 L) ⊆ O ∧
          ∀ x ∈ O, ∀ u : E3,
            ⟪pbMetric (kg k0) (shear L (L / 4)) x u, u⟫ = pullQuad Φ (kg k0) x u := by
  -- the background metric and the radius
  set G := kG k0 with hGdef
  set g := kg k0 with hgdef
  have hG : IsCometric G := isCometric_kG contDiff_k0' k0_pos
  have hg : IsCometric g := isCometric_kg contDiff_k0' k0_pos
  have hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3 := kg_comp_kG k0_pos
  have hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ E3 := kG_comp_kg k0_pos
  have hR : (0 : ℝ) < 1 := one_pos
  -- a small ball on which `g₀` is simple
  have hJ := (eventually_isMetricSimpleOn_ball hG hR (p := 0) (by simp)).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨δ, ⟨hsimp, hconj, hconv, T, hNT⟩, hδ0, hδ1⟩ := hJ.exists
  -- the cube and the shear
  set L := δ / 8 with hLdef
  set ε := L / 4 with hεdef
  have hL : 0 < L := by positivity
  have hε : 0 ≤ ε := by positivity
  have hε0 : 0 < ε := by positivity
  have hεL : ε * π < L := by
    have := pi_lt_four; rw [hεdef]; nlinarith
  have hs3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  set Φ := shear L ε with hΦdef
  have hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ := contDiff_shear L ε
  have hΦ2 : ContDiff ℝ 2 Φ := hΦs.of_le (by simp)
  have hDΦ := injective_fderiv_shear hL hε hεL
  set gh := pbMetric g Φ with hghdef
  set Gh := invField gh with hGhdef
  have hgh : IsCometric gh := isCometric_pbMetric hg hΦs hDΦ
  have hGh : IsCometric Gh := isCometric_invField hgh
  have hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ E3 := comp_invField hgh
  have hGhgh : ∀ x, (Gh x).comp (gh x) = ContinuousLinearMap.id ℝ E3 := invField_comp hgh
  have hpb : ∀ y u u' : E3, ⟪gh y u, u'⟫ = ⟪g (Φ y) (fderiv ℝ Φ y u), fderiv ℝ Φ y u'⟫ :=
    inner_pbMetric g Φ
  -- the sets
  set U := ball (0 : E3) δ with hUdef
  set Uh := Φ ⁻¹' U with hUhdef
  have hclU : ∀ y ∈ closure U, ‖y‖ ≤ δ := fun y hy => by
    have := closure_ball_subset_closedBall hy; simpa using this
  have hUb' : ∀ y ∈ closure U, ‖y‖ < 1 := fun y hy => by linarith [hclU y hy]
  have hUhb' : ∀ x, Φ x ∈ closure U → ‖x‖ < 1 := fun x hx => by
    have := norm_le_norm_shear_add (L := L) hε x
    linarith [hclU _ hx]
  have hsh := fun x => norm_shear_le (L := L) hε x
  -- the hypotheses of the global theorem
  have hLL : L < δ / 4 := by rw [hLdef]; linarith
  have hRL : Real.sqrt 3 * L / 2 ≤ 1 := by rw [hLdef]; nlinarith
  have hQU : closure (openCube 3 (δ / 4)) ⊆ U := fun x hx => by
    have h1 := norm_le_of_mem_closure_openCube (d := 3) (by norm_num) hx
    push_cast at h1
    change ‖x - 0‖ < δ
    rw [sub_zero]
    nlinarith
  have hQUh : closure (openCube 3 (δ / 4)) ⊆ Uh := fun x hx => by
    have h1 := norm_le_of_mem_closure_openCube (d := 3) (by norm_num) hx
    push_cast at h1
    change ‖Φ x - 0‖ < δ
    rw [sub_zero]
    nlinarith [hsh x]
  have hcube : IsMetricCubeConvex hG hR L := isMetricCubeConvex_kG contDiff_k0' k0_pos hR k0_mono
  have hR' : (0 : ℝ) < 1 + ε := by positivity
  have hcubeh : IsMetricCubeConvex hGh hR L :=
    isMetricCubeConvex_transport hGh hgh hG hg hghGh hGhgh hgG hGg hΦ2 hpb hR hR'
      (by linarith) (fun x hx => by linarith [hsh x])
      (shear_mem_closure_iff hL hε hεL) (fun x => (shear_mem_openCube_iff hL hε hεL x).1)
      (shear_face hL hε hεL)
      (isMetricCubeConvex_kG contDiff_k0' k0_pos hR' k0_mono)
  have hdist := riemDist_pbMetric_eq hg hΦs (L := L) ((contDiff_shearInv hL hε hεL).of_le (by simp))
    (shearInv_shear hL hε hεL) (image_shear_closure hL hε hεL)
    (fun z hz => shear_eq_self_of_frontier hL hz)
  -- the bottom face point
  set y : E3 := -shiftC L with hydef
  have hyc : y + shiftC L = 0 := neg_add_cancel _
  have hy : y ∈ openFace L 0 false := by
    refine ⟨?_, fun j hj => ?_⟩
    · simp [hydef, shiftC, faceSign]; ring
    · have : y j = 0 := by simp [hydef, shiftC, hj]
      rw [this, abs_zero]; positivity
  have hstrict := not_stays_transport hGh hgh hG hg hghGh hGhgh hgG hGg hΦ2 hpb hR hR'
    (by linarith) (fun x hx => by linarith [hsh x]) hRL (shear_mem_closure_iff hL hε hεL)
    (shear_eq_self_of_openFace hL hy) (c := 1) (fun v => by rw [fderiv_shear_zero, one_mul])
    (not_stays_kG contDiff_k0' k0_pos hR' (by linarith) (k0_strict hL) hy)
  have hRb : (0 : ℝ) < 1 := one_pos
  have hyb : ‖y + shiftC L‖ < 1 := by rw [hyc]; simp
  have hconvb := hconvb_kG contDiff_k0' k0_pos (L := L) (k0_strict hL) hRb hyb
  -- the bottom face for `ĝ` in boundary normal coordinates, through the shifted shear
  have hconvbh : ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTan (isCometric_shiftM hGh L) hRb (shiftM gh L)) (tanPart (y + shiftC L)) 0 w,
        w⟫ < 0 := by
    refine dNor_neg_of_map (isCometric_shiftM hGh L) (isCometric_shiftM hgh L)
      (isCometric_shiftM hG L) (isCometric_shiftM hg L) (fun x => hghGh _) (fun x => hGhgh _)
      (fun x => hgG _) (fun x => hGg _) (Φ := shearS L ε)
      ((contDiff_shearS L ε).of_le (by simp)) ?_ hRb ?_ ?_ (by rw [hyc]; simp)
      hyb hconvb
    · intro z u u'
      simp only [shiftM, fderiv_shearS, shearS, add_sub_cancel_right]
      exact hpb _ u u'
    · intro z hz
      have h0 : (z - shiftC L) 0 = -(L / 2) := by
        simp [hz]
      simp only [shearS, shear_eq_self_of_bottom hL h0, sub_add_cancel]
    · intro z
      simp [shearS, shear_apply_zero]
  -- apply the global theorem
  refine ⟨L, hL, hdist, ⟨facePt L, facePt_mem hL, pbMetric_shear_ne hL hεL hg hε0⟩, ?_⟩
  refine exists_isometry_of_riemDist_eq (U := U) (Uh := Uh) (T := T) (Th := T) (y := y) (Rb := 1)
    hG hGh hR hg hgh hgG hGg hghGh hGhgh hL hLL hRL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact isOpen_ball
  · exact fun x hx => mem_closedBall_zero_iff.2 (by have := mem_ball_zero_iff.1 hx; linarith)
  · exact isSimplyConnected_ball hδ0
  · exact hconj
  · exact hconv
  · exact hNT
  · exact analyticOnNhd_kg_k0.mono (subset_univ _)
  · exact isOpen_ball.preimage hΦs.continuous
  · exact fun x hx => mem_closedBall_zero_iff.2 (hUhb' x (subset_closure hx)).le
  · exact (shearHomeo hL hε hεL).isSimplyConnected_preimage.2 (isSimplyConnected_ball hδ0)
  · exact noConjugatePoints_transport hGh hgh hG hg hghGh hGhgh hgG hGg hΦ2 hDΦ hpb hR hUb' hUhb'
      hconj
  · exact polarConvex_transport hGh hgh hG hg hghGh hGhgh hgG hGg hΦ2 hDΦ hpb hR
      (fun y hy => (hUb' y hy).le) (fun x hx => (hUhb' x hx).le) hconv
  · exact nonTrapping_transport hGh hgh hG hg hghGh hGhgh hgG hGg hΦ2 hpb hR
      (fun y hy => (hUb' y (subset_closure hy)).le)
      (fun x hx => (hUhb' x (subset_closure hx)).le) hNT
  · exact (analyticOnNhd_pbMetric analyticOnNhd_kg_k0 (analyticOnNhd_shear L ε)).mono
      (subset_univ _)
  · exact hQU
  · exact hQUh
  · exact hcube
  · exact hcubeh
  · exact hdist
  · exact hy
  · exact hstrict
  · exact hRb
  · exact hyb
  · exact hconvb
  · exact hconvbh

end

end MathlibExt.Analysis.Scattering.BoundaryRigidityExample3D
