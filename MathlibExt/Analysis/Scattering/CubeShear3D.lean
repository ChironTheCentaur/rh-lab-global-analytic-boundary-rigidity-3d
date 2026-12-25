/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PullbackCube3D

/-!
# An analytic shear of the cube fixing its boundary (BR2-global example, rung d)

`Φ(x) = x + ε ψ(x) e₁` with `ψ(x) = cos(π x₀ / L) cos(π x₁ / L) cos(π x₂ / L)`, `0 ≤ ε`,
`ε π < L` (`shear`). It is a real-analytic diffeomorphism of `ℝ³` (along each `x₁`-line it is
strictly increasing, by the Lipschitz bound on `cos`), it is the identity on the six planes
`xᵢ = ± L / 2`, and it maps the closed and the open cube `(-L/2, L/2)³` onto themselves.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric Function Real
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.CubeShear3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.PullbackCube3D

noncomputable section

local notation "E3" => Ed 3

/-! ## Definitions -/

/-- The profile `w(t) = cos(π t / L)`. -/
def cw (L t : ℝ) : ℝ := Real.cos (π * t / L)

/-- `ψ(x) = w(x₀) w(x₁) w(x₂)`. -/
def psi (L : ℝ) (x : E3) : ℝ := cw L (x 0) * cw L (x 1) * cw L (x 2)

/-- The unit vector `e₁`. -/
def e1 : E3 := EuclideanSpace.single 1 1

/-- **The shear** `Φ(x) = x + ε ψ(x) e₁`. -/
def shear (L ε : ℝ) (x : E3) : E3 := x + (ε * psi L x) • e1

/-- The shear along the `x₁`-line through `(a, ·, c)`. -/
def lineMap (L ε a c t : ℝ) : ℝ := t + ε * (cw L a * cw L t * cw L c)

lemma shear_apply_zero (L ε : ℝ) (x : E3) : shear L ε x 0 = x 0 := by simp [shear, e1]

lemma shear_apply_two (L ε : ℝ) (x : E3) : shear L ε x 2 = x 2 := by simp [shear, e1]

lemma shear_apply_one (L ε : ℝ) (x : E3) : shear L ε x 1 = lineMap L ε (x 0) (x 2) (x 1) := by
  simp [shear, e1, lineMap, psi]

lemma abs_cw_le (L t : ℝ) : |cw L t| ≤ 1 := abs_cos_le_one _

lemma mul_le_one_of {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (_hb : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by nlinarith

lemma abs_cw_mul_le (L s t : ℝ) : |cw L s| * |cw L t| ≤ 1 :=
  mul_le_one_of (abs_nonneg _) (abs_cw_le _ _) (abs_nonneg _) (abs_cw_le _ _)

lemma abs_cw_mul3_le (L r s t : ℝ) : |cw L r| * |cw L s| * |cw L t| ≤ 1 :=
  mul_le_one_of (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_cw_mul_le _ _ _) (abs_nonneg _)
    (abs_cw_le _ _)

lemma abs_psi_le (L : ℝ) (x : E3) : |psi L x| ≤ 1 := by
  simp only [psi, abs_mul]
  exact abs_cw_mul3_le _ _ _ _

lemma continuous_cw (L : ℝ) : Continuous (cw L) :=
  continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)

variable {L : ℝ} (hL : 0 < L)

include hL in
lemma cw_half : cw L (L / 2) = 0 := by
  rw [cw, show π * (L / 2) / L = π / 2 by field_simp]; exact cos_pi_div_two

include hL in
lemma cw_neg_half : cw L (-(L / 2)) = 0 := by
  rw [cw, show π * -(L / 2) / L = -(π / 2) by field_simp, cos_neg]; exact cos_pi_div_two

include hL in
lemma abs_cw_sub (t s : ℝ) : |cw L t - cw L s| ≤ π / L * |t - s| := by
  calc |cw L t - cw L s| ≤ |π * t / L - π * s / L| := abs_cos_sub_cos_le _ _
    _ = π / L * |t - s| := by
      rw [show π * t / L - π * s / L = π / L * (t - s) by ring, abs_mul,
        abs_of_pos (div_pos pi_pos hL)]

variable {ε : ℝ} (hε : 0 ≤ ε) (hεL : ε * π < L)

include hL hε hεL in
/-- Along each `x₁`-line the shear is strictly increasing. -/
lemma lineMap_strictMono (a c : ℝ) : StrictMono (lineMap L ε a c) := by
  intro s t hst
  have hb := abs_cw_sub hL t s
  have hA : |cw L a * cw L c| ≤ 1 := by
    rw [abs_mul]; exact abs_cw_mul_le _ _ _
  have key : |ε * (cw L a * cw L t * cw L c) - ε * (cw L a * cw L s * cw L c)| ≤
      ε * π / L * (t - s) := by
    rw [show ε * (cw L a * cw L t * cw L c) - ε * (cw L a * cw L s * cw L c) =
      ε * (cw L a * cw L c) * (cw L t - cw L s) by ring, abs_mul, abs_mul, abs_of_nonneg hε]
    calc ε * |cw L a * cw L c| * |cw L t - cw L s| ≤ ε * 1 * (π / L * |t - s|) := by gcongr
      _ = ε * π / L * (t - s) := by rw [abs_of_pos (sub_pos.2 hst)]; ring
  have hk : ε * π / L < 1 := by rw [div_lt_one hL]; exact hεL
  simp only [lineMap]
  have := (abs_le.1 key).1
  nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 hk)]

include hL in
lemma lineMap_half (a c : ℝ) : lineMap L ε a c (L / 2) = L / 2 := by
  simp [lineMap, cw_half hL]

include hL in
lemma lineMap_neg_half (a c : ℝ) : lineMap L ε a c (-(L / 2)) = -(L / 2) := by
  simp [lineMap, cw_neg_half hL]

lemma continuous_lineMap (a c : ℝ) : Continuous (lineMap L ε a c) :=
  continuous_id.add (continuous_const.mul
    ((continuous_const.mul (continuous_cw L)).mul continuous_const))

include hε in
lemma abs_lineMap_sub_le (a c t : ℝ) : |lineMap L ε a c t - t| ≤ ε := by
  simp only [lineMap, add_sub_cancel_left, abs_mul, abs_of_nonneg hε]
  have : |cw L a| * |cw L t| * |cw L c| ≤ 1 := abs_cw_mul3_le _ _ _ _
  nlinarith

include hε in
lemma lineMap_surjective (a c : ℝ) : Surjective (lineMap L ε a c) := by
  intro y
  have h1 := abs_le.1 (abs_lineMap_sub_le (L := L) hε a c (y - ε))
  have h2 := abs_le.1 (abs_lineMap_sub_le (L := L) hε a c (y + ε))
  have hy : y ∈ Icc (lineMap L ε a c (y - ε)) (lineMap L ε a c (y + ε)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : y - ε ≤ y + ε)
    (continuous_lineMap a c).continuousOn hy
  exact ⟨t, ht⟩

/-! ## The inverse -/

/-- The inverse of the line map. -/
def lineInv (L ε a c : ℝ) : ℝ → ℝ := Function.invFun (lineMap L ε a c)

/-- **The inverse shear.** -/
def shearInv (L ε : ℝ) (y : E3) : E3 :=
  WithLp.toLp 2 ![y 0, lineInv L ε (y 0) (y 2) (y 1), y 2]

include hε in
lemma shear_shearInv (y : E3) : shear L ε (shearInv L ε y) = y := by
  ext i; fin_cases i
  · simp [shear_apply_zero, shearInv]
  · change shear L ε (shearInv L ε y) 1 = y 1
    rw [shear_apply_one]
    simp only [shearInv, lineInv]
    simpa using Function.invFun_eq (lineMap_surjective hε (y 0) (y 2) (y 1))
  · simp [shear_apply_two, shearInv]

include hL hε hεL in
lemma shearInv_shear (x : E3) : shearInv L ε (shear L ε x) = x := by
  ext i; fin_cases i
  · simp [shear_apply_zero, shearInv]
  · change shearInv L ε (shear L ε x) 1 = x 1
    simp only [shearInv, lineInv, shear_apply_zero, shear_apply_two, shear_apply_one]
    simpa using Function.leftInverse_invFun (lineMap_strictMono hL hε hεL (x 0) (x 2)).injective
      (x 1)
  · simp [shear_apply_two, shearInv]

/-! ## The cube is mapped onto itself -/

include hL in
lemma mem_closure_openCube_iff (x : E3) :
    x ∈ closure (openCube 3 L) ↔ ∀ i, |x i| ≤ L / 2 := by
  refine ⟨fun h => closure_openCube_subset L h, fun h => ?_⟩
  have ht : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) • x) atTop (𝓝 x) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this.smul_const x
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun n i => ?_)
  have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
  rw [abs_of_nonneg (by linarith)]
  nlinarith [h i, abs_nonneg (x i)]

include hL hε hεL in
lemma abs_lineMap_le_iff (a c t : ℝ) : |lineMap L ε a c t| ≤ L / 2 ↔ |t| ≤ L / 2 := by
  have hm := lineMap_strictMono hL hε hεL a c
  rw [abs_le, abs_le]
  conv_lhs => rw [← lineMap_neg_half (ε := ε) hL a c]
  conv_lhs => arg 2; rw [← lineMap_half (ε := ε) hL a c]
  rw [hm.le_iff_le, hm.le_iff_le]

include hL hε hεL in
lemma abs_lineMap_lt_iff (a c t : ℝ) : |lineMap L ε a c t| < L / 2 ↔ |t| < L / 2 := by
  have hm := lineMap_strictMono hL hε hεL a c
  rw [abs_lt, abs_lt]
  conv_lhs => rw [← lineMap_neg_half (ε := ε) hL a c]
  conv_lhs => arg 2; rw [← lineMap_half (ε := ε) hL a c]
  rw [hm.lt_iff_lt, hm.lt_iff_lt]

include hL hε hεL in
lemma shear_mem_closure_iff (x : E3) :
    shear L ε x ∈ closure (openCube 3 L) ↔ x ∈ closure (openCube 3 L) := by
  rw [mem_closure_openCube_iff hL, mem_closure_openCube_iff hL]
  refine forall_congr' fun i => ?_
  fin_cases i
  · simp [shear_apply_zero]
  · simpa [shear_apply_one] using abs_lineMap_le_iff hL hε hεL (x 0) (x 2) (x 1)
  · simp [shear_apply_two]

include hL hε hεL in
lemma shear_mem_openCube_iff (x : E3) : shear L ε x ∈ openCube 3 L ↔ x ∈ openCube 3 L := by
  simp only [openCube, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  fin_cases i
  · simp [shear_apply_zero]
  · simpa [shear_apply_one] using abs_lineMap_lt_iff hL hε hεL (x 0) (x 2) (x 1)
  · simp [shear_apply_two]

/-! ## Smoothness, analyticity and the derivative -/

/-- `w'(t) = -(π / L) sin(π t / L)`. -/
def cwd (L t : ℝ) : ℝ := -(π / L) * Real.sin (π * t / L)

lemma hasDerivAt_cw (L t : ℝ) : HasDerivAt (cw L) (cwd L t) t := by
  unfold cw cwd
  have h1 : HasDerivAt (fun t : ℝ => π * t / L) (π / L) t := by
    simpa using ((hasDerivAt_id t).const_mul π).div_const L
  have := (Real.hasDerivAt_cos (π * t / L)).comp t h1
  refine this.congr_deriv ?_
  ring

include hL in
lemma abs_cwd_le (t : ℝ) : |cwd L t| ≤ π / L := by
  rw [cwd, abs_mul, abs_neg, abs_of_pos (div_pos pi_pos hL)]
  exact mul_le_of_le_one_right (div_pos pi_pos hL).le (abs_sin_le_one _)

lemma contDiff_cw (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cw L) :=
  Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const _)

lemma contDiff_coord (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_psi (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (psi L) :=
  (((contDiff_cw L).comp (contDiff_coord 0)).mul ((contDiff_cw L).comp (contDiff_coord 1))).mul
    ((contDiff_cw L).comp (contDiff_coord 2))

lemma contDiff_shear (L ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (shear L ε) :=
  contDiff_id.add ((contDiff_const.mul (contDiff_psi L)).smul contDiff_const)

lemma analyticAt_cw (L t : ℝ) : AnalyticAt ℝ (cw L) t :=
  Real.analyticAt_cos.comp ((analyticAt_const.mul analyticAt_id).div_const)

lemma analyticAt_coord (i : Fin 3) (x : E3) : AnalyticAt ℝ (fun x : E3 => x i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt x

lemma analyticAt_psi (L : ℝ) (x : E3) : AnalyticAt ℝ (psi L) x :=
  (((analyticAt_cw L _).comp (analyticAt_coord 0 x)).mul
    ((analyticAt_cw L _).comp (analyticAt_coord 1 x))).mul
    ((analyticAt_cw L _).comp (analyticAt_coord 2 x))

lemma analyticOnNhd_shear (L ε : ℝ) : AnalyticOnNhd ℝ (shear L ε) univ := fun x _ =>
  analyticAt_id.add ((analyticAt_const.mul (analyticAt_psi L x)).smul analyticAt_const)

/-- The directional derivative of `ψ`. -/
def dpsi (L : ℝ) (x v : E3) : ℝ :=
  cwd L (x 0) * v 0 * cw L (x 1) * cw L (x 2) + cw L (x 0) * (cwd L (x 1) * v 1) * cw L (x 2) +
    cw L (x 0) * cw L (x 1) * (cwd L (x 2) * v 2)

lemma fderiv_psi (L : ℝ) (x v : E3) : fderiv ℝ (psi L) x v = dpsi L x v := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun s : ℝ => psi L (x + s • v)) (fderiv ℝ (psi L) x v) 0 :=
    ((contDiff_psi L).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      hline (by simp)
  have hc : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => cw L (x i + s * v i)) (cwd L (x i) * v i) 0 :=
    fun i => by
      have hl : HasDerivAt (fun s : ℝ => x i + s * v i) (v i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
      have h := (hasDerivAt_cw L (x i + 0 * v i)).comp (0 : ℝ) hl
      rw [zero_mul, add_zero] at h
      exact h
  have h2 := ((hc 0).mul (hc 1)).mul (hc 2)
  have hfun : (fun s : ℝ => psi L (x + s • v)) = fun s =>
      cw L (x 0 + s * v 0) * cw L (x 1 + s * v 1) * cw L (x 2 + s * v 2) := by
    funext s; simp [psi]
  rw [hfun] at h1
  rw [h1.unique h2]
  simp [dpsi]; ring

lemma fderiv_shear (L ε : ℝ) (x v : E3) :
    fderiv ℝ (shear L ε) x v = v + (ε * dpsi L x v) • e1 := by
  have hψ := ((contDiff_psi L).differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (shear L ε)
      (ContinuousLinearMap.id ℝ E3 + (ε • fderiv ℝ (psi L) x).smulRight e1) x :=
    (hasFDerivAt_id x).add ((hψ.const_mul ε).smul_const e1)
  rw [h.fderiv]
  simp [fderiv_psi]

lemma fderiv_shear_zero (L ε : ℝ) (x v : E3) : fderiv ℝ (shear L ε) x v 0 = v 0 := by
  simp [fderiv_shear, e1]

lemma fderiv_shear_two (L ε : ℝ) (x v : E3) : fderiv ℝ (shear L ε) x v 2 = v 2 := by
  simp [fderiv_shear, e1]

lemma fderiv_shear_one (L ε : ℝ) (x v : E3) :
    fderiv ℝ (shear L ε) x v 1 = v 1 + ε * dpsi L x v := by
  simp [fderiv_shear, e1]

include hL hε hεL in
/-- The `x₁`-stretch factor `1 + ε w(x₀) w'(x₁) w(x₂)` is positive. -/
lemma stretch_pos (x : E3) : 0 < 1 + ε * (cw L (x 0) * cwd L (x 1) * cw L (x 2)) := by
  have h : |cw L (x 0) * cwd L (x 1) * cw L (x 2)| ≤ π / L := by
    rw [abs_mul, abs_mul]
    have h1 := abs_cwd_le hL (x 1)
    have h0 := abs_cw_le L (x 0)
    have h2 := abs_cw_le L (x 2)
    calc |cw L (x 0)| * |cwd L (x 1)| * |cw L (x 2)| ≤ 1 * (π / L) * 1 := by gcongr
      _ = π / L := by ring
  have hk : ε * (π / L) < 1 := by rw [← mul_div_assoc, div_lt_one hL]; exact hεL
  have := (abs_le.1 h).1
  nlinarith

include hL hε hεL in
lemma injective_fderiv_shear (x : E3) : Injective (fderiv ℝ (shear L ε) x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv' => ?_
  have h0 : v 0 = 0 := by rw [← fderiv_shear_zero L ε x v, hv']; simp
  have h2 : v 2 = 0 := by rw [← fderiv_shear_two L ε x v, hv']; simp
  have h1 : (1 + ε * (cw L (x 0) * cwd L (x 1) * cw L (x 2))) * v 1 = 0 := by
    have := fderiv_shear_one L ε x v
    rw [hv'] at this
    simp only [dpsi, h0, h2] at this
    simp at this
    linarith
  have h1' : v 1 = 0 := (mul_eq_zero.1 h1).resolve_left (stretch_pos hL hε hεL x).ne'
  ext i; fin_cases i <;> simp [h0, h1', h2]

/-! ## The faces, the ball bound, the inverse -/

include hL in
lemma cw_faceSign (s : Bool) : cw L (faceSign s * L / 2) = 0 := by
  cases s
  · rw [show faceSign false * L / 2 = -(L / 2) by simp [faceSign]; ring]; exact cw_neg_half hL
  · rw [show faceSign true * L / 2 = L / 2 by simp [faceSign]]; exact cw_half hL

lemma psi_eq_zero_of {x : E3} {i : Fin 3} (hx : cw L (x i) = 0) : psi L x = 0 := by
  fin_cases i <;> simp_all [psi]

lemma shear_eq_self_of {x : E3} {i : Fin 3} (hx : cw L (x i) = 0) : shear L ε x = x := by
  simp [shear, psi_eq_zero_of hx]

include hL in
/-- The shear is the identity on the plane `x₀ = -L/2`. -/
lemma shear_eq_self_of_bottom {x : E3} (hx : x 0 = -(L / 2)) : shear L ε x = x :=
  shear_eq_self_of (i := 0) (by rw [hx]; exact cw_neg_half hL)

include hL in
lemma shear_eq_self_of_openFace {i : Fin 3} {s : Bool} {y : E3} (hy : y ∈ openFace L i s) :
    shear L ε y = y :=
  shear_eq_self_of (by rw [hy.1]; exact cw_faceSign hL s)

include hL in
lemma shear_eq_self_of_frontier {y : E3} (hy : y ∈ frontier (openCube 3 L)) :
    shear L ε y = y := by
  have hcl := closure_openCube_subset L (frontier_subset_closure hy)
  have hno : y ∉ openCube 3 L := fun h => hy.2 (by rwa [(isOpen_openCube L).interior_eq])
  simp only [openCube, mem_ofPred_eq, not_forall, not_lt] at hno
  obtain ⟨i, hi⟩ := hno
  have hi' : |y i| = L / 2 := le_antisymm (hcl i) hi
  refine shear_eq_self_of (i := i) ?_
  rcases abs_eq (by linarith : (0 : ℝ) ≤ L / 2) |>.1 hi' with h | h
  · rw [h]; exact cw_half hL
  · rw [h]; exact cw_neg_half hL

include hL hε hεL in
/-- **The face condition**: on each open face the shear is the identity and scales the normal
velocity component by a positive factor. -/
lemma shear_face (i : Fin 3) (s : Bool) (y : E3) (hy : y ∈ openFace L i s) :
    shear L ε y = y ∧ ∃ c > 0, ∀ v : E3, fderiv ℝ (shear L ε) y v i = c * v i := by
  refine ⟨shear_eq_self_of_openFace hL hy, ?_⟩
  have hcw : cw L (y i) = 0 := by rw [hy.1]; exact cw_faceSign hL s
  fin_cases i
  · exact ⟨1, one_pos, fun v => by simp [fderiv_shear_zero]⟩
  · refine ⟨_, stretch_pos hL hε hεL y, fun v => ?_⟩
    change fderiv ℝ (shear L ε) y v 1 = _ * v 1
    have hcw' : cw L (y 1) = 0 := hcw
    rw [fderiv_shear_one, dpsi, hcw']; ring
  · exact ⟨1, one_pos, fun v => by simp [fderiv_shear_two]⟩

include hε in
lemma norm_shear_le (x : E3) : ‖shear L ε x‖ ≤ ‖x‖ + ε := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have he : ‖(e1 : E3)‖ = 1 := by rw [e1, EuclideanSpace.norm_eq]; simp
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]
  exact mul_le_of_le_one_right hε (abs_psi_le L x)

include hε in
lemma norm_le_norm_shear_add (x : E3) : ‖x‖ ≤ ‖shear L ε x‖ + ε := by
  have h : ‖(ε * psi L x) • e1‖ ≤ ε := by
    have he : ‖(e1 : E3)‖ = 1 := by rw [e1, EuclideanSpace.norm_eq]; simp
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]
    exact mul_le_of_le_one_right hε (abs_psi_le L x)
  have h2 := norm_sub_le (shear L ε x) ((ε * psi L x) • e1)
  simp only [shear, add_sub_cancel_right] at h2
  change ‖x‖ ≤ ‖x + (ε * psi L x) • e1‖ + ε
  linarith

include hL hε hεL in
lemma contDiff_shearInv : ContDiff ℝ (⊤ : ℕ∞) (shearInv L ε) :=
  contDiff_inverse (contDiff_shear L ε) (injective_fderiv_shear hL hε hεL)
    (shear_shearInv hε) (shearInv_shear hL hε hεL)

include hL hε hεL in
lemma image_shear_closure :
    shear L ε '' closure (openCube 3 L) = closure (openCube 3 L) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (shear_mem_closure_iff hL hε hεL x).2 hx, fun hy => ?_⟩
  refine ⟨shearInv L ε y, (shear_mem_closure_iff hL hε hεL _).1 ?_, shear_shearInv hε y⟩
  rwa [shear_shearInv hε]

/-! ## The pulled-back metric is analytic and differs from `g` -/

lemma analyticOnNhd_pbMetric {g : E3 → E3 →L[ℝ] E3} (hga : AnalyticOnNhd ℝ g univ) {F : E3 → E3}
    (hFa : AnalyticOnNhd ℝ F univ) : AnalyticOnNhd ℝ (pbMetric g F) univ := fun x _ => by
  have hD : AnalyticAt ℝ (fderiv ℝ F) x := hFa.fderiv x trivial
  have hgF : AnalyticAt ℝ (fun x => g (F x)) x := (hga (F x) trivial).comp (hFa x trivial)
  have hcomp : ∀ {A B : E3 → E3 →L[ℝ] E3}, AnalyticAt ℝ A x → AnalyticAt ℝ B x →
      AnalyticAt ℝ (fun x => (A x).comp (B x)) x := fun {A B} hA hB =>
    ((ContinuousLinearMap.compL ℝ E3 E3 E3).analyticAt_bilinear (A x, B x)).comp
      (f := fun y => (A y, B y)) (hA.prod hB)
  exact hcomp ((adjL.analyticAt _).comp hD) (hcomp hgF hD)

/-- The face point `(0, L/2, 0)`. -/
def facePt (L : ℝ) : E3 := EuclideanSpace.single 1 (L / 2)

include hL in
lemma facePt_mem : facePt L ∈ closure (openCube 3 L) := by
  rw [mem_closure_openCube_iff hL]
  intro i; fin_cases i <;> simp [facePt, abs_of_pos (half_pos hL)] <;> linarith

include hL hεL in
/-- **The pulled-back metric is not `g`**: at `(0, L/2, 0)` it scales `g(e₁, e₁)` by
`(1 - ε π / L)² < 1`. -/
lemma pbMetric_shear_ne {g : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) (hε0 : 0 < ε) :
    pbMetric g (shear L ε) (facePt L) ≠ g (facePt L) := by
  intro h
  have hfix : shear L ε (facePt L) = facePt L :=
    shear_eq_self_of (i := 1) (by simp [facePt, cw_half hL])
  have hD : fderiv ℝ (shear L ε) (facePt L) e1 = (1 - ε * π / L) • e1 := by
    rw [fderiv_shear]
    have hp1 : facePt L 1 = L / 2 := by simp [facePt]
    have h0 : cw L (facePt L 0) = 1 := by simp [facePt, cw]
    have h2 : cw L (facePt L 2) = 1 := by simp [facePt, cw]
    have hc1 : cw L (facePt L 1) = 0 := by rw [hp1]; exact cw_half hL
    have h1 : cwd L (facePt L 1) = -(π / L) := by
      rw [hp1, cwd, show π * (L / 2) / L = π / 2 by field_simp, sin_pi_div_two, mul_one]
    have he0 : e1 0 = 0 := by simp [e1]
    have he1 : e1 1 = 1 := by simp [e1]
    have he2 : e1 2 = 0 := by simp [e1]
    have hdpsi : dpsi L (facePt L) e1 = -(π / L) := by
      rw [dpsi, h0, h2, h1, hc1, he0, he1, he2]; ring
    rw [hdpsi, show (1 : ℝ) - ε * π / L = 1 + ε * -(π / L) by ring, add_smul, one_smul]
  have hq := congrArg (fun A : E3 →L[ℝ] E3 => ⟪A e1, e1⟫) h
  simp only [inner_pbMetric, hfix, hD, map_smul, inner_smul_left, inner_smul_right] at hq
  have hpos := hg.pos (facePt L) e1 (by simp [e1])
  have hk0 : 0 < 1 - ε * π / L := by
    have : ε * π / L < 1 := by rw [div_lt_one hL]; exact hεL
    linarith
  have hk1 : 1 - ε * π / L < 1 := by
    have : 0 < ε * π / L := by positivity
    linarith
  have : (1 - ε * π / L) * (1 - ε * π / L) < 1 := by nlinarith
  rw [real_inner_comm] at hpos
  simp only [conj_trivial] at hq
  nlinarith [mul_lt_mul_of_pos_right this hpos]

include hL hε hεL in
/-- The shear as a homeomorphism of `ℝ³`. -/
def shearHomeo : E3 ≃ₜ E3 where
  toFun := shear L ε
  invFun := shearInv L ε
  left_inv := shearInv_shear hL hε hεL
  right_inv := shear_shearInv hε
  continuous_toFun := (contDiff_shear L ε).continuous
  continuous_invFun := (contDiff_shearInv hL hε hεL).continuous

lemma coe_shearHomeo : (shearHomeo hL hε hεL : E3 → E3) = shear L ε := rfl

end

end MathlibExt.Analysis.Scattering.CubeShear3D
