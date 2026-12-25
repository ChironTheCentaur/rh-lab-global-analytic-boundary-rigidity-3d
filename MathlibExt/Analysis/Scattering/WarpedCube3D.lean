/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D
public import MathlibExt.Analysis.Scattering.BncRigidityWitness3D

/-!
# Warped metrics `dx₀² + k(x₀)⁻¹ (dx₁² + dx₂²)` on the cube (BR2-global example, rung a)

For a smooth positive profile `k`, the cometric `G = diag(1, k(x₀), k(x₀))` (metric
`g = dx₀² + k(x₀)⁻¹ (dx₁² + dx₂²)`). Along its unit geodesics `x_j' = k(x₀) ξ_j`, `ξ_j' = 0`
(`j = 1, 2`), `x₀' = ξ₀` and `ξ₀' = -½ k'(x₀) (ξ₁² + ξ₂²)`. Hence:

* `isMetricCubeConvex_kG`: if `t k'(t) ≤ 0` for every `t`, every closed cube `Q_L` is convex for
  the geodesics (the coordinate squares are quasi-convex);
* `not_stays_kG`: if `k'(-L/2) > 0`, a unit geodesic tangent to the bottom face at a point of the
  open face leaves the closed cube at once (strict convexity of the bottom face, `hstrict` of
  `BoundaryRigidityGlobal3D.exists_isometry_of_riemDist_eq`).

Standard Riemannian geometry, written for the non-vacuity example of the global theorem.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.WarpedCube3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
  MathlibExt.Analysis.Scattering.BncMetricFlow3D
  MathlibExt.Analysis.Scattering.BncRigidityWitness3D
  MathlibExt.Analysis.Scattering.BncCoordinates3D
  MathlibExt.Analysis.Scattering.BncChartMetric3D
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D
  MathlibExt.Analysis.ODE.BncGeodesicField
  MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D

noncomputable section

local notation "E3" => Ed 3

/-! ## The warped cometric -/

/-- The cometric `diag(1, k(x₀), k(x₀))`. -/
def kG (k : ℝ → ℝ) (x : E3) : E3 →L[ℝ] E3 := mk (k (x 0))

/-- The metric `diag(1, k(x₀)⁻¹, k(x₀)⁻¹)`. -/
def kg (k : ℝ → ℝ) (x : E3) : E3 →L[ℝ] E3 := mk (k (x 0))⁻¹

variable {k : ℝ → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkpos : ∀ t, 0 < k t)

include hk in
lemma contDiff_k0 : ContDiff ℝ (⊤ : ℕ∞) fun x : E3 => k (x 0) :=
  hk.comp (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff

include hk hkpos in
lemma isCometric_kG : IsCometric (kG k) := isCometric_mk (contDiff_k0 hk) fun _ => hkpos _

include hk hkpos in
lemma isCometric_kg : IsCometric (kg k) :=
  isCometric_mk ((contDiff_k0 hk).inv fun _ => (hkpos _).ne') fun _ => inv_pos.2 (hkpos _)

include hkpos in
lemma kg_comp_kG (x : E3) : (kg k x).comp (kG k x) = ContinuousLinearMap.id ℝ E3 := by
  rw [kg, kG, mk_comp, inv_mul_cancel₀ (hkpos _).ne', mk_one]

include hkpos in
lemma kG_comp_kg (x : E3) : (kG k x).comp (kg k x) = ContinuousLinearMap.id ℝ E3 := by
  rw [kg, kG, mk_comp, mul_inv_cancel₀ (hkpos _).ne', mk_one]

lemma kG_apply (x u : E3) (i : Fin 3) :
    kG k x u i = if i = 0 then u 0 else k (x 0) * u i := mk_apply _ _ _

include hk hkpos in
lemma fderiv_kG_apply (x a u : E3) :
    fderiv ℝ (kG k) x a u = (deriv k (x 0) * a 0) • (u - P0 u) := by
  have hl : HasDerivAt (fun s : ℝ => x + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have hG1 : HasDerivAt (fun s : ℝ => kG k (x + s • a)) (fderiv ℝ (kG k) x a) 0 :=
    (((isCometric_kG hk hkpos).smooth.differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hl (by simp)
  have hk1 : HasDerivAt (fun s : ℝ => k ((x + s • a) 0)) (deriv k (x 0) * a 0) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => (x + s • a) 0) (a 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a 0)).const_add (x 0)
    exact ((hk.differentiable (by simp)) _).hasDerivAt.comp_of_eq 0 h0 (by simp)
  have hG2 : HasDerivAt (fun s : ℝ => kG k (x + s • a))
      ((deriv k (x 0) * a 0) • (ContinuousLinearMap.id ℝ E3 - P0)) 0 := by
    have := (hk1.smul_const (ContinuousLinearMap.id ℝ E3 - P0)).const_add P0
    exact this
  rw [hG1.unique hG2]
  simp

include hk hkpos in
lemma posGrad_kG (q : Phase 3) :
    posGrad (metricHam (kG k)) q =
      (1 / 2 * deriv k (q.1 0) * (q.2 1 ^ 2 + q.2 2 ^ 2)) • e0 := by
  refine ext_inner_right ℝ fun a => ?_
  rw [inner_posGrad_metricHam (isCometric_kG hk hkpos), fderiv_kG_apply hk hkpos,
    real_inner_smul_left, real_inner_smul_right]
  have hP : ∀ u : E3, u - P0 u = WithLp.toLp 2 ![0, u 1, u 2] := fun u => by
    ext i; fin_cases i <;> simp [P0, e0]
  rw [hP]
  simp [PiLp.inner_apply, Fin.sum_univ_three, e0]
  ring

/-- The speed factor of coordinate `i`: `x_i' = c_i(x) ξ_i`. -/
def cf (k : ℝ → ℝ) (x : E3) (i : Fin 3) : ℝ := if i = 0 then 1 else k (x 0)

@[simp] lemma cf_zero (x : E3) : cf k x 0 = 1 := by simp [cf]

include hkpos in
lemma cf_pos (x : E3) (i : Fin 3) : 0 < cf k x i := by
  unfold cf; split_ifs
  · exact one_pos
  · exact hkpos _

lemma kG_apply' (x u : E3) (i : Fin 3) : kG k x u i = cf k x i * u i := by
  rw [kG_apply, cf]; split_ifs with h
  · subst h; ring
  · rfl

variable {R : ℝ} (hR : 0 < R)

include hk hkpos in
/-- Along a unit geodesic in the ball, with `t k'(t) ≤ 0`: the coordinate square `x_i²` has
derivative `2 c_i w` with `w = x_i ξ_i` nondecreasing. -/
lemma kG_coord_sq (hmono : ∀ t, t * deriv k t ≤ 0) {q : Phase 3}
    (hH : metricHam (kG k) q = 1 / 2) {T : ℝ}
    (hball : ∀ t ∈ Icc 0 T, ‖(metricFlow (isCometric_kG hk hkpos) hR t q).1‖ ≤ R) (i : Fin 3) :
    (∀ s ∈ Icc 0 T, HasDerivAt (fun s => (metricFlow (isCometric_kG hk hkpos) hR s q).1 i ^ 2)
      (2 * cf k (metricFlow (isCometric_kG hk hkpos) hR s q).1 i *
        ((metricFlow (isCometric_kG hk hkpos) hR s q).1 i *
          (metricFlow (isCometric_kG hk hkpos) hR s q).2 i)) s) ∧
    MonotoneOn (fun s => (metricFlow (isCometric_kG hk hkpos) hR s q).1 i *
      (metricFlow (isCometric_kG hk hkpos) hR s q).2 i) (Icc 0 T) := by
  have hband : metricHam (kG k) q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hH]; norm_num
  set φ := fun s => metricFlow (isCometric_kG hk hkpos) hR s q
  have hx : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => (φ s).1 i) (cf k (φ s).1 i * (φ s).2 i) s :=
    fun s hs => by
      have h := hasDerivAt_coord (metricFlow_velocity (isCometric_kG hk hkpos) hR hband
        (hball s hs)) i
      rwa [kG_apply'] at h
  have hp : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => (φ s).2 i)
      (-((1 / 2 * deriv k ((φ s).1 0) * ((φ s).2 1 ^ 2 + (φ s).2 2 ^ 2)) * e0 i)) s :=
    fun s hs => by
      have h := hasDerivAt_coord (metricFlow_momentum (isCometric_kG hk hkpos) hR hband
        (hball s hs)) i
      rw [posGrad_kG hk hkpos] at h
      simpa using h
  set w := fun s => (φ s).1 i * (φ s).2 i
  have hwd : ∀ s ∈ Icc 0 T, HasDerivAt w (cf k (φ s).1 i * (φ s).2 i * (φ s).2 i +
      (φ s).1 i * (-((1 / 2 * deriv k ((φ s).1 0) * ((φ s).2 1 ^ 2 + (φ s).2 2 ^ 2)) * e0 i)))
      s := fun s hs => (hx s hs).mul (hp s hs)
  refine ⟨fun s hs => ?_, ?_⟩
  · have := (hx s hs).pow 2
    convert this using 1
    push_cast; ring
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s hs => (hwd s hs).continuousAt.continuousWithinAt) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hwd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
      rw [(hwd s hs').deriv]
      have hc := cf_pos hkpos (φ s).1 i
      have h1 : 0 ≤ cf k (φ s).1 i * (φ s).2 i * (φ s).2 i := by
        rw [mul_assoc]; exact mul_nonneg hc.le (mul_self_nonneg _)
      have h2 : 0 ≤ (φ s).1 i * (-((1 / 2 * deriv k ((φ s).1 0) *
          ((φ s).2 1 ^ 2 + (φ s).2 2 ^ 2)) * e0 i)) := by
        by_cases hi : i = 0
        · subst hi
          have he : e0 0 = 1 := by simp [e0]
          rw [he]
          have hm := hmono ((φ s).1 0)
          have hsq : 0 ≤ (φ s).2 1 ^ 2 + (φ s).2 2 ^ 2 := by positivity
          nlinarith [mul_nonneg (neg_nonneg.2 hm) hsq]
        · have he : e0 i = 0 := by simp [e0, hi]
          rw [he]; simp
      linarith

include hk hkpos in
/-- **Cube convexity of the warped metric**, for every cube, when `t k'(t) ≤ 0`. -/
theorem isMetricCubeConvex_kG (hmono : ∀ t, t * deriv k t ≤ 0) {L : ℝ} :
    IsMetricCubeConvex (isCometric_kG hk hkpos) hR L where
  closed := by
    intro y θ hH T hT hball hy hyT t ht
    have hne : (openCube 3 L).Nonempty := closure_nonempty_iff.1 ⟨y, hy⟩
    refine mem_closure_openCube_of_abs_le hne fun i => ?_
    obtain ⟨hf, hwm⟩ := kG_coord_sq hk hkpos hR hmono hH hball i
    have hmax := le_max_of_deriv_monotone hf
      (fun s _ => mul_pos two_pos (cf_pos hkpos _ i)) hwm ht
    have h0 : (metricFlow (isCometric_kG hk hkpos) hR 0 (y, θ)).1 = y := by
      simp [metricFlow_zero]
    have hy' := closure_openCube_subset L hy i
    have hyT' := closure_openCube_subset L hyT i
    simp only [h0] at hmax
    have hL2 : 0 ≤ L / 2 := (abs_nonneg _).trans hy'
    rw [← sq_le_sq₀ (abs_nonneg _) hL2, sq_abs]
    refine hmax.trans (max_le ?_ ?_)
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy' 2
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyT' 2
  inflow := by
    rintro q ⟨⟨i, s, hface, hinw⟩, hE⟩ T hball hyT t ht j
    have hH : metricHam (kG k) q = 1 / 2 := le_antisymm hE.2 hE.1
    obtain ⟨hf, hwm⟩ := kG_coord_sq hk hkpos hR hmono hH hball j
    obtain ⟨z, hz⟩ : (openCube 3 L).Nonempty := by
      obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨_, hyT⟩; exact ⟨z, hz⟩
    have hL2 : 0 < L / 2 := lt_of_le_of_lt (abs_nonneg _) (hz j)
    have h0 : (metricFlow (isCometric_kG hk hkpos) hR 0 q).1 = q.1 := by simp [metricFlow_zero]
    have hT' := closure_openCube_subset L hyT j
    have hq1 : |q.1 j| ≤ L / 2 := by
      by_cases hk' : j = i
      · subst hk'; rw [hface.1, abs_div, abs_mul, abs_faceSign, one_mul, abs_of_pos (by linarith),
          abs_two]
      · exact (hface.2 j hk').le
    have hstart : (metricFlow (isCometric_kG hk hkpos) hR 0 q).1 j ^ 2 < (L / 2) ^ 2 ∨
        (metricFlow (isCometric_kG hk hkpos) hR 0 q).1 j *
          (metricFlow (isCometric_kG hk hkpos) hR 0 q).2 j < 0 := by
      rw [metricFlow_zero]
      by_cases hk' : j = i
      · subst hk'
        right
        have hmg : momGrad (metricHam (kG k)) q j = cf k q.1 j * q.2 j := by
          rw [momGrad_metricHam (isCometric_kG hk hkpos), kG_apply']
        rw [hmg] at hinw
        rw [hface.1]
        have hfs : faceSign s * q.2 j < 0 := by
          have hc := cf_pos hkpos q.1 j
          by_contra hcon; push Not at hcon; nlinarith [mul_nonneg hc.le hcon]
        have : faceSign s * L / 2 * q.2 j = (L / 2) * (faceSign s * q.2 j) := by ring
        rw [this]; exact mul_neg_of_pos_of_neg hL2 hfs
      · left
        rw [← sq_abs]
        exact pow_lt_pow_left₀ (hface.2 j hk') (abs_nonneg _) two_ne_zero
    have hlt := lt_of_deriv_monotone hf (fun s _ => mul_pos two_pos (cf_pos hkpos _ j)) hwm
      (by rw [h0, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq1 2)
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT' 2) hstart ht
    rw [← sq_abs] at hlt
    exact (pow_lt_pow_iff_left₀ (abs_nonneg _) hL2.le two_ne_zero).1 hlt

include hk hkpos in
/-- **Strict convexity of the bottom face.** If `k'(-L/2) > 0` and `√3 L / 2 ≤ R`, a unit geodesic
tangent to the bottom face at a point `y` of the open face leaves the closed cube immediately. -/
theorem not_stays_kG {L : ℝ} (hRL : Real.sqrt 3 * L / 2 ≤ R) (hstr : 0 < deriv k (-(L / 2)))
    {y : E3} (hy : y ∈ openFace L 0 false) :
    ∀ θ, metricHam (kG k) (y, θ) = 1 / 2 → (kG k y θ) 0 = 0 → ∀ T > 0,
      ¬ ∀ t ∈ Icc 0 T, (metricFlow (isCometric_kG hk hkpos) hR t (y, θ)).1 ∈
        closure (openCube 3 L) := by
  intro θ hH hθ0 T hT hstay
  set φ := fun s => metricFlow (isCometric_kG hk hkpos) hR s (y, θ)
  have hband : metricHam (kG k) (y, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hH]; norm_num
  have hball : ∀ t ∈ Icc 0 T, ‖(φ t).1‖ ≤ R := fun t ht => by
    have := norm_le_of_mem_closure_openCube (d := 3) (by norm_num) (hstay t ht)
    push_cast at this; linarith
  have hy0 : y 0 = -(L / 2) := by rw [hy.1]; simp [faceSign]; ring
  have hθ0' : θ 0 = 0 := by rwa [kG_apply', cf_zero, one_mul] at hθ0
  -- the tangential momentum is nonzero
  have hsq : 0 < θ 1 ^ 2 + θ 2 ^ 2 := by
    have hE : ⟪θ, kG k y θ⟫ = 1 := by unfold metricHam at hH; simp only at hH; linarith
    rw [real_inner_comm, kG, inner_mk, hθ0'] at hE
    have hkp := hkpos (y 0)
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg (θ 1), sq_nonneg (θ 2)]
  -- the coordinate x₀ and the momentum ξ₀
  have hx : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => (φ s).1 0) ((φ s).2 0) s := fun s hs => by
    have h := hasDerivAt_coord (metricFlow_velocity (isCometric_kG hk hkpos) hR hband
      (hball s hs)) 0
    rwa [kG_apply', cf_zero, one_mul] at h
  have hp : HasDerivAt (fun s => (φ s).2 0)
      (-(1 / 2 * deriv k ((φ 0).1 0) * ((φ 0).2 1 ^ 2 + (φ 0).2 2 ^ 2))) 0 := by
    have h := hasDerivAt_coord (metricFlow_momentum (isCometric_kG hk hkpos) hR hband
      (hball 0 ⟨le_rfl, hT.le⟩)) 0
    rw [posGrad_kG hk hkpos] at h
    simpa [e0] using h
  have hφ0 : φ 0 = (y, θ) := metricFlow_zero _ _ _
  rw [hφ0] at hp
  simp only [hy0] at hp
  have hneg : -(1 / 2 * deriv k (-(L / 2)) * (θ 1 ^ 2 + θ 2 ^ 2)) < 0 := by
    have := mul_pos (mul_pos one_half_pos hstr) hsq; linarith
  -- ξ₀ < 0 on some (0, ε)
  have hsl := hp.tendsto_slope.mono_left
    (nhdsWithin_mono _ fun u (hu : u ∈ Ioi (0 : ℝ)) => ne_of_gt hu)
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), slope (fun s => (φ s).2 0) 0 u < 0 := hsl (Iio_mem_nhds hneg)
  obtain ⟨ε, hε, hεs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 hev)
  set t := min (ε / 2) T
  have ht0 : 0 < t := lt_min (half_pos hε) hT
  have htT : t ≤ T := min_le_right _ _
  have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hpneg : ∀ u ∈ Ioo 0 t, (φ u).2 0 < 0 := fun u hu => by
    have h := hεs ⟨hu.1, hu.2.trans htε⟩
    simp only [mem_ofPred_eq, slope_def_field] at h
    rw [hφ0, hθ0', sub_zero, sub_zero] at h
    exact (div_neg_iff.1 h).elim (fun h' => absurd h'.2 (not_lt.2 hu.1.le))
      (fun h' => h'.1)
  -- so x₀ decreases strictly on [0, t]
  have hanti : StrictAntiOn (fun s => (φ s).1 0) (Icc 0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t)
      (fun s hs => (hx s ⟨hs.1, hs.2.trans htT⟩).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hx s ⟨hs.1.le, hs.2.le.trans htT⟩).deriv]
    exact hpneg s hs
  have hlt : (φ t).1 0 < (φ 0).1 0 := hanti ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  rw [hφ0] at hlt
  simp only [hy0] at hlt
  have hin := closure_openCube_subset L (hstay t ⟨ht0.le, htT⟩) 0
  have := neg_abs_le ((φ t).1 0)
  linarith

/-! ## Vertical lines are the normal geodesics: the bottom chart is the identity -/

lemma kG_e0 (z : E3) : kG k z e0 = e0 := by
  ext i; rw [kG, mk_apply]; split_ifs with h <;> simp [e0, h]

lemma metricHam_kG_e0 (z : E3) : metricHam (kG k) (z, e0) = 1 / 2 := by
  simp only [metricHam, kG_e0]; simp [e0]

include hk hkpos in
lemma hamField_kG_e0 (z : E3) : hamField (metricHam (kG k)) (z, e0) = (e0, 0) := by
  have hm : momGrad (metricHam (kG k)) (z, e0) = e0 := by
    rw [momGrad_metricHam (isCometric_kG hk hkpos)]; exact kG_e0 z
  have hp : posGrad (metricHam (kG k)) (z, e0) = 0 := by
    rw [posGrad_kG hk hkpos]; simp [e0]
  rw [hamField, hm, hp, neg_zero]

include hk hkpos in
lemma metricFlow_kG_line {z : E3} {T : ℝ} (hball : ∀ s ∈ Icc 0 T, ‖z + s • e0‖ ≤ R) :
    ∀ s ∈ Icc 0 T, metricFlow (isCometric_kG hk hkpos) hR s (z, e0) = (z + s • e0, e0) := by
  intro s hs
  have h := hamFlow_eq_of_hamilton (contDiff_metricHam (isCometric_kG hk hkpos).smooth) hR
    (isCoerciveOn_metricHam (isCometric_kG hk hkpos) R) (q := ((z, e0) : Phase 3))
    (by rw [metricHam_kG_e0]; norm_num)
    (γ := fun s : ℝ => ((z + s • e0, e0) : Phase 3)) (by simp)
    (fun s hs => ⟨hball s hs, by
      rw [hamField_kG_e0 hk hkpos]
      exact (((hasDerivAt_id s).smul_const e0).const_add z).prodMk (hasDerivAt_const s e0)
        |>.congr_deriv (by simp)⟩) s hs
  exact h.symm

lemma bncNorm_kG (z : E3) : bncNorm (kG k) z = 1 := by
  rw [bncNorm, kG_e0]; simp [e0]

include hk hkpos in
/-- **The boundary normal chart of the warped metric is the identity on `closedBall 0 R`.** -/
theorem bncMap_kG {x : E3} (hx : ‖x‖ ≤ R) : bncMap (isCometric_kG hk hkpos) hR x = x := by
  have hb : gaugeBase 0 x = x - x 0 • e0 := by simp [gaugeBase]
  simp only [bncMap, bncDatum, bncNorm_kG, one_smul]
  rcases le_or_gt 0 (x 0) with h | h
  · rw [metricFlow_kG_line hk hkpos hR (T := x 0) (fun s hs => ?_) _ ⟨h, le_rfl⟩, hb,
      sub_add_cancel]
    rw [hb, show x - x 0 • e0 + s • e0 = x + (s - x 0) • e0 by rw [sub_smul]; abel]
    refine (norm_add_e0_le ?_).trans hx
    rw [abs_of_nonneg (by linarith [hs.1] : 0 ≤ x 0 + (s - x 0)), abs_of_nonneg h]; linarith [hs.2]
  · have hl := metricFlow_kG_line hk hkpos hR (z := x) (T := -x 0) (fun s hs => by
      refine (norm_add_e0_le ?_).trans hx
      rw [abs_of_nonpos (by linarith [hs.2]), abs_of_neg h]; linarith [hs.1]) (-x 0)
      ⟨by linarith, le_rfl⟩
    rw [show x + -x 0 • e0 = gaugeBase 0 x by rw [hb, neg_smul, sub_eq_add_neg]] at hl
    rw [← hl, ← metricFlow_add, add_neg_cancel, metricFlow_zero]

/-- The model boundary normal form `H(a, t) = k(t)⁻¹ I`. -/
def kH (k : ℝ → ℝ) (_a : V2) (t : ℝ) : V2 →L[ℝ] V2 := (k t)⁻¹ • ContinuousLinearMap.id ℝ V2

include hk hkpos in
lemma fderiv_bncMap_kG {x : E3} (hx : ‖x‖ < R) :
    fderiv ℝ (bncMap (isCometric_kG hk hkpos) hR) x = ContinuousLinearMap.id ℝ E3 := by
  have h : bncMap (isCometric_kG hk hkpos) hR =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)) fun z hz =>
      bncMap_kG hk hkpos hR (mem_ball_zero_iff.1 hz).le
  rw [h.fderiv_eq, fderiv_id]

include hk hkpos in
theorem chartTan_kg {a : V2} {t : ℝ} (h : ‖emb a t‖ < R) :
    chartTan (isCometric_kG hk hkpos) hR (kg k) a t = kH k a t := by
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  rw [inner_chartTan, pb, bncMap_kG hk hkpos hR h.le, fderiv_bncMap_kG hk hkpos hR h]
  simp only [ContinuousLinearMap.id_apply, kg, inner_mk, tanIncl_apply, kH,
    smul_apply, inner_smul_left, RCLike.conj_to_real]
  have e : (emb u 0) 1 * (emb v 0) 1 + (emb u 0) 2 * (emb v 0) 2 = ⟪u, v⟫ := by
    simp [emb, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [emb_zero, emb_zero, mul_zero, zero_add, e, emb_zero]

include hk hkpos in
lemma dNor_kH (a : V2) :
    dNor (kH k) a 0 = (-(deriv k 0 / k 0 ^ 2)) • ContinuousLinearMap.id ℝ V2 := by
  have hkd : Differentiable ℝ k := hk.differentiable (by simp)
  have hinv : Differentiable ℝ fun t => (k t)⁻¹ := hkd.inv fun t => (hkpos t).ne'
  have hF : DifferentiableAt ℝ (unc2 (kH k)) (a, 0) :=
    ((hinv.comp differentiable_snd).smul_const (ContinuousLinearMap.id ℝ V2)) (a, 0)
  have hline : HasDerivAt (fun s : ℝ => ((a, s) : V2 × ℝ)) ((0 : V2), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 a).prodMk (hasDerivAt_id 0)
  have h1 := hF.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun s : ℝ => kH k a s)
      ((-(deriv k 0 / k 0 ^ 2)) • ContinuousLinearMap.id ℝ V2) 0 := by
    change HasDerivAt (fun s : ℝ => (k s)⁻¹ • ContinuousLinearMap.id ℝ V2) _ 0
    have := ((hkd 0).hasDerivAt.inv (hkpos 0).ne').smul_const (ContinuousLinearMap.id ℝ V2)
    convert this using 2
    ring
  exact h1.unique h2

include hk hkpos in
lemma kH_convex (hstr : 0 < deriv k 0) (a : V2) (w : V2) (hw : w ≠ 0) :
    ⟪dNor (kH k) a 0 w, w⟫ < 0 := by
  rw [dNor_kH hk hkpos, smul_apply, ContinuousLinearMap.id_apply,
    inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]
  have h1 : 0 < deriv k 0 / k 0 ^ 2 := div_pos hstr (pow_pos (hkpos 0) 2)
  nlinarith [norm_pos_iff.2 hw, mul_pos h1 (pow_pos (norm_pos_iff.2 hw) 2)]

/-! ## The translate to the bottom-face frame -/

lemma norm_tanPart_le (p : E3) : ‖tanPart p‖ ≤ ‖p‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [tanPart, Fin.sum_univ_two, Fin.sum_univ_three]
  nlinarith [sq_nonneg (p 0)]

lemma norm_emb_le (a : V2) (t : ℝ) : ‖emb a t‖ ≤ ‖a‖ + |t| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_emb_sq]
  nlinarith [abs_nonneg t, norm_nonneg a, sq_abs t]

lemma shiftM_kG (L : ℝ) : shiftM (kG k) L = kG (fun t => k (t - L / 2)) := by
  funext z; simp [shiftM, kG, shiftC]

lemma shiftM_kg (L : ℝ) : shiftM (kg k) L = kg (fun t => k (t - L / 2)) := by
  funext z; simp [shiftM, kg, shiftC]

lemma chartTan_congr_G {G G' : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (hG' : IsCometric G')
    (h : G = G') {Rb : ℝ} (hRb : 0 < Rb) (g : E3 → E3 →L[ℝ] E3) :
    chartTan hG hRb g = chartTan hG' hRb g := by
  subst h; rfl

include hk hkpos in
/-- **Strict convexity of the bottom face in boundary normal coordinates** (`hconvb`, and with
`a = tanPart p` also `hconvbh`, of the global theorem): the translated warped metric has
`∂ₜ H(a, 0) = -k'(-L/2) / k(-L/2)² · I < 0` near every point of `ball 0 Rb`. -/
theorem hconvb_kG {L : ℝ} (hstr : 0 < deriv k (-(L / 2))) {Rb : ℝ} (hRb : 0 < Rb) {p : E3}
    (hp : ‖p‖ < Rb) :
    ∃ κ > 0, ∀ a : V2, dist a (tanPart p) < κ → ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTan (isCometric_shiftM (isCometric_kG hk hkpos) L) hRb (shiftM (kg k) L))
        a 0 w, w⟫ < 0 := by
  set ks : ℝ → ℝ := fun t => k (t - L / 2)
  have hks : ContDiff ℝ (⊤ : ℕ∞) ks := hk.comp (contDiff_id.sub contDiff_const)
  have hkspos : ∀ t, 0 < ks t := fun t => hkpos _
  have hd : deriv ks 0 = deriv k (-(L / 2)) := by
    simp only [ks]; rw [deriv_comp_sub_const]; simp
  set ρ := (Rb - ‖p‖) / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  have hbox : ∀ a : V2, ∀ t : ℝ, dist a (tanPart p) < ρ → |t| < ρ →
      chartTan (isCometric_shiftM (isCometric_kG hk hkpos) L) hRb (shiftM (kg k) L) a t =
        kH ks a t := by
    intro a t ha ht
    rw [chartTan_congr_G _ (isCometric_kG hks hkspos) (shiftM_kG L), shiftM_kg L]
    refine chartTan_kg hks hkspos hRb ?_
    have h1 : ‖a‖ ≤ ‖tanPart p‖ + dist a (tanPart p) := by
      have := norm_le_norm_add_norm_sub' a (tanPart p); rw [dist_eq_norm]; linarith
    have := norm_emb_le a t
    have := norm_tanPart_le p
    simp only [ρ] at ha ht; linarith
  refine ⟨ρ, hρ, fun a ha w hw => ?_⟩
  rw [dNor_eq_of_agree hbox ha]
  exact kH_convex hks hkspos (by rw [hd]; exact hstr) a w hw

/-! ## The concrete profile `k₀(t) = (1 + t²)⁻¹`: `g₀ = dx₀² + (1 + x₀²)(dx₁² + dx₂²)` -/

/-- The profile `k₀(t) = (1 + t²)⁻¹`. -/
def k0 (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹

lemma k0_pos (t : ℝ) : 0 < k0 t := inv_pos.2 (by positivity)

lemma contDiff_k0' : ContDiff ℝ (⊤ : ℕ∞) k0 :=
  (contDiff_const.add (contDiff_id.pow 2)).inv fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'

lemma hasDerivAt_k0 (t : ℝ) : HasDerivAt k0 (-(2 * t) / (1 + t ^ 2) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  have h := h1.inv (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
  exact h

lemma deriv_k0 (t : ℝ) : deriv k0 t = -(2 * t) / (1 + t ^ 2) ^ 2 := (hasDerivAt_k0 t).deriv

lemma k0_mono (t : ℝ) : t * deriv k0 t ≤ 0 := by
  rw [deriv_k0, mul_div_assoc']
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) (by positivity)

lemma k0_strict {L : ℝ} (hL : 0 < L) : 0 < deriv k0 (-(L / 2)) := by
  rw [deriv_k0]; exact div_pos (by linarith) (by positivity)

/-- The metric `g₀ = diag(1, 1 + x₀², 1 + x₀²)`, entire. -/
lemma kg_k0 (x : E3) : kg k0 x = BncRigidityWitness3D.mk (1 + x 0 ^ 2) := by simp [kg, k0]

lemma analyticOnNhd_mk {c : E3 → ℝ} (hc : AnalyticOnNhd ℝ c univ) :
    AnalyticOnNhd ℝ (fun x => BncRigidityWitness3D.mk (c x)) univ := fun x _ =>
  analyticAt_const.add ((hc x (mem_univ _)).smul analyticAt_const)

lemma analyticOnNhd_kg_k0 : AnalyticOnNhd ℝ (kg k0) univ := by
  have : kg k0 = fun x : E3 => BncRigidityWitness3D.mk (1 + x 0 ^ 2) := funext kg_k0
  rw [this]
  refine analyticOnNhd_mk fun x _ => analyticAt_const.add ?_
  exact ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).analyticAt x).pow 2

end

end MathlibExt.Analysis.Scattering.WarpedCube3D
