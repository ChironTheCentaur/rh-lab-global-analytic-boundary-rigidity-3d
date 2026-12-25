/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryLensMatch3D
public import MathlibExt.Analysis.Scattering.BoundaryIsometryWiring3D

/-!
# Global boundary rigidity of real-analytic simple metrics on the cube (BR2-global, rung 4d)

Two real-analytic metrics `g`, `ĝ` on a neighbourhood of the closed cube `Q = Q_L ⊂ ℝ³`, simple
there, with the same boundary distance function on `∂Q × ∂Q`, are isometric by a bijection of `Q`
that is the identity on `∂Q`:

* `exists_isometry_of_riemDist_eq`: the theorem. The local step (`BoundaryIsometryWiring3D`, from
  the analytic boundary determination of rung 1) gives a local isometry `Ψ` at a bottom-face point
  `y`; the continuation step (`MetricGlobalIsometry3D`) and the lens-data matching
  (`BoundaryLensMatch3D`) extend it to the whole cube.

The local step is written for the boundary plane `x₀ = 0`, the cube here has its bottom face at
`x₀ = -L/2`: the metrics are translated by `c = (L/2) e₀` for that step only (`shiftM`), and its
two strict-convexity hypotheses are stated for the translates.

Known mathematics (Lassas–Sharafutdinov–Uhlmann 2003, real-analytic simple manifolds); this is a
formalization, nothing new.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.BncChartMetric3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D
  MathlibExt.Analysis.Scattering.PullbackContinuation
  MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D
  MathlibExt.Analysis.Scattering.BoundaryLensMatch3D
  MathlibExt.Analysis.Scattering.BoundaryIsometryWiring3D
  MathlibExt.Analysis.ODE.BncGeodesicField

noncomputable section

local notation "E3" => Ed 3

/-! ## Translation to the frame of the local step -/

section Shift

/-- The translation vector `c = (L/2) e₀`, taking the bottom face `x₀ = -L/2` to `x₀ = 0`. -/
def shiftC (L : ℝ) : E3 := EuclideanSpace.single 0 (L / 2)

@[simp] lemma shiftC_apply_zero (L : ℝ) : shiftC L 0 = L / 2 := by simp [shiftC]

lemma shiftC_apply_ne {L : ℝ} {j : Fin 3} (hj : j ≠ 0) : shiftC L j = 0 := by
  simp [shiftC, hj]

/-- A field translated by `c`: `F_c(z) = F(z - c)`. -/
def shiftM {X : Type*} (F : E3 → X) (L : ℝ) : E3 → X := fun z => F (z - shiftC L)

lemma isCometric_shiftM {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (L : ℝ) :
    IsCometric (shiftM G L) where
  smooth := hG.smooth.comp (contDiff_id.sub contDiff_const)
  symm := fun x => hG.symm (x - shiftC L)
  pos := fun x => hG.pos (x - shiftC L)

/-- Distances are translation invariant. -/
lemma riemDist_shift {S : Set E3} (A : AnisoMatR 3) (c p q : E3) :
    riemDist {z | z - c ∈ S} (fun z => A (z - c)) (p + c) (q + c) = riemDist S A p q := by
  unfold riemDist
  congr 1
  ext ℓ
  constructor
  · rintro ⟨γ, ⟨h0, h1, hm, hγ⟩, rfl⟩
    refine ⟨fun t => γ t - c, ⟨by simp [h0], by simp [h1], fun t ht => hm t ht,
      hγ.sub contDiff_const⟩, ?_⟩
    unfold riemCurveLen
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [deriv_sub_const, riemSpeed]
  · rintro ⟨γ, ⟨h0, h1, hm, hγ⟩, rfl⟩
    refine ⟨fun t => γ t + c, ⟨by simp [h0], by simp [h1], fun t ht => by simpa using hm t ht,
      hγ.add contDiff_const⟩, ?_⟩
    unfold riemCurveLen
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [deriv_add_const, riemSpeed, add_sub_cancel_right]

end Shift

/-! ## The theorem -/

section Main

variable {G Gh : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ}
  (hR : 0 < R)

lemma shift_apply_zero (L : ℝ) (z : E3) : (z + shiftC L) 0 = z 0 + L / 2 := by
  simp [shiftC]

lemma shift_apply_ne (L : ℝ) (z : E3) {j : Fin 3} (hj : j ≠ 0) : (z + shiftC L) j = z j := by
  simp [shiftC, hj]

include hG hGh in
/-- **Boundary rigidity of real-analytic simple metrics on the cube** (Lassas–Sharafutdinov–Uhlmann
2003, here on `Q = Q_L ⊂ ℝ³`). Let `g`, `ĝ` (cometrics `G`, `Ĝ`) be real-analytic metrics on
`ℝ³`, simple on open sets `U`, `Û` containing a larger closed cube `Q̄_{L'}` (no conjugate points,
polar convex, non-trapping, simply connected), each cube-convex on `Q`, with the **same boundary
distance function**: `d_ĝ = d_g` on `∂Q × ∂Q`. Assume the bottom face is strictly convex at one
of its points `y`: for `ĝ` in the flow form `hstrict`, and for both metrics in the boundary
normal chart form of the local step (`hconvb`, `hconvbh`, stated for the translates `shiftM` that
put the bottom face at `x₀ = 0`).

Then `g` and `ĝ` are isometric through the cube by a map fixing its boundary: there is `Φ`, a
bijection of `Q̄` onto itself and of the open cube onto itself, with `Φ = id` on `∂Q` and
`ĝ = Φ^*g` (`⟪ĝ x u, u⟫ = ⟪g (Φ x) (DΦ x u), DΦ x u⟫`) on an open set containing `Q̄`. -/
theorem exists_isometry_of_riemDist_eq {g gh : E3 → E3 →L[ℝ] E3} (hg : IsCometric g)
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
    {Rb : ℝ} (hRb : 0 < Rb) (hyb : ‖y + shiftC L‖ < Rb)
    (hconvb : ∃ κ > 0, ∀ a : V2, dist a (tanPart (y + shiftC L)) < κ → ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTan (isCometric_shiftM hG L) hRb (shiftM g L)) a 0 w, w⟫ < 0)
    (hconvbh : ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTan (isCometric_shiftM hGh L) hRb (shiftM gh L)) (tanPart (y + shiftC L)) 0 w,
        w⟫ < 0) :
    ∃ Φ : E3 → E3, BijOn Φ (closure (openCube 3 L)) (closure (openCube 3 L)) ∧
      (∀ z ∈ frontier (openCube 3 L), Φ z = z) ∧ BijOn Φ (openCube 3 L) (openCube 3 L) ∧
      ∃ O, IsOpen O ∧ closure (openCube 3 L) ⊆ O ∧
        ∀ x ∈ O, ∀ u : E3, ⟪gh x u, u⟫ = pullQuad Φ g x u := by
  set c := shiftC L with hc
  set yt := tanPart (y + c) with hyt
  set Q := closure (openCube 3 L) with hQ
  have hy0 : y 0 = -(L / 2) := by
    have h := hy.1; rw [faceSign_false] at h; linarith
  have hyc0 : (y + c) 0 = 0 := by rw [shift_apply_zero, hy0]; ring
  have hemb : emb yt 0 = y + c := by
    have := emb_tanPart (y + c); rwa [hyc0] at this
  have hcl : Q ⊆ closure (openCube 3 L') :=
    (closure_openCube_subset_openCube_of_lt hLL).trans subset_closure
  have hyQ : y ∈ Q := frontier_subset_closure (openFace_subset_frontier hL 0 false hy)
  have hyU : y ∈ U := hQU (hcl hyQ)
  have hyUh : y ∈ Uh := hQUh (hcl hyQ)
  -- the frame of the local step
  set M : Set E3 := {z | z - c ∈ Q} with hM
  set W : Set E3 := {z | z 0 < L ∧ |z 1| < L / 2 ∧ |z 2| < L / 2} with hWdef
  have hWo : IsOpen W := by
    have hc : ∀ j : Fin 3, Continuous fun z : E3 => z j := fun j =>
      (EuclideanSpace.proj j).continuous
    exact (isOpen_lt (hc 0) continuous_const).inter
      ((isOpen_lt (hc 1).abs continuous_const).inter (isOpen_lt (hc 2).abs continuous_const))
  have hpW : emb yt 0 ∈ W := by
    rw [hemb]
    refine ⟨by rw [hyc0]; exact hL, ?_, ?_⟩
    · rw [shift_apply_ne L y (by decide)]; exact hy.2 1 (by decide)
    · rw [shift_apply_ne L y (by decide)]; exact hy.2 2 (by decide)
  have hsub0 : ∀ z : E3, (z - c) 0 = z 0 - L / 2 := fun z => by simp [c, shiftC]
  have hsubj : ∀ z : E3, ∀ j : Fin 3, j ≠ 0 → (z - c) j = z j := fun z j hj => by
    simp [c, shiftC, hj]
  have hne : (openCube 3 L).Nonempty := ⟨0, fun i => by simp; linarith⟩
  have hMW : M ∩ W = {z | 0 ≤ z 0} ∩ W := by
    ext z
    constructor
    · rintro ⟨hzM, hzW⟩
      refine ⟨?_, hzW⟩
      have h := closure_openCube_subset L hzM 0
      rw [hsub0] at h
      change 0 ≤ z 0
      linarith [(abs_le.1 h).1]
    · rintro ⟨hz0, hzW⟩
      refine ⟨mem_closure_openCube_of_abs_le hne fun i => ?_, hzW⟩
      fin_cases i
      · change |(z - c) 0| ≤ L / 2
        rw [hsub0]; change 0 ≤ z 0 at hz0
        rw [abs_le]; constructor <;> linarith [hzW.1]
      · change |(z - c) 1| ≤ L / 2
        rw [hsubj z 1 (by decide)]; exact hzW.2.1.le
      · change |(z - c) 2| ≤ L / 2
        rw [hsubj z 2 (by decide)]; exact hzW.2.2.le
  -- equal boundary distances near `y`, in the shifted frame
  have hdistb : ∃ σ > 0, ∀ a b : V2, dist a yt < σ → dist b yt < σ →
      riemDist M (clmMetric (shiftM g L)) (emb a 0) (emb b 0) =
        riemDist M (clmMetric (shiftM gh L)) (emb a 0) (emb b 0) := by
    refine ⟨min (L / 2 - |y 1|) (L / 2 - |y 2|),
      lt_min (by linarith [hy.2 1 (by decide)]) (by linarith [hy.2 2 (by decide)]), ?_⟩
    have hface : ∀ a : V2, dist a yt < min (L / 2 - |y 1|) (L / 2 - |y 2|) →
        emb a 0 - c ∈ frontier (openCube 3 L) := by
      intro a ha
      refine openFace_subset_frontier hL 0 false ⟨?_, fun j hj => ?_⟩
      · change (emb a 0 - c) 0 = faceSign false * L / 2
        rw [hsub0, faceSign_false, emb_zero]; ring
      · rw [hsubj _ j hj]
        have hk : ∀ k : Fin 2, |a k - yt k| < min (L / 2 - |y 1|) (L / 2 - |y 2|) := fun k => by
          have h1 : ‖(a - yt) k‖ ≤ ‖a - yt‖ := PiLp.norm_apply_le (a - yt) k
          rw [← dist_eq_norm] at h1
          simp only [PiLp.sub_apply, Real.norm_eq_abs] at h1
          exact h1.trans_lt ha
        have hy1 : yt 0 = y 1 := by simp [yt, tanPart, c, shiftC]
        have hy2 : yt 1 = y 2 := by simp [yt, tanPart, c, shiftC]
        have he1 : emb a 0 1 = a 0 := by simp [emb]
        have he2 : emb a 0 2 = a 1 := by simp [emb]
        have hm1 := min_le_left (L / 2 - |y 1|) (L / 2 - |y 2|)
        have hm2 := min_le_right (L / 2 - |y 1|) (L / 2 - |y 2|)
        fin_cases j
        · exact absurd rfl hj
        · change |emb a 0 1| < L / 2
          have h := hk 0
          rw [hy1] at h
          have := abs_sub_abs_le_abs_sub (a 0) (y 1)
          rw [he1]; linarith
        · change |emb a 0 2| < L / 2
          have h := hk 1
          rw [hy2] at h
          have := abs_sub_abs_le_abs_sub (a 1) (y 2)
          rw [he2]; linarith
    intro a b ha hb
    have e1 := riemDist_shift (S := Q) (clmMetric g) c (emb a 0 - c) (emb b 0 - c)
    have e2 := riemDist_shift (S := Q) (clmMetric gh) c (emb a 0 - c) (emb b 0 - c)
    simp only [sub_add_cancel] at e1 e2
    change riemDist M (fun z => clmMetric g (z - c)) _ _ =
      riemDist M (fun z => clmMetric gh (z - c)) _ _
    rw [e1, e2]
    exact (hdist _ (hface a ha) _ (hface b hb)).symm
  -- the local isometry of the local step, in the shifted frame
  have hsc : ∀ {X : Type} (F : E3 → X) (z : E3), shiftM F L z = F (z - c) := fun _ _ => rfl
  have hanb : AnalyticAt ℝ (shiftM g L) (emb yt 0) := by
    rw [hemb]
    exact (hga y hyU).comp_of_eq (f := fun z : E3 => z - c) (by fun_prop)
      (add_sub_cancel_right y c)
  have hanbh : AnalyticAt ℝ (shiftM gh L) (emb yt 0) := by
    rw [hemb]
    exact (hgha y hyUh).comp_of_eq (f := fun z : E3 => z - c) (by fun_prop)
      (add_sub_cancel_right y c)
  obtain ⟨ΨT, VT, hVTo, hpVT, hΨTp, hΨTc, hpbT, hfixT, -, hinT⟩ :=
    exists_localIsometry_of_riemDist_eq (isCometric_shiftM hG L) (isCometric_shiftM hGh L) hRb
      (isCometric_shiftM hg L) (isCometric_shiftM hgh L) (fun x => hgG _) (fun x => hghGh _)
      (by rw [hemb]; exact hyb) hWo hpW hMW hdistb hconvb hconvbh hanb hanbh
  -- conjugated back to the cube frame
  set Ψ : E3 → E3 := fun z => ΨT (z + c) - c with hΨdef
  set V : Set E3 := {z | z + c ∈ VT} with hVdef
  have hVo : IsOpen V := hVTo.preimage (continuous_id.add continuous_const)
  have hyV : y ∈ V := by change y + c ∈ VT; rw [← hemb]; exact hpVT
  have hΨy : Ψ y = y := by
    change ΨT (y + c) - c = y; rw [← hemb, hΨTp, hemb, add_sub_cancel_right]
  have hΨ2 : ∀ z ∈ V, ContDiffAt ℝ 2 Ψ z := fun z hz => by
    have h : ContDiffAt ℝ 2 ΨT (z + c) := by exact_mod_cast hΨTc 2 (z + c) hz
    exact (h.comp z (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const
  have hfd : ∀ z, fderiv ℝ Ψ z = fderiv ℝ ΨT (z + c) := fun z => by
    rw [hΨdef, fderiv_sub_const, fderiv_comp_add_right]
  have hpb : ∀ z ∈ V, ∀ u u' : E3,
      ⟪gh z u, u'⟫ = ⟪g (Ψ z) (fderiv ℝ Ψ z u), fderiv ℝ Ψ z u'⟫ := fun z hz u u' => by
    have h := hpbT (z + c) hz u u'
    simp only [hsc, add_sub_cancel_right] at h
    rw [hfd]; exact h
  have hfix : ∀ z ∈ V, z 0 = -(L / 2) → Ψ z = z := fun z hz h0 => by
    have h := hfixT (z + c) hz (by rw [shift_apply_zero, h0]; ring)
    change ΨT (z + c) - c = z
    rw [h, add_sub_cancel_right]
  have hin : ∀ z ∈ V, -(L / 2) ≤ z 0 → -(L / 2) ≤ (Ψ z) 0 := fun z hz h0 => by
    have h := hinT (z + c) hz (by rw [shift_apply_zero]; linarith)
    change -(L / 2) ≤ (ΨT (z + c) - c) 0
    rw [hsub0]; linarith
  exact exists_isometry_of_riemDist_eq_face hG hGh hR hg hgh hgG hGg hghGh hGhgh hL hLL hRL hUo
    hUb hUs hconj hconv hNT hga hUho hUhb hUhs hconjh hconvh hNTh hgha hQU hQUh hcube hcubeh hdist
    hy hstrict hVo hyV hΨy hΨ2 hpb hfix hin

end Main

end

end MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D
