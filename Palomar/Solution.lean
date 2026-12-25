/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D
import MathlibExt.Analysis.Scattering.BoundaryRigidityExample3D

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace GlobalAnalyticBoundaryRigidity3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev E3 := Ed 3
abbrev V2 := Ed 2
abbrev Phase (d : ℕ) := Ed d × Ed d
abbrev AnisoMatR (d : ℕ) := Ed d → Matrix (Fin d) (Fin d) ℝ

structure IsCometric {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G
  symm : ∀ x u w, ⟪G x u, w⟫ = ⟪u, G x w⟫
  pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G x u⟫

def openCube (d : ℕ) (L : ℝ) : Set (Ed d) := {x | ∀ i, |x i| < L / 2}
noncomputable def faceSign (s : Bool) : ℝ := if s then 1 else -1
def openFace {d : ℕ} (L : ℝ) (i : Fin d) (s : Bool) : Set (Ed d) :=
  {x | x i = faceSign s * L / 2 ∧ ∀ j, j ≠ i → |x j| < L / 2}
noncomputable def clmToMat {d : ℕ} (L : Ed d →L[ℝ] Ed d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (L (EuclideanSpace.single j 1)) i
noncomputable def clmMetric {d : ℕ} (g : Ed d → Ed d →L[ℝ] Ed d) : AnisoMatR d := fun x => clmToMat (g x)
noncomputable def riemSpeed {d : ℕ} (g : AnisoMatR d) (x v : Ed d) : ℝ :=
  Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp))
noncomputable def riemCurveLen {d : ℕ} (g : AnisoMatR d) (γ : ℝ → Ed d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, riemSpeed g (γ t) (deriv γ t)
def AdmissibleCurve {d : ℕ} (Ω : Set (Ed d)) (p q : Ed d) (γ : ℝ → Ed d) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ ContDiff ℝ 1 γ
noncomputable def riemDist {d : ℕ} (Ω : Set (Ed d)) (g : AnisoMatR d) (p q : Ed d) : ℝ :=
  sInf ((fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω p q γ})
noncomputable def pullQuad (Φ : E3 → E3) (g : E3 → E3 →L[ℝ] E3) (x u : E3) : ℝ :=
  ⟪g (Φ x) (fderiv ℝ Φ x u), fderiv ℝ Φ x u⟫

def emb (a : V2) (x : ℝ) : E3 := WithLp.toLp 2 ![x, a 0, a 1]
def tanPart (p : E3) : V2 := WithLp.toLp 2 ![p 1, p 2]
noncomputable def e0 : E3 := EuclideanSpace.single 0 1
noncomputable def ev (i : Fin 3) : E3 := EuclideanSpace.single i 1
noncomputable def e2 (i : Fin 2) : V2 := EuclideanSpace.single i 1
noncomputable def tanIncl : V2 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (ev 1) + (EuclideanSpace.proj (1 : Fin 2)).smulRight (ev 2)
noncomputable def shiftC (L : ℝ) : E3 := EuclideanSpace.single 0 (L / 2)
noncomputable def shiftM {X : Type*} (F : E3 → X) (L : ℝ) : E3 → X := fun z => F (z - shiftC L)

noncomputable def metricHam {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : ℝ := 1 / 2 * ⟪q.2, G q.1 q.2⟫
noncomputable def momGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)))
noncomputable def posGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)))
noncomputable def hamField {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Phase d := (momGrad H q, -posGrad H q)
noncomputable def spaceBump {d : ℕ} {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ed d) := ⟨R, R + 1, hR, by linarith⟩
noncomputable def hamBump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
noncomputable def hamCutoffField {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * hamBump (H q)) • hamField H q
noncomputable def hamFlowEps {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) : Phase d :=
  Classical.epsilon (fun γ : ℝ → Phase d => γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField H hR (γ s)) s) t
def inflowSetH {d : ℕ} (H : Phase d → ℝ) (L a b : ℝ) : Set (Phase d) :=
  {q | (∃ i : Fin d, ∃ s : Bool, q.1 ∈ openFace L i s ∧ faceSign s * momGrad H q i < 0) ∧ H q ∈ Icc a b}
noncomputable def metricNorm {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (p ξ : Ed d) : ℝ := Real.sqrt ⟪ξ, G p ξ⟫
noncomputable def metricDir {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (p ξ : Ed d) : Ed d := (metricNorm G p ξ)⁻¹ • ξ
noncomputable def metricExpEps {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R) (p ξ : Ed d) : Ed d :=
  (hamFlowEps (metricHam G) hR (metricNorm G p ξ) (p, metricDir G p ξ)).1
def metricPolarDomainEps {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R) (p : Ed d) (U : Set (Ed d)) : Set (Ed d) :=
  {ξ | ξ ≠ 0 ∧ ∀ s ∈ Ioc (0 : ℝ) 1, metricExpEps G hR p (s • ξ) ∈ U}
def MetricNoConjugatePointsOn {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R) (U : Set (Ed d)) : Prop :=
  ∀ p ∈ U, ∀ ξ ∈ metricPolarDomainEps G hR p U, Function.Surjective (fderiv ℝ (metricExpEps G hR p) ξ)
def IsMetricPolarConvexOn {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R) (U : Set (Ed d)) : Prop :=
  ∀ p ∈ U, ∀ ξ : Ed d, ξ ≠ 0 → (∀ s ∈ Ioc (0 : ℝ) 1, metricExpEps G hR p (s • ξ) ∈ closure U) →
    metricExpEps G hR p ξ ∈ U → ∀ s ∈ Ioc (0 : ℝ) 1, metricExpEps G hR p (s • ξ) ∈ U
def IsMetricNonTrappingOn {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R) (U : Set (Ed d)) (T : ℝ) : Prop :=
  ∀ p ∈ U, ∀ θ : Ed d, metricHam G (p, θ) = 1 / 2 → ∃ t ∈ Ioc (0 : ℝ) T, (hamFlowEps (metricHam G) hR t (p, θ)).1 ∉ U
def IsMetricCubeConvex {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R) (L : ℝ) : Prop :=
  (∀ y θ : Ed d, metricHam G (y, θ) = 1 / 2 → ∀ T : ℝ, 0 ≤ T →
    (∀ t ∈ Icc 0 T, ‖(hamFlowEps (metricHam G) hR t (y, θ)).1‖ ≤ R) →
    y ∈ closure (openCube d L) → (hamFlowEps (metricHam G) hR T (y, θ)).1 ∈ closure (openCube d L) →
    ∀ t ∈ Icc 0 T, (hamFlowEps (metricHam G) hR t (y, θ)).1 ∈ closure (openCube d L)) ∧
  (∀ q ∈ inflowSetH (metricHam G) L (1 / 2) (1 / 2), ∀ T : ℝ,
    (∀ t ∈ Icc 0 T, ‖(hamFlowEps (metricHam G) hR t q).1‖ ≤ R) →
    (hamFlowEps (metricHam G) hR T q).1 ∈ closure (openCube d L) →
    ∀ t ∈ Ioo 0 T, (hamFlowEps (metricHam G) hR t q).1 ∈ openCube d L)

noncomputable def gaugeBase (c : ℝ) (x : E3) : E3 := x - (x 0 - c) • e0
noncomputable def bncNorm (G : E3 → E3 →L[ℝ] E3) (z : E3) : ℝ := (Real.sqrt ⟪e0, G z e0⟫)⁻¹
noncomputable def bncDatum (G : E3 → E3 →L[ℝ] E3) (x : E3) : Phase 3 := (gaugeBase 0 x, bncNorm G (gaugeBase 0 x) • e0)
noncomputable def bncMapEps (G : E3 → E3 →L[ℝ] E3) {R : ℝ} (hR : 0 < R) (x : E3) : E3 :=
  (hamFlowEps (metricHam G) hR (x 0) (bncDatum G x)).1
noncomputable def pbEps (G : E3 → E3 →L[ℝ] E3) {R : ℝ} (hR : 0 < R) (g : E3 → E3 →L[ℝ] E3) (x u v : E3) : ℝ :=
  ⟪g (bncMapEps G hR x) (fderiv ℝ (bncMapEps G hR) x u), fderiv ℝ (bncMapEps G hR) x v⟫
noncomputable def chartEntEps (G : E3 → E3 →L[ℝ] E3) {R : ℝ} (hR : 0 < R) (g : E3 → E3 →L[ℝ] E3) (a : V2) (t : ℝ) (i j : Fin 2) : ℝ :=
  pbEps G hR g (emb a t) (tanIncl (e2 j)) (tanIncl (e2 i))
noncomputable def chartTanEps (G : E3 → E3 →L[ℝ] E3) {R : ℝ} (hR : 0 < R) (g : E3 → E3 →L[ℝ] E3) (a : V2) (t : ℝ) : V2 →L[ℝ] V2 :=
  ∑ i : Fin 2, ∑ j : Fin 2, chartEntEps G hR g a t i j • (EuclideanSpace.proj j).smulRight (e2 i)
def unc2 {W : Type*} (H : V2 → ℝ → W) (p : V2 × ℝ) : W := H p.1 p.2
noncomputable def dNor (H : V2 → ℝ → (V2 →L[ℝ] V2)) (a : V2) (x : ℝ) : V2 →L[ℝ] V2 :=
  fderiv ℝ (unc2 H) (a, x) (0, 1)

section Bridge

private lemma toExtCometric {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) :
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G := ⟨hG.smooth, hG.symm, hG.pos⟩

private lemma fromExtCometric {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G) :
    IsCometric G := ⟨hG.smooth, hG.symm, hG.pos⟩

private lemma hamFlowEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) :
    hamFlowEps (metricHam G) hR t q =
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow hG hR t q := by
  set hH := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiff_metricHam hG.smooth
  set hc := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCoerciveOn_metricHam hG R
  have hex : ∃ γ : ℝ → Phase d, γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField (metricHam G) hR (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow hH hR hc s q,
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_zero hH hR hc q,
      fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_hasDerivAt hH hR hc q s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_unique hH hR hc hspec.1 hspec.2 t

private lemma metricExpEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) (p : Ed d) :
    metricExpEps G hR p = MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricExp hG hR p := by
  funext ξ; exact congrArg Prod.fst (hamFlowEps_eq hG hR (metricNorm G p ξ) (p, metricDir G p ξ))

private lemma metricPolarDomainEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) (p : Ed d) (U : Set (Ed d)) :
    metricPolarDomainEps G hR p U =
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricPolarDomain hG hR p U := by
  ext ξ
  simp only [metricPolarDomainEps, MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricPolarDomain,
    metricExpEps_eq hG hR p]

private lemma bncMapEps_eq {G : E3 → E3 →L[ℝ] E3}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G) {R : ℝ} (hR : 0 < R) :
    bncMapEps G hR = MathlibExt.Analysis.Scattering.BncCoordinates3D.bncMap hG hR := by
  funext x; exact congrArg Prod.fst (hamFlowEps_eq hG hR (x 0) (bncDatum G x))

private lemma pbEps_eq {G : E3 → E3 →L[ℝ] E3}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G) {R : ℝ} (hR : 0 < R)
    (g : E3 → E3 →L[ℝ] E3) :
    pbEps G hR g = MathlibExt.Analysis.Scattering.BncChartMetric3D.pb hG hR g := by
  funext x u v
  simp only [pbEps, MathlibExt.Analysis.Scattering.BncChartMetric3D.pb, bncMapEps_eq hG hR]

private lemma chartTanEps_eq {G : E3 → E3 →L[ℝ] E3}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G) {R : ℝ} (hR : 0 < R)
    (g : E3 → E3 →L[ℝ] E3) :
    chartTanEps G hR g = MathlibExt.Analysis.Scattering.BncChartMetric3D.chartTan hG hR g := by
  funext a t
  simp only [chartTanEps, MathlibExt.Analysis.Scattering.BncChartMetric3D.chartTan,
    chartEntEps, MathlibExt.Analysis.Scattering.BncChartMetric3D.chartEnt, pbEps_eq hG hR g]
  rfl

private lemma toExtNoConj {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) {U : Set (Ed d)} (h : MetricNoConjugatePointsOn G hR U) :
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.MetricNoConjugatePointsOn hG hR U := by
  intro p hp ξ hξ
  have h1 := h p hp ξ (by rwa [metricPolarDomainEps_eq hG hR p U])
  rwa [metricExpEps_eq hG hR p] at h1

private lemma toExtPolarConvex {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) {U : Set (Ed d)} (h : IsMetricPolarConvexOn G hR U) :
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsMetricPolarConvexOn hG hR U := by
  intro p hp ξ hξ hcl hmem s hs
  have h1 := h p hp ξ hξ (by simpa only [metricExpEps_eq hG hR p] using hcl)
    (by simpa only [metricExpEps_eq hG hR p] using hmem) s hs
  rwa [metricExpEps_eq hG hR p] at h1

private lemma toExtNonTrapping {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R T : ℝ} (hR : 0 < R) {U : Set (Ed d)} (h : IsMetricNonTrappingOn G hR U T) :
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsMetricNonTrappingOn hG hR U T := by
  intro p hp θ hθ
  obtain ⟨t, ht, hout⟩ := h p hp θ hθ
  exact ⟨t, ht, by rwa [← hamFlowEps_eq hG hR t (p, θ)]⟩

private lemma toExtCubeConvex {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R L : ℝ} (hR : 0 < R) (h : IsMetricCubeConvex G hR L) :
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsMetricCubeConvex hG hR L := by
  refine ⟨fun y θ hθ T hT hball hy hTmem t ht => ?_, fun q hq T hball hTmem t ht => ?_⟩
  · have h1 := h.1 y θ hθ T hT (fun s hs => by rw [hamFlowEps_eq hG hR s]; exact hball s hs) hy
      (by rw [hamFlowEps_eq hG hR T]; exact hTmem) t ht
    rwa [hamFlowEps_eq hG hR t] at h1
  · have h1 := h.2 q hq T (fun s hs => by rw [hamFlowEps_eq hG hR s]; exact hball s hs)
      (by rw [hamFlowEps_eq hG hR T]; exact hTmem) t ht
    rwa [hamFlowEps_eq hG hR t] at h1

end Bridge

theorem global_analytic_boundary_rigidity_cube_3d
    {G Gh g gh : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (hGh : IsCometric Gh)
    (hg : IsCometric g) (hgh : IsCometric gh)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3)
    (hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ E3)
    (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ E3)
    (hGhgh : ∀ x, (Gh x).comp (gh x) = ContinuousLinearMap.id ℝ E3)
    {R L L' : ℝ} (hR : 0 < R) (hL : 0 < L) (hLL : L < L') (hRL : Real.sqrt 3 * L / 2 ≤ R)
    {U : Set E3} {T : ℝ} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R) (hUs : IsSimplyConnected U)
    (hconj : MetricNoConjugatePointsOn G hR U) (hconv : IsMetricPolarConvexOn G hR U)
    (hNT : IsMetricNonTrappingOn G hR U T) (hga : AnalyticOnNhd ℝ g U)
    {Uh : Set E3} {Th : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R)
    (hUhs : IsSimplyConnected Uh) (hconjh : MetricNoConjugatePointsOn Gh hR Uh)
    (hconvh : IsMetricPolarConvexOn Gh hR Uh) (hNTh : IsMetricNonTrappingOn Gh hR Uh Th)
    (hgha : AnalyticOnNhd ℝ gh Uh)
    (hQU : closure (openCube 3 L') ⊆ U) (hQUh : closure (openCube 3 L') ⊆ Uh)
    (hcube : IsMetricCubeConvex G hR L) (hcubeh : IsMetricCubeConvex Gh hR L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (clmMetric gh) p p' =
        riemDist (closure (openCube 3 L)) (clmMetric g) p p')
    {y : E3} (hy : y ∈ openFace L 0 false)
    (hstrict : ∀ θ, metricHam Gh (y, θ) = 1 / 2 → (Gh y θ) 0 = 0 → ∀ T > 0,
      ¬ ∀ t ∈ Icc 0 T, (hamFlowEps (metricHam Gh) hR t (y, θ)).1 ∈ closure (openCube 3 L))
    {Rb : ℝ} (hRb : 0 < Rb) (hyb : ‖y + shiftC L‖ < Rb)
    (hconvb : ∃ κ > 0, ∀ a : V2, dist a (tanPart (y + shiftC L)) < κ → ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTanEps (shiftM G L) hRb (shiftM g L)) a 0 w, w⟫ < 0)
    (hconvbh : ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTanEps (shiftM Gh L) hRb (shiftM gh L)) (tanPart (y + shiftC L)) 0 w, w⟫ < 0) :
    ∃ Φ : E3 → E3, BijOn Φ (closure (openCube 3 L)) (closure (openCube 3 L)) ∧
      (∀ z ∈ frontier (openCube 3 L), Φ z = z) ∧ BijOn Φ (openCube 3 L) (openCube 3 L) ∧
      ∃ O, IsOpen O ∧ closure (openCube 3 L) ⊆ O ∧
        ∀ x ∈ O, ∀ u : E3, ⟪gh x u, u⟫ = pullQuad Φ g x u := by
  let hG' := toExtCometric hG
  let hGh' := toExtCometric hGh
  have hGsh := MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.isCometric_shiftM hG' L
  have hGhsh := MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.isCometric_shiftM hGh' L
  have hstrict' : ∀ θ, metricHam Gh (y, θ) = 1 / 2 → (Gh y θ) 0 = 0 → ∀ T > 0,
      ¬ ∀ t ∈ Icc 0 T,
        (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow hGh' hR t (y, θ)).1 ∈
          closure (openCube 3 L) := fun θ hθ h0 T hT hall =>
    hstrict θ hθ h0 T hT fun t ht => by rw [hamFlowEps_eq hGh' hR t]; exact hall t ht
  have hconvb' : ∃ κ > 0, ∀ a : V2, dist a (tanPart (y + shiftC L)) < κ → ∀ w : V2, w ≠ 0 →
      ⟪MathlibExt.Analysis.ODE.BncGeodesicField.dNor
        (MathlibExt.Analysis.Scattering.BncChartMetric3D.chartTan hGsh hRb
          (MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.shiftM g L)) a 0 w, w⟫ < 0 := by
    obtain ⟨κ, hκ, hcb⟩ := hconvb
    refine ⟨κ, hκ, fun a ha w hw => ?_⟩
    have h1 := hcb a ha w hw
    have hct : chartTanEps (shiftM G L) hRb (shiftM g L) =
        MathlibExt.Analysis.Scattering.BncChartMetric3D.chartTan hGsh hRb
          (MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.shiftM g L) :=
      chartTanEps_eq hGsh hRb (MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.shiftM g L)
    rwa [hct] at h1
  have hconvbh' : ∀ w : V2, w ≠ 0 →
      ⟪MathlibExt.Analysis.ODE.BncGeodesicField.dNor
        (MathlibExt.Analysis.Scattering.BncChartMetric3D.chartTan hGhsh hRb
          (MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.shiftM gh L))
        (tanPart (y + shiftC L)) 0 w, w⟫ < 0 := fun w hw => by
    have h1 := hconvbh w hw
    have hct : chartTanEps (shiftM Gh L) hRb (shiftM gh L) =
        MathlibExt.Analysis.Scattering.BncChartMetric3D.chartTan hGhsh hRb
          (MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.shiftM gh L) :=
      chartTanEps_eq hGhsh hRb (MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.shiftM gh L)
    rwa [hct] at h1
  exact MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.exists_isometry_of_riemDist_eq
    hG' hGh' hR (toExtCometric hg) (toExtCometric hgh) hgG hGg hghGh hGhgh hL hLL hRL
    hUo hUb hUs (toExtNoConj hG' hR hconj) (toExtPolarConvex hG' hR hconv) (toExtNonTrapping hG' hR hNT) hga
    hUho hUhb hUhs (toExtNoConj hGh' hR hconjh) (toExtPolarConvex hGh' hR hconvh) (toExtNonTrapping hGh' hR hNTh) hgha
    hQU hQUh (toExtCubeConvex hG' hR hcube) (toExtCubeConvex hGh' hR hcubeh)
    hdist hy hstrict' hRb hyb hconvb' hconvbh'

theorem global_analytic_boundary_rigidity_nontrivial_instance :
    ∃ L > 0, ∃ g gh : E3 → E3 →L[ℝ] E3,
      IsCometric g ∧ IsCometric gh ∧
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) (clmMetric gh) p p' =
          riemDist (closure (openCube 3 L)) (clmMetric g) p p') ∧
      (∃ x ∈ closure (openCube 3 L), gh x ≠ g x) ∧
      ∃ Φ : E3 → E3, BijOn Φ (closure (openCube 3 L)) (closure (openCube 3 L)) ∧
        (∀ z ∈ frontier (openCube 3 L), Φ z = z) ∧ BijOn Φ (openCube 3 L) (openCube 3 L) ∧
        ∃ O, IsOpen O ∧ closure (openCube 3 L) ⊆ O ∧
          ∀ x ∈ O, ∀ u : E3, ⟪gh x u, u⟫ = pullQuad Φ g x u := by
  obtain ⟨L, hL, hdist, hne, hΦ⟩ :=
    MathlibExt.Analysis.Scattering.BoundaryRigidityExample3D.exists_nontrivial_instance
  have hg := MathlibExt.Analysis.Scattering.WarpedCube3D.isCometric_kg
    MathlibExt.Analysis.Scattering.WarpedCube3D.contDiff_k0'
    MathlibExt.Analysis.Scattering.WarpedCube3D.k0_pos
  have hsh := MathlibExt.Analysis.Scattering.CubeShear3D.contDiff_shear L (L / 4)
  have hbi : ∀ x, Function.Injective (fderiv ℝ (MathlibExt.Analysis.Scattering.CubeShear3D.shear L (L / 4)) x) :=
    MathlibExt.Analysis.Scattering.CubeShear3D.injective_fderiv_shear hL (by positivity)
      (by have := Real.pi_lt_four; nlinarith)
  have hgh := MathlibExt.Analysis.Scattering.PullbackCube3D.isCometric_pbMetric hg hsh hbi
  exact ⟨L, hL,
    MathlibExt.Analysis.Scattering.WarpedCube3D.kg MathlibExt.Analysis.Scattering.WarpedCube3D.k0,
    MathlibExt.Analysis.Scattering.PullbackCube3D.pbMetric
      (MathlibExt.Analysis.Scattering.WarpedCube3D.kg MathlibExt.Analysis.Scattering.WarpedCube3D.k0)
      (MathlibExt.Analysis.Scattering.CubeShear3D.shear L (L / 4)),
    fromExtCometric hg, fromExtCometric hgh, hdist, hne, hΦ⟩

end GlobalAnalyticBoundaryRigidity3DChallenge
end
