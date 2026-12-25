/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncChartChords3D
public import MathlibExt.Analysis.ODE.AnalyticFlow
public import MathlibExt.Analysis.ODE.AnalyticFlowGlobal
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Analytic metrics are analytic in boundary normal coordinates (BR2-global, rung 1)

The analytic local rigidity theorem `pb_eq_near_of_analytic_of_riemDist_eq'`
(`BncChartChords3D`) assumes that the tangential block `chartTan` of each metric in its own
boundary normal coordinates is real analytic at `(y, 0)`. Here that hypothesis is derived from
real analyticity of the metric itself:

* `analyticAt_hamCutoffField`: the (cut-off) geodesic Hamiltonian field is analytic wherever
  the cometric `G` is, inside the ball and on the energy band;
* `analyticAt_metricFlow`: the geodesic flow is analytic in `(t, q)` at `t = 0`
  (`AnalyticFlow.analyticAt_flow`, via the analytic inverse function theorem);
* `analyticAt_metricFlow_of_trajectory`: the same at every time `T`, along a trajectory that stays
  in the ball over analytic points (`AnalyticFlowGlobal.analyticAt_flow_of_trajectory`);
* `analyticAt_bncMap`: the boundary normal chart `ψ` is analytic at a boundary point;
* `analyticAt_unc2_chartTan`: the tangential block of `ψ^*g` is analytic at `(y, 0)` if `G` and
  `g` are analytic at the boundary point `(0, y)`;
* `pb_eq_near_of_analyticMetric_of_riemDist_eq`: the local rigidity theorem with the hypotheses
  `hHa`, `hHha` replaced by analyticity of the metrics (and their inverses) at the boundary point;
* `pb_eq_near_of_analyticMetrics_of_riemDist_eq`: the same with only `g`, `ĝ` assumed analytic
  (the cometrics are `Ring.inverse ∘ g`, `analyticAt_of_comp_eq_id`).

Known result (Lassas–Sharafutdinov–Uhlmann 2003); a machine check, nothing new.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BncAnalytic3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
  MathlibExt.Analysis.Scattering.BncCoordinates3D
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.BncChartMetric3D
  MathlibExt.Analysis.ODE.BncGeodesicField
  MathlibExt.Analysis.Scattering.BncMetricFlow3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D

noncomputable section

local notation "E3" => Ed 3
local notation "P3" => Phase 3

/-! ## Analytic calculus helpers -/

section Helpers

variable {X A B C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C]
  [NormedSpace ℝ C]

/-- A bounded bilinear map of two analytic functions is analytic. -/
lemma analyticAt_bilin (L : A →L[ℝ] B →L[ℝ] C) {f : X → A} {g : X → B} {x : X}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun z => L (f z) (g z)) x :=
  (L.analyticAt_bilinear (f x, g x)).comp_of_eq (hf.prod hg) rfl

/-- Application of an analytic operator field to an analytic vector field. -/
lemma analyticAt_apply {f : X → A →L[ℝ] B} {g : X → A} {x : X} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun z => f z (g z)) x :=
  analyticAt_bilin (ContinuousLinearMap.id ℝ (A →L[ℝ] B)) hf hg

/-- A continuous linear map of an analytic function. -/
lemma analyticAt_clm (L : A →L[ℝ] B) {f : X → A} {x : X} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun z => L (f z)) x :=
  (L.analyticAt (f x)).comp_of_eq hf rfl

end Helpers

/-! ## The geodesic Hamiltonian field -/

variable {G : E3 → E3 →L[ℝ] E3}

lemma analyticAt_metricHam {q : P3} (hGa : AnalyticAt ℝ G q.1) :
    AnalyticAt ℝ (metricHam G) q := by
  have hG1 : AnalyticAt ℝ (fun q : P3 => G q.1) q := hGa.comp_of_eq analyticAt_fst rfl
  have happ : AnalyticAt ℝ (fun q : P3 => G q.1 q.2) q := analyticAt_apply hG1 analyticAt_snd
  have hin : AnalyticAt ℝ (fun q : P3 => innerSL ℝ q.2 (G q.1 q.2)) q :=
    analyticAt_bilin (innerSL ℝ) analyticAt_snd happ
  have h := (analyticAt_const (v := (1 / 2 : ℝ))).mul hin
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp [metricHam, innerSL_apply_apply]

/-- `L ↦ (toDual)⁻¹ (L ∘ ι)` for a fixed linear `ι`, as a continuous linear map. -/
def gradCLM (ι : E3 →L[ℝ] P3) : (P3 →L[ℝ] ℝ) →L[ℝ] E3 :=
  (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ E3 P3 ℝ).flip ι)

lemma momGrad_eq (H : P3 → ℝ) (q : P3) :
    momGrad H q = gradCLM (ContinuousLinearMap.inr ℝ E3 E3) (fderiv ℝ H q) := by
  simp [momGrad, gradCLM]

lemma posGrad_eq (H : P3 → ℝ) (q : P3) :
    posGrad H q = gradCLM (ContinuousLinearMap.inl ℝ E3 E3) (fderiv ℝ H q) := by
  simp [posGrad, gradCLM]

lemma analyticAt_hamField {H : P3 → ℝ} {q : P3} (hH : AnalyticAt ℝ H q) :
    AnalyticAt ℝ (hamField H) q := by
  have hD : AnalyticAt ℝ (fderiv ℝ H) q := hH.fderiv
  have h1 : AnalyticAt ℝ (fun z => momGrad H z) q := by
    simp_rw [momGrad_eq]; exact analyticAt_clm _ hD
  have h2 : AnalyticAt ℝ (fun z => -posGrad H z) q := by
    simp_rw [posGrad_eq]; exact (analyticAt_clm _ hD).neg
  exact h1.prod h2

variable (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG in
/-- **The cut-off geodesic field is analytic** inside the ball and on the energy band, wherever
the cometric is analytic. -/
theorem analyticAt_hamCutoffField {q : P3} (hGa : AnalyticAt ℝ G q.1) (hq : ‖q.1‖ < R)
    (hH : metricHam G q ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    AnalyticAt ℝ (hamCutoffField (metricHam G) hR) q := by
  have hcont : Continuous (metricHam G) := (contDiff_metricHam hG.smooth).continuous
  have hopen : IsOpen ({z : P3 | ‖z.1‖ < R} ∩ metricHam G ⁻¹' Ioo (3 / 8 : ℝ) (5 / 8)) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_Ioo.preimage hcont)
  have hev : hamField (metricHam G) =ᶠ[𝓝 q] hamCutoffField (metricHam G) hR := by
    filter_upwards [hopen.mem_nhds ⟨hq, hH⟩] with z hz
    exact (hamCutoffField_eq_field _ hR hz.1.le (Ioo_subset_Icc_self hz.2)).symm
  exact (analyticAt_hamField (analyticAt_metricHam hGa)).congr hev

/-- The cut-off geodesic field as a continuous map. -/
def cutoffFieldC : C(P3, P3) :=
  ⟨hamCutoffField (metricHam G) hR,
    (contDiff_hamCutoffField (contDiff_metricHam hG.smooth) hR).continuous⟩

/-- **The geodesic flow is analytic at `t = 0`** in `(t, q)`, at every phase point inside the
ball, on the energy band, over which the cometric is analytic. -/
theorem analyticAt_metricFlow {q₀ : P3} (hGa : AnalyticAt ℝ G q₀.1) (hq : ‖q₀.1‖ < R)
    (hH : metricHam G q₀ ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    AnalyticAt ℝ (fun p : ℝ × P3 => metricFlow hG hR p.1 p.2) (0, q₀) := by
  refine MathlibExt.Analysis.ODE.AnalyticFlow.analyticAt_flow (cutoffFieldC hG hR)
    (analyticAt_hamCutoffField hG hR hGa hq hH) (fun t q => metricFlow hG hR t q) ?_
    (metricFlow_zero hG hR) ?_
  · exact (metricFlow_contDiff hG hR 0).continuous.comp continuous_swap
  · intro t q
    exact hamFlow_hasDerivAt (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) q t

/-- **The geodesic flow is analytic at every time `T`** in `(t, q)` at `(T, q₀)`, if `q₀` is on the
energy band and the trajectory `τ ↦ φ_τ q₀`, `τ` between `0` and `T`, stays in the ball over
points where the cometric is analytic (rung 2, via `AnalyticFlowGlobal`). -/
theorem analyticAt_metricFlow_of_trajectory {q₀ : P3} {T : ℝ}
    (hGa : ∀ τ ∈ uIcc 0 T, AnalyticAt ℝ G (metricFlow hG hR τ q₀).1)
    (hq : ∀ τ ∈ uIcc 0 T, ‖(metricFlow hG hR τ q₀).1‖ < R)
    (hH : metricHam G q₀ ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    AnalyticAt ℝ (fun p : ℝ × P3 => metricFlow hG hR p.1 p.2) (T, q₀) := by
  refine MathlibExt.Analysis.ODE.AnalyticFlowGlobal.analyticAt_flow_of_trajectory
    ((metricFlow_contDiff hG hR 0).continuous.comp continuous_swap) (metricFlow_zero hG hR)
    (metricFlow_add hG hR)
    (U := {q : P3 | AnalyticAt ℝ G q.1 ∧ ‖q.1‖ < R ∧ metricHam G q ∈ Ioo (3 / 8 : ℝ) (5 / 8)})
    (fun q hq => analyticAt_metricFlow hG hR hq.1 hq.2.1 hq.2.2) (fun τ hτ => ?_)
  exact ⟨hGa τ hτ, hq τ hτ, by rw [metricFlow_ham]; exact hH⟩

/-! ## The boundary normal chart -/

lemma analyticAt_coord0 (x₀ : E3) : AnalyticAt ℝ (fun x : E3 => x 0) x₀ := by
  have h := ContinuousLinearMap.analyticAt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x₀
  exact h.congr (Eventually.of_forall fun x => by simp)

lemma analyticAt_gaugeBase (x₀ : E3) : AnalyticAt ℝ (gaugeBase 0) x₀ := by
  have h : AnalyticAt ℝ (fun x : E3 => x - (x 0 - 0) • e0) x₀ :=
    analyticAt_id.sub (((analyticAt_coord0 x₀).sub analyticAt_const).smul analyticAt_const)
  exact h

include hG in
lemma bncNorm_eq_exp (z : E3) :
    bncNorm G z = Real.exp (-(Real.log ⟪e0, G z e0⟫ * (1 / 2))) := by
  have hp := inner_e0_pos hG z
  rw [bncNorm, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, Real.exp_neg]

include hG in
lemma analyticAt_bncNorm {z₀ : E3} (hGa : AnalyticAt ℝ G z₀) :
    AnalyticAt ℝ (bncNorm G) z₀ := by
  have ha : AnalyticAt ℝ (fun z : E3 => ⟪e0, G z e0⟫) z₀ := by
    have h1 : AnalyticAt ℝ (fun z : E3 => G z e0) z₀ := analyticAt_apply hGa analyticAt_const
    have h2 := analyticAt_bilin (innerSL ℝ) (analyticAt_const (v := (e0 : E3))) h1
    exact h2.congr (Eventually.of_forall fun z => innerSL_apply_apply ℝ _ _)
  have hl := ((analyticAt_log (inner_e0_pos hG z₀)).comp_of_eq ha rfl).mul
    (analyticAt_const (v := (1 / 2 : ℝ)))
  have he := analyticAt_rexp.comp_of_eq hl.neg rfl
  exact he.congr (Eventually.of_forall fun z => (bncNorm_eq_exp hG z).symm)

include hG in
lemma analyticAt_bncDatum {x₀ : E3} (hGa : AnalyticAt ℝ G (gaugeBase 0 x₀)) :
    AnalyticAt ℝ (bncDatum G) x₀ := by
  have hb := analyticAt_gaugeBase x₀
  have hn : AnalyticAt ℝ (fun x => bncNorm G (gaugeBase 0 x)) x₀ :=
    (analyticAt_bncNorm hG hGa).comp_of_eq hb rfl
  exact hb.prod (hn.smul analyticAt_const)

/-- **The boundary normal chart is analytic at a boundary point** where the cometric is
analytic. -/
theorem analyticAt_bncMap {x₀ : E3} (hx₀ : x₀ 0 = 0) (hR' : ‖x₀‖ < R)
    (hGa : AnalyticAt ℝ G x₀) : AnalyticAt ℝ (bncMap hG hR) x₀ := by
  have hgb : gaugeBase 0 x₀ = x₀ := gaugeBase_zero_of x₀ hx₀
  set q₀ := bncDatum G x₀
  have hq1 : q₀.1 = x₀ := hgb
  have hflow := analyticAt_metricFlow hG hR (q₀ := q₀) (by rw [hq1]; exact hGa)
    (by rw [hq1]; exact hR') (by rw [metricHam_bncDatum hG]; norm_num)
  have hk : AnalyticAt ℝ (fun x : E3 => ((x 0, bncDatum G x) : ℝ × P3)) x₀ :=
    (analyticAt_coord0 x₀).prod (analyticAt_bncDatum hG (by rw [hgb]; exact hGa))
  have hk0 : ((x₀ 0, bncDatum G x₀) : ℝ × P3) = (0, q₀) := by rw [hx₀]
  have hc := hflow.comp_of_eq hk hk0
  exact analyticAt_fst.comp_of_eq hc rfl

/-- **The tangential block of `ψ^*g` is analytic at `(y, 0)`** when the cometric `G` and the
metric `g` are analytic at the boundary point `(0, y)`. -/
theorem analyticAt_unc2_chartTan {g : E3 → E3 →L[ℝ] E3} {y : V2} (hy : ‖emb y 0‖ < R)
    (hGa : AnalyticAt ℝ G (emb y 0)) (hga : AnalyticAt ℝ g (emb y 0)) :
    AnalyticAt ℝ (unc2 (chartTan hG hR g)) (y, 0) := by
  have hx0 : (emb y 0) 0 = 0 := by simp [emb]
  have hψ := analyticAt_bncMap hG hR hx0 hy hGa
  have hψb : bncMap hG hR (emb y 0) = emb y 0 := bncMap_boundary hG hR _ hx0
  have he : AnalyticAt ℝ (fun z : V2 × ℝ => emb z.1 z.2) (y, 0) := by
    simp_rw [BncChartMetric3D.emb_eq]
    exact (analyticAt_clm tanIncl analyticAt_fst).add (analyticAt_snd.smul analyticAt_const)
  have hD : AnalyticAt ℝ (fun z : V2 × ℝ => fderiv ℝ (bncMap hG hR) (emb z.1 z.2)) (y, 0) :=
    hψ.fderiv.comp_of_eq he rfl
  have hgψ : AnalyticAt ℝ (fun z : V2 × ℝ => g (bncMap hG hR (emb z.1 z.2))) (y, 0) :=
    hga.comp_of_eq (hψ.comp_of_eq he rfl) hψb
  have hent : ∀ i j : Fin 2,
      AnalyticAt ℝ (fun z : V2 × ℝ => chartEnt hG hR g z.1 z.2 i j) (y, 0) := by
    intro i j
    have hu : AnalyticAt ℝ (fun z : V2 × ℝ =>
        fderiv ℝ (bncMap hG hR) (emb z.1 z.2) (tanIncl (e2 j))) (y, 0) :=
      analyticAt_apply hD analyticAt_const
    have hv : AnalyticAt ℝ (fun z : V2 × ℝ =>
        fderiv ℝ (bncMap hG hR) (emb z.1 z.2) (tanIncl (e2 i))) (y, 0) :=
      analyticAt_apply hD analyticAt_const
    have h := analyticAt_bilin (innerSL ℝ) (analyticAt_apply hgψ hu) hv
    refine h.congr (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [innerSL_apply_apply]; rfl
  have hsum : AnalyticAt ℝ (fun z : V2 × ℝ => ∑ i : Fin 2, ∑ j : Fin 2,
      chartEnt hG hR g z.1 z.2 i j • (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (e2 i)) (y, 0) := by
    have hterm : ∀ i j : Fin 2, AnalyticAt ℝ (fun z : V2 × ℝ => chartEnt hG hR g z.1 z.2 i j •
        (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (e2 i)) (y, 0) := fun i j =>
      (hent i j).smul analyticAt_const
    simp only [Fin.sum_univ_two]
    exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
  exact hsum.congr (Eventually.of_forall fun z => by simp [unc2, chartTan])

/-! ## Local rigidity for analytic metrics -/

/-- **Analytic local boundary rigidity, analyticity on the metrics.** The theorem
`pb_eq_near_of_analytic_of_riemDist_eq'` with its hypotheses "the tangential blocks are analytic
in boundary normal coordinates" replaced by "the cometrics `G`, `Ĝ` and the metrics `g`, `ĝ` are
real analytic at the boundary point `(0, y)`". Known result (Lassas–Sharafutdinov–Uhlmann 2003). -/
theorem pb_eq_near_of_analyticMetric_of_riemDist_eq {G Gh : Ed 3 → Ed 3 →L[ℝ] Ed 3}
    (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ} (hR : 0 < R)
    {g gh : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hg : IsCometric g) (hgh : IsCometric gh)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3))
    (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ (Ed 3)) {y : V2}
    (hy : ‖emb y 0‖ < R) {M V : Set (Ed 3)} (hV : IsOpen V) (hpV : emb y 0 ∈ V)
    (hMV : M ∩ V = {x | 0 ≤ x 0} ∩ V)
    (hdist : ∃ σ > 0, ∀ a b : V2, dist a y < σ → dist b y < σ →
      riemDist M (clmMetric g) (emb a 0) (emb b 0) = riemDist M (clmMetric gh) (emb a 0) (emb b 0))
    (hconv : ∃ κ > 0, ∀ a : V2, dist a y < κ → ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTan hG hR g) a 0 w, w⟫ < 0)
    (hconvh : ∀ w : V2, w ≠ 0 → ⟪dNor (chartTan hGh hR gh) y 0 w, w⟫ < 0)
    (hGa : AnalyticAt ℝ G (emb y 0)) (hga : AnalyticAt ℝ g (emb y 0))
    (hGha : AnalyticAt ℝ Gh (emb y 0)) (hgha : AnalyticAt ℝ gh (emb y 0)) :
    ∃ r > 0, ∀ a : V2, ∀ t : ℝ, dist a y < r → |t| < r → ∀ u : Ed 3,
      pb hGh hR gh (emb a t) u u = pb hG hR g (emb a t) u u :=
  pb_eq_near_of_analytic_of_riemDist_eq' hG hGh hR hg hgh hgG hghGh hy hV hpV hMV hdist hconv
    hconvh (analyticAt_unc2_chartTan hG hR hy hGa hga)
    (analyticAt_unc2_chartTan hGh hR hy hGha hgha)

/-! ## The cometric is analytic where the metric is (rung 1d) -/

/-- In finite dimension a one-sided inverse `b` of `a` (`a ∘ b = id`) is `Ring.inverse a`, and
`a` is a unit. -/
theorem eq_inverse_of_comp_eq_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : E →L[ℝ] E} (h : a.comp b = ContinuousLinearMap.id ℝ E) :
    b = Ring.inverse a ∧ IsUnit a := by
  have h1 : a * b = 1 := h
  have hl : (a : E →ₗ[ℝ] E) ∘ₗ (b : E →ₗ[ℝ] E) = LinearMap.id :=
    LinearMap.ext fun v => by simpa using congrArg (fun f : E →L[ℝ] E => f v) h
  have hl2 := (LinearMap.comp_eq_id_comm ℝ E).mp hl
  have h2 : b * a = 1 := by
    ext v
    simpa using LinearMap.congr_fun hl2 v
  let u : (E →L[ℝ] E)ˣ := ⟨a, b, h1, h2⟩
  refine ⟨?_, u.isUnit⟩
  have : Ring.inverse (u : E →L[ℝ] E) = ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) :=
    Ring.inverse_unit u
  simpa [u] using this.symm

/-- If `g x ∘ G x = id` for every `x` (finite dimension), then `G` is analytic wherever `g` is:
`G = Ring.inverse ∘ g` and inversion is analytic at units. -/
theorem analyticAt_of_comp_eq_id {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g G : X → E →L[ℝ] E} (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E)
    {x₀ : X} (hga : AnalyticAt ℝ g x₀) : AnalyticAt ℝ G x₀ := by
  have hG : G = fun x => Ring.inverse (g x) :=
    funext fun x => (eq_inverse_of_comp_eq_id (hgG x)).1
  have hu := (eq_inverse_of_comp_eq_id (hgG x₀)).2
  rw [hG]
  exact (analyticAt_inverse (𝕜 := ℝ) hu.unit).comp_of_eq hga rfl

/-- **Analytic local boundary rigidity, analyticity of the two metrics only.** As
`pb_eq_near_of_analyticMetric_of_riemDist_eq`, with the cometric hypotheses derived from
`g ∘ G = id`: only `g` and `ĝ` are assumed real analytic at the boundary point `(0, y)`.
Known result (Lassas–Sharafutdinov–Uhlmann 2003). -/
theorem pb_eq_near_of_analyticMetrics_of_riemDist_eq {G Gh : Ed 3 → Ed 3 →L[ℝ] Ed 3}
    (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ} (hR : 0 < R)
    {g gh : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hg : IsCometric g) (hgh : IsCometric gh)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3))
    (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ (Ed 3)) {y : V2}
    (hy : ‖emb y 0‖ < R) {M V : Set (Ed 3)} (hV : IsOpen V) (hpV : emb y 0 ∈ V)
    (hMV : M ∩ V = {x | 0 ≤ x 0} ∩ V)
    (hdist : ∃ σ > 0, ∀ a b : V2, dist a y < σ → dist b y < σ →
      riemDist M (clmMetric g) (emb a 0) (emb b 0) = riemDist M (clmMetric gh) (emb a 0) (emb b 0))
    (hconv : ∃ κ > 0, ∀ a : V2, dist a y < κ → ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTan hG hR g) a 0 w, w⟫ < 0)
    (hconvh : ∀ w : V2, w ≠ 0 → ⟪dNor (chartTan hGh hR gh) y 0 w, w⟫ < 0)
    (hga : AnalyticAt ℝ g (emb y 0)) (hgha : AnalyticAt ℝ gh (emb y 0)) :
    ∃ r > 0, ∀ a : V2, ∀ t : ℝ, dist a y < r → |t| < r → ∀ u : Ed 3,
      pb hGh hR gh (emb a t) u u = pb hG hR g (emb a t) u u :=
  pb_eq_near_of_analyticMetric_of_riemDist_eq hG hGh hR hg hgh hgG hghGh hy hV hpV hMV hdist
    hconv hconvh (analyticAt_of_comp_eq_id hgG hga) hga (analyticAt_of_comp_eq_id hghGh hgha) hgha

end

end MathlibExt.Analysis.Scattering.BncAnalytic3D
