/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncAnalytic3D
public import MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D

/-!
# A local isometry at the boundary, in the form the continuation step uses (BR2-global, R4a)

`BncAnalytic3D.pb_eq_near_of_analyticMetrics_of_riemDist_eq` says that two real-analytic metrics
`g`, `ĝ` with equal boundary distances near a boundary point `p₀ = (0, y)` agree near `p₀` *in their
own boundary normal coordinates*: `ψ̂^*ĝ = ψ^*g`, where `ψ`, `ψ̂` are the two boundary normal
charts. `MetricGlobalIsometry3D.metric_eq_pullQuad_isoMap` wants instead one `C²` map `Ψ` with
`ĝ = Ψ^*g` on an open set. Here:

* `exists_localIsometry_of_riemDist_eq`: `Ψ = ψ ∘ ψ̂⁻¹` (with `ψ̂⁻¹` the inverse-function-theorem
  local inverse at `p₀`) is `C^n` for every `n`, satisfies `ĝ = Ψ^*g` in the exact `hpb` form
  `⟪ĝ z u, u'⟫ = ⟪g (Ψ z) (DΨ z u), DΨ z u'⟫` on an open `V ∋ p₀`, fixes `p₀`, and is the
  identity on the boundary plane inside `V`;
* `metric_eq_pullQuad_isoMap_of_riemDist_eq`: the two results chained: for every `p ∈ Û ∩ V`
  with `Ψ p ∈ U`, the continuation step gives the open iso region through `p` with `ĝ = Φ^*g`.

Known result (Lassas–Sharafutdinov–Uhlmann 2003); a machine check, nothing new.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BoundaryIsometryWiring3D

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
  MathlibExt.Analysis.Scattering.BncAnalytic3D
  MathlibExt.Analysis.Scattering.MetricExpAnalytic3D
  MathlibExt.Analysis.Scattering.PullbackContinuation
  MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D

noncomputable section

local notation "E3" => Ed 3

/-! ## Tangential coordinates -/

/-- The tangential part `(x₁, x₂)` of a point of `ℝ³`, as a linear map. -/
def tailL : E3 →ₗ[ℝ] V2 where
  toFun x := WithLp.toLp 2 ![x 1, x 2]
  map_add' x x' := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

lemma continuous_tailL : Continuous (tailL : E3 → V2) :=
  LinearMap.continuous_of_finiteDimensional _

lemma emb_tailL (x : E3) : emb (tailL x) (x 0) = x := by
  ext i; fin_cases i <;> simp [emb, tailL]

lemma tailL_emb (a : V2) (t : ℝ) : tailL (emb a t) = a := by
  ext i; fin_cases i <;> simp [emb, tailL]

lemma emb_zero_apply_zero (a : V2) : (emb a 0) 0 = 0 := by simp [emb]

set_option synthInstance.maxHeartbeats 400000 in
-- `HasSummableGeomSeries (E3 →L[ℝ] E3)` needs more than the default instance budget here.
/-- Invertible operators on `ℝ³` form an open set. -/
lemma isOpen_isUnit_clm : IsOpen {A : E3 →L[ℝ] E3 | IsUnit A} := Units.isOpen

/-! ## Polarization -/

/-- A quadratic identity between two forms `⟪h (A u), A v⟫` with `h` symmetric is bilinear. -/
lemma inner_eq_of_quad_eq {h k : E3 →L[ℝ] E3} {A B : E3 →L[ℝ] E3}
    (hh : ∀ u w, ⟪h u, w⟫ = ⟪u, h w⟫) (hk : ∀ u w, ⟪k u, w⟫ = ⟪u, k w⟫)
    (hq : ∀ u, ⟪h (A u), A u⟫ = ⟪k (B u), B u⟫) (u v : E3) :
    ⟪h (A u), A v⟫ = ⟪k (B u), B v⟫ := by
  have e := hq (u + v)
  simp only [map_add, inner_add_left, inner_add_right] at e
  have s1 : ⟪h (A v), A u⟫ = ⟪h (A u), A v⟫ := by rw [hh, real_inner_comm]
  have s2 : ⟪k (B v), B u⟫ = ⟪k (B u), B v⟫ := by rw [hk, real_inner_comm]
  rw [hq u, hq v, s1, s2] at e
  linarith

variable {G Gh : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ} (hR : 0 < R)
  {g gh : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) (hgh : IsCometric gh)
  (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3)
  (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ E3)

/-! ## The boundary normal chart keeps each side of the plane near a boundary point -/

lemma norm_add_e0_le' {x : E3} {s : ℝ} (h : |x 0 + s| ≤ |x 0|) : ‖x + s • e0‖ ≤ ‖x‖ := by
  have h2 : (x 0 + s) ^ 2 ≤ x 0 ^ 2 := sq_le_sq.2 h
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    sq_abs]
  simp [e0]; linarith

include hG in
/-- The normal derivative `∂₀ (ψ x)₀` is positive at a boundary point. -/
lemma fderiv_bncMap_e0_pos {p : E3} (hp0 : p 0 = 0) (hp : ‖p‖ ≤ R) :
    0 < (fderiv ℝ (bncMap hG hR) p e0) 0 := by
  rw [fderiv_bncMap_boundary hG hR hp0 hp]
  have h1 : (e0 : E3) 0 = 1 := by simp [e0]
  have hpos := inner_e0_pos hG p
  have hN : 0 < bncNorm G p := inv_pos.2 (Real.sqrt_pos.2 hpos)
  have hin : (G p e0) 0 = ⟪e0, G p e0⟫ := by
    simp [e0, EuclideanSpace.inner_single_left]
  simp only [h1, one_smul, sub_self, zero_add, map_smul, PiLp.smul_apply, smul_eq_mul]
  rw [hin]; positivity

include hG in
/-- **`ψ` keeps each side of the plane near a boundary point.** Near `p` (with `p₀ = 0`):
`z₀ > 0 ⇒ (ψ z)₀ > 0` and `z₀ < 0 ⇒ (ψ z)₀ < 0`. -/
lemma exists_ball_sign_bncMap {p : E3} (hp0 : p 0 = 0) (hp : ‖p‖ < R) :
    ∃ δ > 0, ∀ z ∈ ball p δ, (0 < z 0 → 0 < (bncMap hG hR z) 0) ∧
      (z 0 < 0 → (bncMap hG hR z) 0 < 0) := by
  set ψ := bncMap hG hR with hψ
  have hψ1 : ContDiff ℝ 1 ψ := by exact_mod_cast contDiff_bncMap hG hR 1
  set c : E3 → ℝ := fun x => (fderiv ℝ ψ x e0) 0 with hc
  have hcc : Continuous c :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp
      ((hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hcc) p
    (fderiv_bncMap_e0_pos hG hR hp0 hp.le)
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  -- `f s = (ψ (z + (s - z₀) e₀))₀`, `f 0 = 0`, `f' > 0` between `0` and `z₀`
  set w : ℝ → E3 := fun s => z + (s - z 0) • e0 with hw
  set f : ℝ → ℝ := fun s => (ψ (w s)) 0 with hf
  have hw0 : (w 0) 0 = 0 := by simp [hw, e0]
  have hf0 : f 0 = 0 := by
    simp only [hf]; rw [hψ, bncMap_boundary hG hR _ hw0, hw0]
  have hwz : w (z 0) = z := by simp [hw]
  have hderiv : ∀ s, HasDerivAt f (c (w s)) s := by
    intro s
    have hws : HasDerivAt w e0 s := by
      have := ((hasDerivAt_id s).sub_const (z 0)).smul_const e0
      simpa [hw] using this.const_add z
    have hψd := ((hψ1.differentiable one_ne_zero) (w s)).hasFDerivAt
    have h2 := hψd.comp_hasDerivAt s hws
    exact (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h2
  have hin : ∀ s, |s| ≤ |z 0| → w s ∈ ball p δ := by
    intro s hs
    rw [mem_ball, dist_eq_norm]
    have hzp : (z - p) 0 = z 0 := by simp [hp0]
    have heq : w s - p = (z - p) + (s - z 0) • e0 := by simp only [hw]; abel
    rw [heq]
    refine lt_of_le_of_lt (norm_add_e0_le' ?_) (by rwa [mem_ball, dist_eq_norm] at hz)
    rw [hzp]; simpa using hs
  have hcpos : ∀ s, |s| ≤ |z 0| → 0 < c (w s) := fun s hs => hball (hin s hs)
  constructor
  · intro hz0
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (fun s => c (w s)) hz0
      (fun s _ => (hderiv s).continuousAt.continuousWithinAt) (fun s _ => hderiv s)
    have hξb : |ξ| ≤ |z 0| := by
      rw [abs_of_pos hξ.1, abs_of_pos hz0]; exact hξ.2.le
    have := hcpos ξ hξb
    rw [hslope, hf0, sub_zero, sub_zero, hf] at this
    simp only at this
    rw [hwz] at this
    exact (div_pos_iff_of_pos_right hz0).1 this
  · intro hz0
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (fun s => c (w s)) hz0
      (fun s _ => (hderiv s).continuousAt.continuousWithinAt) (fun s _ => hderiv s)
    have hξb : |ξ| ≤ |z 0| := by
      rw [abs_of_neg hξ.2, abs_of_neg hz0]; linarith [hξ.1]
    have := hcpos ξ hξb
    rw [hslope, hf0, zero_sub, zero_sub, hf] at this
    simp only at this
    rw [hwz] at this
    have hn : 0 < -z 0 := neg_pos.2 hz0
    have := (div_pos_iff_of_pos_right hn).1 this
    linarith

/-! ## The local isometry -/

include hG hGh hR hg hgh hgG hghGh in
/-- **R4a: the boundary rigidity germ as a local isometry.** Under the hypotheses of the analytic
local rigidity theorem `pb_eq_near_of_analyticMetrics_of_riemDist_eq` at the boundary point
`p₀ = emb y 0`, there is a map `Ψ` (namely `ψ_g ∘ ψ_ĝ⁻¹`) and an open `V ∋ p₀` such that `Ψ` is
`C^n` for every `n` on `V`, `ĝ = Ψ^*g` on `V` in the form used by
`MetricGlobalIsometry3D.metric_eq_pullQuad_isoMap` (`hpb`), `Ψ p₀ = p₀`, and `Ψ` is the identity
on the boundary plane `x₀ = 0` inside `V`. -/
theorem exists_localIsometry_of_riemDist_eq {y : V2}
    (hy : ‖emb y 0‖ < R) {M W : Set E3} (hW : IsOpen W) (hpW : emb y 0 ∈ W)
    (hMW : M ∩ W = {x | 0 ≤ x 0} ∩ W)
    (hdist : ∃ σ > 0, ∀ a b : V2, dist a y < σ → dist b y < σ →
      riemDist M (clmMetric g) (emb a 0) (emb b 0) = riemDist M (clmMetric gh) (emb a 0) (emb b 0))
    (hconv : ∃ κ > 0, ∀ a : V2, dist a y < κ → ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTan hG hR g) a 0 w, w⟫ < 0)
    (hconvh : ∀ w : V2, w ≠ 0 → ⟪dNor (chartTan hGh hR gh) y 0 w, w⟫ < 0)
    (hga : AnalyticAt ℝ g (emb y 0)) (hgha : AnalyticAt ℝ gh (emb y 0)) :
    ∃ Ψ : E3 → E3, ∃ V : Set E3, IsOpen V ∧ emb y 0 ∈ V ∧ Ψ (emb y 0) = emb y 0 ∧
      (∀ n : ℕ, ∀ z ∈ V, ContDiffAt ℝ n Ψ z) ∧
      (∀ z ∈ V, ∀ u u' : E3, ⟪gh z u, u'⟫ = ⟪g (Ψ z) (fderiv ℝ Ψ z u), fderiv ℝ Ψ z u'⟫) ∧
      (∀ z ∈ V, z 0 = 0 → Ψ z = z) ∧ (∀ z ∈ V, 0 < z 0 → 0 < (Ψ z) 0) ∧
      (∀ z ∈ V, 0 ≤ z 0 → 0 ≤ (Ψ z) 0) := by
  set p₀ := emb y 0 with hp₀
  have hp00 : p₀ 0 = 0 := emb_zero_apply_zero y
  -- the analytic local rigidity theorem, on a neighbourhood of `p₀`
  obtain ⟨r, hr, hq⟩ := pb_eq_near_of_analyticMetrics_of_riemDist_eq hG hGh hR hg hgh hgG hghGh
    hy hW hpW hMW hdist hconv hconvh hga hgha
  set N : Set E3 := {x | dist (tailL x) y < r ∧ |x 0| < r} with hN
  have hNo : IsOpen N := by
    have h1 : Continuous fun x : E3 => x 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous
    exact (isOpen_lt (continuous_tailL.dist continuous_const) continuous_const).inter
      (isOpen_lt (continuous_abs.comp h1) continuous_const)
  have hp₀N : p₀ ∈ N :=
    ⟨by rw [hp₀, tailL_emb, dist_self]; exact hr, by rw [hp00, abs_zero]; exact hr⟩
  have hqN : ∀ x ∈ N, ∀ u : E3, pb hGh hR gh x u u = pb hG hR g x u u := by
    intro x hx u
    have := hq (tailL x) (x 0) hx.1 hx.2 u
    rwa [emb_tailL] at this
  -- the two charts
  set ψ := bncMap hG hR with hψ
  set ψh := bncMap hGh hR with hψh
  have hψc : ∀ n : ℕ, ContDiff ℝ n ψ := contDiff_bncMap hG hR
  have hψhc : ∀ n : ℕ, ContDiff ℝ n ψh := contDiff_bncMap hGh hR
  have hs := hasStrictFDerivAt_bncMap hGh hR hp00 hy.le
  set e := hs.toOpenPartialHomeomorph ψh with he
  have hecoe : (e : E3 → E3) = ψh := rfl
  have hp₀s : p₀ ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hψhp : ψh p₀ = p₀ := bncMap_boundary hGh hR p₀ hp00
  have hψp : ψ p₀ = p₀ := bncMap_boundary hG hR p₀ hp00
  -- points where `Dψ̂` is invertible
  have hDc : Continuous (fderiv ℝ ψh) :=
    (hψhc 1).continuous_fderiv (by norm_num)
  set Uu : Set E3 := {x | IsUnit (fderiv ℝ ψh x)} with hUu
  have hUuo : IsOpen Uu := isOpen_isUnit_clm.preimage hDc
  have hp₀U : p₀ ∈ Uu := by
    change IsUnit (fderiv ℝ ψh p₀)
    rw [hs.hasFDerivAt.fderiv]
    exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ E3).symm (bncDerivEquiv hGh hR hp00 hy.le), rfl⟩
  -- both charts keep the sides of the plane near `p₀`
  obtain ⟨δ, hδ, hsgn⟩ := exists_ball_sign_bncMap hG hR hp00 hy
  obtain ⟨δh, hδh, hsgnh⟩ := exists_ball_sign_bncMap hGh hR hp00 hy
  set S : Set E3 := e.source ∩ N ∩ Uu ∩ (ball p₀ δ ∩ ball p₀ δh) with hS
  have hSo : IsOpen S :=
    ((e.open_source.inter hNo).inter hUuo).inter (isOpen_ball.inter isOpen_ball)
  set V : Set E3 := e.source ∩ (e.target ∩ e.symm ⁻¹' S) with hV
  have hVo : IsOpen V := e.open_source.inter (e.isOpen_inter_preimage_symm hSo)
  have hesymm : e.symm p₀ = p₀ := by
    have := e.left_inv hp₀s
    rwa [hecoe, hψhp] at this
  have hp₀V : p₀ ∈ V := by
    refine ⟨hp₀s, ?_, ?_⟩
    · have := e.map_source hp₀s
      rwa [hecoe, hψhp] at this
    · change e.symm p₀ ∈ S
      rw [hesymm]; exact ⟨⟨⟨hp₀s, hp₀N⟩, hp₀U⟩, mem_ball_self hδ, mem_ball_self hδh⟩
  -- derivative of the local inverse at points of `V`
  have hinv : ∀ z ∈ V, ∃ L : E3 ≃L[ℝ] E3, (L : E3 →L[ℝ] E3) = fderiv ℝ ψh (e.symm z) ∧
      HasFDerivAt e.symm (L.symm : E3 →L[ℝ] E3) z := by
    intro z hz
    obtain ⟨u, hu⟩ := hz.2.2.1.2
    refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ E3 u, ?_, ?_⟩
    · ext w; simp [← hu]
    · apply e.hasFDerivAt_symm hz.2.1
      have hd := ((hψhc 1).differentiable (by norm_num) (e.symm z)).hasFDerivAt
      convert hd using 1
      ext w; simp [← hu]
  have hbd : ∀ z ∈ V, z 0 = 0 → (ψ ∘ e.symm) z = z := by
    intro z hz hz0
    have hz' : e.symm z = z := by
      have hb : ψh z = z := bncMap_boundary hGh hR z hz0
      have := e.left_inv hz.1
      rwa [hecoe, hb] at this
    simp [hz', hψ, bncMap_boundary hG hR z hz0]
  have hpos : ∀ z ∈ V, 0 < z 0 → 0 < ((ψ ∘ e.symm) z) 0 := by
    intro z hz hz0
    set x := e.symm z with hx
    have hxS : x ∈ S := hz.2.2
    have hzx : ψh x = z := by
      have := e.right_inv hz.2.1
      rwa [hecoe] at this
    have hx0 : 0 < x 0 := by
      rcases lt_trichotomy (x 0) 0 with h | h | h
      · have h1 : (ψh x) 0 < 0 := (hsgnh x hxS.2.2).2 h
        rw [hzx] at h1; linarith
      · have h1 : ψh x = x := bncMap_boundary hGh hR x h
        rw [hzx] at h1
        rw [← h1] at h; linarith
      · exact h
    exact (hsgn x hxS.2.1).1 hx0
  refine ⟨ψ ∘ e.symm, V, hVo, hp₀V, by simp [hesymm, hψp], ?_, ?_, hbd, hpos, fun z hz hz0 => ?_⟩
  rotate_left 2
  · rcases hz0.eq_or_lt with h | h
    · rw [hbd z hz h.symm]; exact hz0
    · exact (hpos z hz h).le
  · intro n z hz
    obtain ⟨L, hL, hLd⟩ := hinv z hz
    have hsymm : ContDiffAt ℝ n e.symm z := by
      apply e.contDiffAt_symm hz.2.1 (f₀' := L)
      · rw [hL, hecoe]
        exact ((hψhc 1).differentiable (by norm_num) (e.symm z)).hasFDerivAt
      · rw [hecoe]; exact (hψhc n).contDiffAt
    exact (hψc n).contDiffAt.comp z hsymm
  · intro z hz w w'
    obtain ⟨L, hL, hLd⟩ := hinv z hz
    set x := e.symm z with hx
    have hxS : x ∈ S := hz.2.2
    have hD : fderiv ℝ (ψ ∘ e.symm) z = (fderiv ℝ ψ x).comp (L.symm : E3 →L[ℝ] E3) :=
      ((((hψc 1).differentiable (by norm_num) x).hasFDerivAt).comp z hLd).fderiv
    have hzx : ψh x = z := by
      have := e.right_inv hz.2.1
      rwa [hecoe] at this
    -- polarized form of `ψ̂^*ĝ = ψ^*g` at `x`
    have hbil := inner_eq_of_quad_eq (h := gh (ψh x)) (k := g (ψ x))
      (A := fderiv ℝ ψh x) (B := fderiv ℝ ψ x) (hgh.symm _) (hg.symm _)
      (fun u => hqN x hxS.1.1.2 u) (L.symm w) (L.symm w')
    have hLL : ∀ v, fderiv ℝ ψh x (L.symm v) = v := fun v => by
      rw [← hL]; exact L.apply_symm_apply v
    rw [hLL, hLL, hzx] at hbil
    rw [hD, hbil]
    rfl

/-! ## Chained with the continuation step -/

include hG hGh hR hg hgh hgG hghGh in
/-- **R4a chained with R3c-2.** Under the analytic local rigidity hypotheses at `p₀ = emb y 0`
(with `g`, `ĝ` also analytic on all of `U`, `Û`, and `ĝ` simple on `Û`), there are a map `Ψ`
and an open `V ∋ p₀`, with `Ψ p₀ = p₀` and `Ψ` the identity on the boundary plane in `V`, such that
for every interior point `p ∈ Û ∩ V` with `Ψ p ∈ U` the iso region through `p` is open, contains
`p`, and carries `ĝ = Φ^*g` for `Φ = isoMap Ψ p Û`. -/
theorem metric_eq_pullQuad_isoMap_of_riemDist_eq
    (hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ E3)
    (hGhgh : ∀ x, (Gh x).comp (gh x) = ContinuousLinearMap.id ℝ E3) {y : V2}
    (hy : ‖emb y 0‖ < R) {M W : Set E3} (hW : IsOpen W) (hpW : emb y 0 ∈ W)
    (hMW : M ∩ W = {x | 0 ≤ x 0} ∩ W)
    (hdist : ∃ σ > 0, ∀ a b : V2, dist a y < σ → dist b y < σ →
      riemDist M (clmMetric g) (emb a 0) (emb b 0) = riemDist M (clmMetric gh) (emb a 0) (emb b 0))
    (hconv : ∃ κ > 0, ∀ a : V2, dist a y < κ → ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTan hG hR g) a 0 w, w⟫ < 0)
    (hconvh : ∀ w : V2, w ≠ 0 → ⟪dNor (chartTan hGh hR gh) y 0 w, w⟫ < 0)
    (hga0 : AnalyticAt ℝ g (emb y 0)) (hgha0 : AnalyticAt ℝ gh (emb y 0))
    {Uh U : Set E3} {T : ℝ} (hUho : IsOpen Uh)
    (hUhb : Uh ⊆ closedBall 0 R) (hUhs : IsSimplyConnected Uh)
    (hconj : MetricNoConjugatePointsOn hGh hR Uh) (hconvU : IsMetricPolarConvexOn hGh hR Uh)
    (hNT : IsMetricNonTrappingOn hGh hR Uh T) (hgha : AnalyticOnNhd ℝ gh Uh)
    (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R) (hga : AnalyticOnNhd ℝ g U) :
    ∃ Ψ : E3 → E3, ∃ V : Set E3, IsOpen V ∧ emb y 0 ∈ V ∧ Ψ (emb y 0) = emb y 0 ∧
      (∀ z ∈ V, z 0 = 0 → Ψ z = z) ∧ (∀ z ∈ V, 0 ≤ z 0 → 0 ≤ (Ψ z) 0) ∧
      ∀ p ∈ Uh ∩ V, Ψ p ∈ U →
        p ∈ isoRegion hG hGh hR (g := g) Ψ p Uh U ∧
        IsOpen (isoRegion hG hGh hR (g := g) Ψ p Uh U) ∧
        ∀ x ∈ isoRegion hG hGh hR (g := g) Ψ p Uh U, ∀ u : E3,
          ⟪gh x u, u⟫ = pullQuad (isoMap hG hGh hR (g := g) Ψ p Uh) g x u := by
  obtain ⟨Ψ, V, hVo, hp₀V, hΨp₀, hΨc, hpb, hΨb, -, hΨs⟩ :=
    exists_localIsometry_of_riemDist_eq hG hGh hR hg hgh hgG hghGh hy hW hpW hMW hdist hconv
      hconvh hga0 hgha0
  refine ⟨Ψ, V, hVo, hp₀V, hΨp₀, hΨb, hΨs, fun p hp hΨU => ?_⟩
  exact metric_eq_pullQuad_isoMap hG hGh hR hg hgh hgG hGg hghGh hGhgh hUho hUhb hUhs hconj
    hconvU hNT hgha hUo hUb hga hp.1 hVo hp.2 (fun z hz => by exact_mod_cast hΨc 2 z hz) hpb hΨU

end

end MathlibExt.Analysis.Scattering.BoundaryIsometryWiring3D
