/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.CompactOpen
public import MathlibExt.Analysis.ODE.AnalyticSubstitution

/-!
# Analytic dependence of ODE flows: the flow of an analytic field is analytic near `t = 0`

Let `f : E → E` be continuous (on all of the Banach space `E`) and real analytic at `q₀`, and let
`φ` be a jointly continuous flow of `f`: `φ 0 q = q` and `∂ₜ φ t q = f (φ t q)`. Then
`(t, q) ↦ φ t q` is real analytic at `(0, q₀)`.

Mathlib's Picard–Lindelöf file leaves the analytic case as a TODO. The proof here goes through
Mathlib's **analytic inverse function theorem** (`OpenPartialHomeomorph.hasFPowerSeriesAt_symm`),
applied on the Banach space `ℝ × E × C([0, 1], E)`:

* rescale time, `Y(t, q)(s) = φ (t s) q` for `s ∈ [0, 1]`, so the flow becomes the zero of
  `Θ(t, q, x) = (t, q, x - q - t ∫₀^s f (x σ) dσ)`;
* `Θ` is analytic at `(0, q₀, q₀)`: the only non-linear piece is the substitution operator
  `x ↦ f ∘ x`, analytic by `AnalyticSubstitution.analyticAt_compLeft_const`;
* the derivative of `Θ` there is a triangular map with identity diagonal, hence invertible;
* so `Θ` has an analytic local inverse, and `Y(t, q) = (Θ⁻¹(t, q, 0)).2.2` near `(0, q₀)` by
  injectivity of `Θ` on its source. Evaluating at `s = 1` gives `φ t q`.

No uniqueness theorem for ODEs is used.

## Main results

* `prim` : the primitive `y ↦ (s ↦ ∫₀^s y)` as a continuous linear map on `C([0, 1], E)`.
* `analyticAt_of_eq_const_add_smul_prim` : a continuous solution family of the rescaled integral
  equation is analytic in `(t, q)`.
* `analyticAt_flow` : the flow is analytic at `(0, q₀)`.
-/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal Topology
open Set Filter MeasureTheory

namespace MathlibExt.Analysis.ODE.AnalyticFlow

open MathlibExt.Analysis.ODE.AnalyticSubstitution

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The parameter interval `[0, 1]`. -/
abbrev I01 : Type := Icc (0 : ℝ) 1

/-- A curve on `[0, 1]`, extended to `ℝ` by clamping. -/
def ext (y : C(I01, E)) (σ : ℝ) : E := y (projIcc 0 1 zero_le_one σ)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma continuous_ext (y : C(I01, E)) : Continuous (ext y) :=
  y.continuous.comp continuous_projIcc

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma ext_of_mem (y : C(I01, E)) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) : ext y σ = y ⟨σ, hσ⟩ := by
  simp [ext, projIcc_of_mem _ hσ]

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma intervalIntegrable_ext (y : C(I01, E)) (a b : ℝ) :
    IntervalIntegrable (ext y) volume a b :=
  (continuous_ext y).intervalIntegrable a b

/-- The primitive `s ↦ ∫₀^s y` as a linear map. -/
def primLin : C(I01, E) →ₗ[ℝ] C(I01, E) where
  toFun y := ⟨fun s => ∫ σ in (0 : ℝ)..(s : ℝ), ext y σ,
    (intervalIntegral.continuous_primitive (intervalIntegrable_ext y) 0).comp
      continuous_subtype_val⟩
  map_add' y z := by
    ext s
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    rw [← intervalIntegral.integral_add (intervalIntegrable_ext y 0 s)
      (intervalIntegrable_ext z 0 s)]
    rfl
  map_smul' a y := by
    ext s
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
    rw [← intervalIntegral.integral_smul]
    rfl

omit [CompleteSpace E] in
lemma norm_primLin_le (y : C(I01, E)) : ‖primLin y‖ ≤ 1 * ‖y‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (s : ℝ))
    (f := ext y) (C := ‖y‖) (fun σ _ => ContinuousMap.norm_coe_le_norm y _)
  have hs : |(s : ℝ) - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg s.2.1]; exact s.2.2
  calc ‖primLin y s‖ = ‖∫ σ in (0 : ℝ)..(s : ℝ), ext y σ‖ := rfl
    _ ≤ ‖y‖ * |(s : ℝ) - 0| := h
    _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = 1 * ‖y‖ := by ring

/-- **The primitive** `y ↦ (s ↦ ∫₀^s y)` on `C([0, 1], E)`, of norm at most `1`. -/
def prim : C(I01, E) →L[ℝ] C(I01, E) := primLin.mkContinuous 1 norm_primLin_le

omit [CompleteSpace E] in
lemma prim_apply (y : C(I01, E)) (s : I01) : prim y s = ∫ σ in (0 : ℝ)..(s : ℝ), ext y σ := rfl

/-- Constant curves, as a continuous linear map. -/
def constCLM : E →L[ℝ] C(I01, E) :=
  LinearMap.mkContinuous
    { toFun := fun q => ContinuousMap.const I01 q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun q => (ContinuousMap.norm_le _ (by positivity)).2 fun _ => by
      simp only [one_mul]; exact le_rfl)

omit [CompleteSpace E] in
@[simp] lemma constCLM_apply (q : E) (s : I01) : constCLM q s = q := rfl

/-- The map whose zeros are the rescaled flow: `Θ(t, q, x) = (t, q, x - q - t • ∫₀ f ∘ x)`. -/
def theta (f : C(E, E)) (z : ℝ × E × C(I01, E)) : ℝ × E × C(I01, E) :=
  (z.1, z.2.1, z.2.2 - constCLM z.2.1 - z.1 • prim (f.comp z.2.2))

/-- The base point `(0, q₀, q₀)`. -/
def base (q₀ : E) : ℝ × E × C(I01, E) := (0, q₀, constCLM q₀)

omit [CompleteSpace E] in
lemma theta_base (f : C(E, E)) (q₀ : E) : theta f (base q₀) = (0, q₀, 0) := by
  simp [theta, base]

/-- Composition with the composite written as a lambda. -/
lemma analyticAt_comp' {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : Y → Z} {k : X → Y} {x : X} (hg : AnalyticAt ℝ g (k x)) (hk : AnalyticAt ℝ k x) :
    AnalyticAt ℝ (fun z => g (k z)) x := hg.comp hk

omit [CompleteSpace E] in
lemma analyticAt_x (z₀ : ℝ × E × C(I01, E)) :
    AnalyticAt ℝ (fun z : ℝ × E × C(I01, E) => z.2.2) z₀ :=
  ((ContinuousLinearMap.snd ℝ E C(I01, E)).comp (ContinuousLinearMap.snd ℝ ℝ _)).analyticAt z₀

omit [CompleteSpace E] in
lemma analyticAt_q (z₀ : ℝ × E × C(I01, E)) :
    AnalyticAt ℝ (fun z : ℝ × E × C(I01, E) => z.2.1) z₀ :=
  ((ContinuousLinearMap.fst ℝ E C(I01, E)).comp (ContinuousLinearMap.snd ℝ ℝ _)).analyticAt z₀

lemma analyticAt_theta (f : C(E, E)) {q₀ : E} (hf : AnalyticAt ℝ f q₀) :
    AnalyticAt ℝ (theta f) (base q₀) := by
  have hN : AnalyticAt ℝ (fun z : ℝ × E × C(I01, E) => prim (f.comp z.2.2)) (base q₀) := by
    have h1 : AnalyticAt ℝ (fun x : C(I01, E) => f.comp x) (constCLM q₀) :=
      analyticAt_compLeft_const (K := I01) f hf
    have h2 : AnalyticAt ℝ (fun z : ℝ × E × C(I01, E) => z.2.2) (base q₀) := analyticAt_x _
    exact (prim.analyticAt _).comp_of_eq (h1.comp_of_eq h2 rfl) rfl
  have h3 : AnalyticAt ℝ (fun z : ℝ × E × C(I01, E) => constCLM z.2.1) (base q₀) := by
    exact (constCLM.analyticAt _).comp_of_eq (analyticAt_q (base q₀)) rfl
  exact AnalyticAt.prod analyticAt_fst (AnalyticAt.prod (analyticAt_q _)
    (AnalyticAt.sub (AnalyticAt.sub (analyticAt_x _) h3) (AnalyticAt.smul analyticAt_fst hN)))

/-- The derivative of `Θ` at the base point: `(a, b, z) ↦ (a, b, z - b - a • w)`. -/
def thetaDeriv (w : C(I01, E)) : (ℝ × E × C(I01, E)) →L[ℝ] (ℝ × E × C(I01, E)) :=
  (ContinuousLinearMap.fst ℝ ℝ (E × C(I01, E))).prod
    (((ContinuousLinearMap.fst ℝ E C(I01, E)).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
      ((ContinuousLinearMap.snd ℝ E C(I01, E)).comp (ContinuousLinearMap.snd ℝ ℝ _) -
        constCLM.comp ((ContinuousLinearMap.fst ℝ E C(I01, E)).comp
          (ContinuousLinearMap.snd ℝ ℝ _)) -
        (ContinuousLinearMap.fst ℝ ℝ (E × C(I01, E))).smulRight w))

/-- Its inverse: `(a, b, z) ↦ (a, b, z + b + a • w)`. -/
def thetaDerivInv (w : C(I01, E)) : (ℝ × E × C(I01, E)) →L[ℝ] (ℝ × E × C(I01, E)) :=
  (ContinuousLinearMap.fst ℝ ℝ (E × C(I01, E))).prod
    (((ContinuousLinearMap.fst ℝ E C(I01, E)).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
      ((ContinuousLinearMap.snd ℝ E C(I01, E)).comp (ContinuousLinearMap.snd ℝ ℝ _) +
        constCLM.comp ((ContinuousLinearMap.fst ℝ E C(I01, E)).comp
          (ContinuousLinearMap.snd ℝ ℝ _)) +
        (ContinuousLinearMap.fst ℝ ℝ (E × C(I01, E))).smulRight w))

omit [CompleteSpace E] in
@[simp] lemma thetaDeriv_apply (w : C(I01, E)) (z : ℝ × E × C(I01, E)) :
    thetaDeriv w z = (z.1, z.2.1, z.2.2 - constCLM z.2.1 - z.1 • w) := rfl

omit [CompleteSpace E] in
@[simp] lemma thetaDerivInv_apply (w : C(I01, E)) (z : ℝ × E × C(I01, E)) :
    thetaDerivInv w z = (z.1, z.2.1, z.2.2 + constCLM z.2.1 + z.1 • w) := rfl

/-- The derivative as a continuous linear equivalence. -/
def thetaDerivEquiv (w : C(I01, E)) : (ℝ × E × C(I01, E)) ≃L[ℝ] (ℝ × E × C(I01, E)) :=
  ContinuousLinearEquiv.equivOfInverse (thetaDeriv w) (thetaDerivInv w)
    (fun z => Prod.ext rfl (Prod.ext rfl (by
      simp only [thetaDeriv_apply, thetaDerivInv_apply]; abel)))
    (fun z => Prod.ext rfl (Prod.ext rfl (by
      simp only [thetaDeriv_apply, thetaDerivInv_apply]; abel)))

lemma hasFDerivAt_theta (f : C(E, E)) {q₀ : E} (hf : AnalyticAt ℝ f q₀) :
    HasFDerivAt (theta f)
      ((thetaDerivEquiv (prim (f.comp (constCLM q₀))) :
        (ℝ × E × C(I01, E)) →L[ℝ] (ℝ × E × C(I01, E)))) (base q₀) := by
  set w := prim (f.comp (constCLM q₀))
  have hN : AnalyticAt ℝ (fun z : ℝ × E × C(I01, E) => prim (f.comp z.2.2)) (base q₀) := by
    have h1 : AnalyticAt ℝ (fun x : C(I01, E) => f.comp x) (constCLM q₀) :=
      analyticAt_compLeft_const (K := I01) f hf
    exact (prim.analyticAt _).comp_of_eq (h1.comp_of_eq (analyticAt_x (base q₀)) rfl) rfl
  obtain ⟨D, hD⟩ : DifferentiableAt ℝ (fun z : ℝ × E × C(I01, E) => prim (f.comp z.2.2))
      (base q₀) := hN.differentiableAt
  have hS := HasFDerivAt.smul (hasFDerivAt_fst (p := base q₀)) hD
  have hlin : HasFDerivAt (fun z : ℝ × E × C(I01, E) => z.2.2 - constCLM z.2.1)
      ((ContinuousLinearMap.snd ℝ E C(I01, E)).comp (ContinuousLinearMap.snd ℝ ℝ _) -
        constCLM.comp ((ContinuousLinearMap.fst ℝ E C(I01, E)).comp
          (ContinuousLinearMap.snd ℝ ℝ _))) (base q₀) :=
    HasFDerivAt.sub (((ContinuousLinearMap.snd ℝ E C(I01, E)).comp
      (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt)
      ((constCLM.comp ((ContinuousLinearMap.fst ℝ E C(I01, E)).comp
        (ContinuousLinearMap.snd ℝ ℝ _))).hasFDerivAt)
  have h3 := HasFDerivAt.sub hlin hS
  have hq : HasFDerivAt (fun z : ℝ × E × C(I01, E) => z.2.1)
      ((ContinuousLinearMap.fst ℝ E C(I01, E)).comp (ContinuousLinearMap.snd ℝ ℝ _)) (base q₀) :=
    ((ContinuousLinearMap.fst ℝ E C(I01, E)).comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt
  have hfull := HasFDerivAt.prodMk (hasFDerivAt_fst (p := base q₀)) (HasFDerivAt.prodMk hq h3)
  refine HasFDerivAt.congr_fderiv (f := theta f) hfull ?_
  ext z <;> simp [thetaDerivEquiv, ContinuousLinearEquiv.equivOfInverse, base, w,
    ContinuousLinearMap.smulRight_apply]

/-- **Rescaled integral equation ⇒ analytic.** If `Y(t, q) ∈ C([0, 1], E)` is continuous at
`(0, q₀)`, equals the constant curve `q₀` there, and solves `Y = q + t • ∫₀ f ∘ Y` near
`(0, q₀)`, then `Y` is analytic at `(0, q₀)`. -/
theorem analyticAt_of_eq_const_add_smul_prim (f : C(E, E)) {q₀ : E} (hf : AnalyticAt ℝ f q₀)
    (Y : ℝ × E → C(I01, E)) (hYc : ContinuousAt Y (0, q₀)) (hY0 : Y (0, q₀) = constCLM q₀)
    (hYeq : ∀ᶠ z in 𝓝 ((0 : ℝ), q₀), Y z = constCLM z.2 + z.1 • prim (f.comp (Y z))) :
    AnalyticAt ℝ Y (0, q₀) := by
  have hstrict : HasStrictFDerivAt (theta f)
      ((thetaDerivEquiv (prim (f.comp (constCLM q₀))) :
        (ℝ × E × C(I01, E)) →L[ℝ] (ℝ × E × C(I01, E)))) (base q₀) := by
    have h := (analyticAt_theta f hf).hasStrictFDerivAt
    rwa [(hasFDerivAt_theta f hf).fderiv] at h
  set T := hstrict.toOpenPartialHomeomorph (theta f)
  have hsrc : base q₀ ∈ T.source := hstrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := analyticAt_theta f hf
  have hp1 : p 1 = (continuousMultilinearCurryFin1 ℝ (ℝ × E × C(I01, E)) (ℝ × E × C(I01, E))).symm
      ((thetaDerivEquiv (prim (f.comp (constCLM q₀))) :
        (ℝ × E × C(I01, E)) →L[ℝ] (ℝ × E × C(I01, E)))) := by
    rw [← (hasFDerivAt_theta f hf).fderiv, hp.fderiv_eq]; simp
  have hsymm : AnalyticAt ℝ T.symm (T (base q₀)) :=
    ⟨_, T.hasFPowerSeriesAt_symm hsrc hp hp1⟩
  have hTb : T (base q₀) = (0, q₀, 0) := theta_base f q₀
  rw [hTb] at hsymm
  -- the lift `W z = (z, Y z)` lands in the source near `(0, q₀)`
  set W : ℝ × E → ℝ × E × C(I01, E) := fun z => (z.1, z.2, Y z)
  have hWc : ContinuousAt W (0, q₀) :=
    continuousAt_fst.prodMk (continuousAt_snd.prodMk hYc)
  have hW0 : W (0, q₀) = base q₀ := by simp [W, base, hY0]
  have hWsrc : ∀ᶠ z in 𝓝 ((0 : ℝ), q₀), W z ∈ T.source :=
    hWc.preimage_mem_nhds (by rw [hW0]; exact T.open_source.mem_nhds hsrc)
  have hEq : ∀ᶠ z in 𝓝 ((0 : ℝ), q₀), Y z = (T.symm (z.1, z.2, 0)).2.2 := by
    filter_upwards [hWsrc, hYeq] with z hz hze
    have hT : T (W z) = (z.1, z.2, 0) := by
      change theta f (W z) = _
      simp only [theta, W]
      rw [sub_sub, ← hze, sub_self]
    rw [← hT, T.left_inv hz]
  have hA : AnalyticAt ℝ (fun z : ℝ × E => (T.symm (z.1, z.2, 0)).2.2) (0, q₀) := by
    have hlift : AnalyticAt ℝ (fun z : ℝ × E => ((z.1, z.2, 0) : ℝ × E × C(I01, E))) (0, q₀) :=
      AnalyticAt.prod analyticAt_fst (AnalyticAt.prod analyticAt_snd analyticAt_const)
    exact analyticAt_comp' (g := fun w : ℝ × E × C(I01, E) => w.2.2)
      (k := fun z : ℝ × E => T.symm (z.1, z.2, 0)) (analyticAt_x _)
      (analyticAt_comp' (k := fun z : ℝ × E => ((z.1, z.2, 0) : ℝ × E × C(I01, E))) hsymm hlift)
  exact hA.congr (hEq.mono fun z hz => hz.symm)

/-- **The flow of an analytic field is analytic near `t = 0`.** Let `f` be continuous and real
analytic at `q₀`, and `φ` a jointly continuous flow of `f` (`φ 0 q = q`, `∂ₜ φ t q = f (φ t q)`).
Then `(t, q) ↦ φ t q` is real analytic at `(0, q₀)`. -/
theorem analyticAt_flow (f : C(E, E)) {q₀ : E} (hf : AnalyticAt ℝ f q₀) (φ : ℝ → E → E)
    (hφc : Continuous fun p : ℝ × E => φ p.1 p.2) (hφ0 : ∀ q, φ 0 q = q)
    (hφd : ∀ t q, HasDerivAt (fun s => φ s q) (f (φ t q)) t) :
    AnalyticAt ℝ (fun p : ℝ × E => φ p.1 p.2) (0, q₀) := by
  have hc : Continuous fun p : (ℝ × E) × I01 => φ (p.1.1 * (p.2 : ℝ)) p.1.2 :=
    hφc.comp ((continuous_fst.fst.mul (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst.snd)
  set Y : ℝ × E → C(I01, E) := fun z => ContinuousMap.curry ⟨_, hc⟩ z
  have hYc : Continuous Y := (ContinuousMap.curry ⟨_, hc⟩).continuous
  have hYapp : ∀ z (s : I01), Y z s = φ (z.1 * s) z.2 := fun _ _ => rfl
  have hY0 : Y (0, q₀) = constCLM q₀ := by ext s; simp [hYapp, hφ0]
  have hYeq : ∀ z, Y z = constCLM z.2 + z.1 • prim (f.comp (Y z)) := by
    intro z
    ext s
    obtain ⟨t, q⟩ := z
    simp only [hYapp, ContinuousMap.add_apply, ContinuousMap.smul_apply, constCLM_apply,
      prim_apply]
    have hcongr : ∫ σ in (0 : ℝ)..(s : ℝ), ext (f.comp (Y (t, q))) σ =
        ∫ σ in (0 : ℝ)..(s : ℝ), f (φ (t * σ) q) := by
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [uIcc_of_le s.2.1] at hσ
      have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans s.2.2⟩
      simp [ext_of_mem _ hσ', hYapp]
    rw [hcongr, ← intervalIntegral.integral_smul]
    have hderiv : ∀ σ ∈ uIcc (0 : ℝ) s, HasDerivAt (fun σ => φ (t * σ) q)
        (t • f (φ (t * σ) q)) σ := by
      intro σ _
      have h := (hφd (t * σ) q).scomp σ (HasDerivAt.const_mul t (hasDerivAt_id σ))
      simpa [Function.comp_def] using h
    have hint : IntervalIntegrable (fun σ => t • f (φ (t * σ) q)) volume 0 s := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.smul (f.continuous.comp
        (hφc.comp ((continuous_const.mul continuous_id).prodMk continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [hφ0]
  have hAY := analyticAt_of_eq_const_add_smul_prim f hf Y hYc.continuousAt hY0
    (Eventually.of_forall hYeq)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hev : (fun p : ℝ × E => φ p.1 p.2) = fun p => ContinuousMap.evalCLM ℝ ⟨1, h1⟩ (Y p) := by
    funext p; simp [hYapp]
  rw [hev]
  exact ((ContinuousMap.evalCLM ℝ _).analyticAt _).comp hAY

end

end MathlibExt.Analysis.ODE.AnalyticFlow
