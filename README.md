# Global Boundary Rigidity of Real-Analytic Simple Metrics on the 3D Cube — LSU 2003 (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **global boundary rigidity for real-analytic simple metrics on the 3D cube** (adapting Lassas–Sharafutdinov–Uhlmann 2003, *Math. Ann.* 325, `doi:10.1007/s00208-002-0407-4`):

1. **`global_analytic_boundary_rigidity_cube_3d`** — Global boundary-fixing isometry `Φ : Q̄_L → Q̄_L` (`Φ|_{∂Q_L} = id`, `Φ^* g = gh` on an open neighborhood `O ⊇ Q̄_L`) for real-analytic simple cube-convex metrics with equal boundary distances on `∂Q_L × ∂Q_L` and strict convexity at one bottom-face point.
2. **`global_analytic_boundary_rigidity_nontrivial_instance`** — Zero-hypothesis non-trivial instance (`gh ≠ g`) constructed from the warped metric `dx₀² + (1 + x₀²)(dx₁² + dx₂²)` and a boundary-fixing analytic cosine shear.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
