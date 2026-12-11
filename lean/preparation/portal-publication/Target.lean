import Mathlib

open Matrix
open scoped BigOperators ComplexOrder Kronecker

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    let LocalMatrix := Matrix (Fin d) (Fin d) ℂ
    let BipartiteMatrix := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
    let isDensity (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
      ρ.PosSemidef ∧ ρ.trace = 1
    let omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))
    let weyl (k l : Fin d) : LocalMatrix :=
      fun q r => if r.val = (q.val + l.val) % d then omega ^ (q.val * k.val) else 0
    let blochNorm (ρ : BipartiteMatrix) : ℝ :=
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        ‖(ρ * (weyl i j ⊗ₖ weyl k l)ᴴ).trace‖
    let isSeparable (ρ : BipartiteMatrix) : Prop :=
      ∃ (m : ℕ) (p : Fin m → ℝ) (σ τ : Fin m → LocalMatrix),
        (∀ s : Fin m, 0 ≤ p s ∧ isDensity (Fin d) (σ s) ∧ isDensity (Fin d) (τ s)) ∧
        (∑ s : Fin m, p s) = 1 ∧
        ρ = ∑ s : Fin m, (p s : ℂ) • (σ s ⊗ₖ τ s)
    ∃ c : ℝ,
      (∀ ρ : BipartiteMatrix,
        isDensity (Fin d × Fin d) ρ → c < blochNorm ρ → ¬ isSeparable ρ) ∧
      (∃ ρ : BipartiteMatrix, isDensity (Fin d × Fin d) ρ ∧ c < blochNorm ρ)
