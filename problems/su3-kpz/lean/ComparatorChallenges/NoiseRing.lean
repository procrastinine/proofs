import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Comparator challenge: Gaussian diffusion with constant `r + J²/r` under coherent exchange and
random swaps on a ring.

This file imports only Mathlib. It repeats the first part of `Kpz/Noise/Defs.lean` (the ring, the
generator, the charge wave and the proposition `NoiseDiffusion`) and states the theorem proved in
`Kpz/Noise/Main.lean`, with `sorry` in place of the proof. `NoiseRing.json` tells
`leanprover/comparator` to check that the project proves exactly this statement, with these
definitions and no axioms beyond the three standard ones. -/

noncomputable section
open Matrix Real
open scoped ComplexOrder

namespace Kpz.Noise

/-- Configurations of a ring of `L` sites with `d` colours per site. They label the product
basis of `(ℂ^d)^{⊗L}`. -/
abbrev Config (d L : ℕ) := Fin L → Fin d

/-- Operators on the ring, as matrices in the product basis. -/
abbrev Op (d L : ℕ) := Matrix (Config d L) (Config d L) ℂ

/-- The one-site matrix `o` acting on site `j` and as the identity on the other sites. -/
def siteOp {d L : ℕ} (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) : Op d L :=
  fun w w' => if w' = Function.update w j (w' j) then o (w j) (w' j) else 0

/-- The permutation operator `P_{ij}` of the sites `i` and `j`: its matrix element between the
basis states `w` and `w'` is one if `w'` is `w` with the colours at `i` and `j` exchanged, and
zero otherwise. -/
def swapOp {d L : ℕ} (i j : Fin L) : Op d L :=
  fun w w' => if w' = w ∘ Equiv.swap i j then 1 else 0

/-- The right neighbour `j + 1 (mod L)` of the site `j` of the ring. -/
def next {L : ℕ} (j : Fin L) : Fin L := ⟨(j.val + 1) % L, Nat.mod_lt _ j.pos⟩

/-- The permutation operator `P_{j,j+1}` of the bond of the ring to the right of the site `j`. -/
def bondSwap {d L : ℕ} (j : Fin L) : Op d L := swapOp j (next j)

/-- The generator of eq:noise-gen (ms l.3061) in the Heisenberg picture:
`𝓛 X = i J Σ_j [P_{j,j+1}, X] + r Σ_j (P_{j,j+1} X P_{j,j+1} - X)`, the sums running over the `L`
bonds of the ring. -/
def generator {d L : ℕ} (J r : ℝ) (X : Op d L) : Op d L :=
  (Complex.I * J) • ∑ j : Fin L, (bondSwap j * X - X * bondSwap j) +
    (r : ℂ) • ∑ j : Fin L, (bondSwap j * X * bondSwap j - X)

/-- The normalized trace `τ(X) = tr(X) / d^L`. -/
def ntrace {d L : ℕ} (X : Op d L) : ℂ := trace X / (d : ℂ) ^ L

/-- The inner product `⟨X, Y⟩ = τ(X* Y)` on operators (ms l.3083). -/
def ip {d L : ℕ} (X Y : Op d L) : ℂ := ntrace (Xᴴ * Y)

/-- The susceptibility `χ = tr(q²)/d` of a one-site charge. -/
def susceptibility {d : ℕ} (q : Matrix (Fin d) (Fin d) ℂ) : ℝ := (trace (q * q)).re / d

/-- The charge wave `e_k = (L χ)^{-1/2} Σ_x e^{ikx} q_x` (ms l.3083). -/
def wave {d : ℕ} (L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) : Op d L :=
  ((1 / √(L * susceptibility q) : ℝ) : ℂ) •
    ∑ x : Fin L, Complex.exp (Complex.I * k * x.val) • siteOp x q

/-- The modulus `κ = |1 - e^{ik}|` (ms l.3083). -/
def kappa (k : ℝ) : ℝ := ‖1 - Complex.exp (Complex.I * k)‖

/-- The wave number `k = 2πn/L` of the ring of `L` sites. -/
def waveNumber (L : ℕ) (n : ℤ) : ℝ := 2 * π * n / L

/-- The diffusion constant `𝒟 = r + J²/r` (ms l.3081). -/
def diffusionConstant (J r : ℝ) : ℝ := r + J ^ 2 / r

/-- **Gaussian diffusion with `𝒟 = r + J²/r`: the resolvent identity** (thm:noise-diffusion,
ms l.3093), as a statement.

There is an absolute constant `C` such that the following holds for every number of colours `d`,
every ring length `L`, every nonzero traceless Hermitian one-site matrix `q`, every real `J`,
every `r > 0`, every wave number `k = 2πn/L` that is not a multiple of `2π` (that is, `L ∤ n`)
with `2⌊1/κ⌋ + 2 < L`, where `κ = |1 - e^{ik}|`, and every `s > 0`. Put `a = J/r` and
`𝒟 = r + J²/r`.

* The operator `s𝒟κ² - 𝓛` is invertible on the space of operators of the ring.
* If `Y = (s𝒟κ² - 𝓛)⁻¹ e_k`, that is `s𝒟κ² Y - 𝓛 Y = e_k`, then
  `𝒟κ² ⟨e_k, Y⟩ = 1 / (1 + s - Δ)` for a real number `Δ` with
  `0 ≤ Δ ≤ min(a²/(1+a²), C (1+s) a² κ)`.

Since `Δ ≤ a²/(1+a²) < 1`, the denominator `1 + s - Δ` is positive. The manuscript writes
`k ∈ (2π/L)ℤ ∖ {0}`; the wave numbers are understood modulo `2π`, which is the condition `L ∤ n`
(for `L ∣ n` the wave is the conserved total charge and `κ = 0`). -/
def NoiseDiffusion : Prop :=
  ∃ C : ℝ, ∀ (d L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
    ∀ J r : ℝ, 0 < r → ∀ n : ℤ, ¬ (L : ℤ) ∣ n →
      2 * ⌊1 / kappa (waveNumber L n)⌋₊ + 2 < L → ∀ s : ℝ, 0 < s →
      Function.Bijective (fun Y : Op d L =>
        ((s * diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) • Y
          - generator J r Y) ∧
      ∀ Y : Op d L,
        ((s * diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) • Y
          - generator J r Y = wave L q (waveNumber L n) →
        ∃ Δ : ℝ,
          ((diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) *
            ip (wave L q (waveNumber L n)) Y = ((1 / (1 + s - Δ) : ℝ) : ℂ) ∧
          0 ≤ Δ ∧
          Δ ≤ min ((J / r) ^ 2 / (1 + (J / r) ^ 2))
            (C * (1 + s) * (J / r) ^ 2 * kappa (waveNumber L n))

/-- **The diffusive limit of the resolvent** (thm:noise-diffusion, ms l.3098), as a statement:
for fixed `J` and `r > 0`, the quantity `𝒟κ² ⟨e_k, (s𝒟κ² - 𝓛)⁻¹ e_k⟩` tends to `1/(1+s)` as
`κ → 0`, uniformly in the ring length `L` (and also in `s > 0`, in the number of colours and in
the charge `q`). -/
def NoiseDiffusionLimit : Prop :=
  ∀ J r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (d L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
    ∀ n : ℤ, ¬ (L : ℤ) ∣ n → 2 * ⌊1 / kappa (waveNumber L n)⌋₊ + 2 < L →
      kappa (waveNumber L n) < κ₀ → ∀ s : ℝ, 0 < s → ∀ Y : Op d L,
        ((s * diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) • Y
          - generator J r Y = wave L q (waveNumber L n) →
        ‖((diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) *
            ip (wave L q (waveNumber L n)) Y - ((1 / (1 + s) : ℝ) : ℂ)‖ < ε

theorem noiseDiffusion : NoiseDiffusion := by
  sorry

end Kpz.Noise
