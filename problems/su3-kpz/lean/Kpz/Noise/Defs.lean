import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Dissipative colour dynamics on a ring in elementary terms (sec:noise, ms l.3048;
thm:noise-class, ms l.3059; thm:noise-diffusion, ms l.3093).

This file imports only Mathlib. It defines the ring of `L` sites with `d` colours per site, the
permutation operators of its bonds, the Lindblad generator of eq:noise-gen (ms l.3061)

  `𝓛 X = i J Σ_j [P_{j,j+1}, X] + r Σ_j (P_{j,j+1} X P_{j,j+1} - X)`,

the normalized trace inner product `⟨X, Y⟩ = τ(X* Y)` and the charge wave
`e_k = (L χ)^{-1/2} Σ_x e^{ikx} q_x`. The resolvent identity of thm:noise-diffusion is stated as
the proposition `NoiseDiffusion`, and its consequence for `κ → 0` as `NoiseDiffusionLimit`.
`Kpz.Noise.Main` proves both. The classification of the two-site colour-conserving Lindblad
generators (thm:noise-class) is stated as the proposition `NoiseClass`, proved in
`Kpz.Noise.Class`. The positive definiteness of the correlation `F_L(k, t)` and its frequency law
(lem:noise-pd) are stated as `NoisePD`, proved in `Kpz.Noise.Frequency`, and the convergence of
the rescaled frequency law to the Cauchy law (thm:noise-diffusion (i)) as `NoiseCauchyLimit`,
proved in `Kpz.Noise.Cauchy`. The random-walk structure of classical colour updates
(thm:classical, ms l.3161) is stated as `ClassicalWalk`, proved in `Kpz.Noise.Classical`, and its lift to ℤ (variance and Gaussian limit) as `ClassicalWalkLift`, proved in `Kpz.Noise.Lift`. -/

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

/-! ### Two-site Lindblad generators (thm:noise-class, ms l.3059) -/

/-- The operator on the ring that acts as the two-site operator `m` on the bond `(j, j+1)` and
as the identity on the other sites; the first site of `m` is placed at `j`, the second at
`j + 1`. This is the translate `𝖲^j m` of a two-site operator on the bond `(0, 1)`. -/
def bondOp {d L : ℕ} (j : Fin L) (m : Op d 2) : Op d L := fun w w' =>
  if ∀ x, x ≠ j → x ≠ next j → w x = w' x then m ![w j, w (next j)] ![w' j, w' (next j)] else 0

/-- The total charge `Q = Σ_x q_x` of a one-site matrix `q`. -/
def charge {d : ℕ} (L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) : Op d L := ∑ x : Fin L, siteOp x q

/-- The Lindblad generator in the Heisenberg picture (ms l.3051),
`𝓛 X = i [H, X] + Σ_{α,j} (M_{α,j}* X M_{α,j} - ½ {M_{α,j}* M_{α,j}, X})`, with the
translation-invariant Hamiltonian `H = Σ_j 𝖲^j h` of a two-site operator `h` and the translates
`M_{α,j} = 𝖲^j M_α` of finitely many two-site jump operators `M_α`. -/
def lindblad {d L : ℕ} {ι : Type} [Fintype ι] (h : Op d 2) (M : ι → Op d 2) (X : Op d L) :
    Op d L :=
  Complex.I • ((∑ j : Fin L, bondOp j h) * X - X * ∑ j : Fin L, bondOp j h) +
    ∑ α : ι, ∑ j : Fin L,
      ((bondOp j (M α) : Op d L)ᴴ * X * bondOp j (M α) -
        (1 / 2 : ℂ) • ((bondOp j (M α) : Op d L)ᴴ * bondOp j (M α) * X +
          X * ((bondOp j (M α) : Op d L)ᴴ * bondOp j (M α))))

/-- **Two-site colour-conserving generators** (thm:noise-class, ms l.3059), as a statement.

On a ring of `L ≥ 3` sites with `d ≥ 2` colours, let `h` be a Hermitian two-site operator and
`M_α` finitely many two-site operators, and let `𝓛` be the Lindblad generator with the
Hamiltonian `Σ_j 𝖲^j h` and the jumps `𝖲^j M_α`. Assume that `𝓛 Q = 0` for the total charge
`Q = Σ_x q_x` of every traceless Hermitian one-site matrix `q`, and that there is a positive
definite `ρ` with `tr(ρ 𝓛 X) = 0` for all `X` (a faithful stationary state; its normalization
plays no role). Then `𝓛` is the generator of eq:noise-gen for some real `J` and some `r ≥ 0`.

A jump operator supported on one site is the special case `M_α = m ⊗ 1` of a two-site operator.
-/
def NoiseClass : Prop :=
  ∀ (d L : ℕ) (ι : Type) [Fintype ι] (h : Op d 2) (M : ι → Op d 2), 2 ≤ d → 3 ≤ L → hᴴ = h →
    (∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → trace q = 0 → lindblad h M (charge L q) = 0) →
    (∃ ρ : Op d L, ρ.PosDef ∧ ∀ X : Op d L, trace (ρ * lindblad h M X) = 0) →
    ∃ J r : ℝ, 0 ≤ r ∧ ∀ X : Op d L, lindblad h M X = generator J r X

/-! ### The correlation function and its frequency law (lem:noise-pd, ms l.3085) -/

/-- The evolution `e^{t𝓛} X = Σ_n (tⁿ/n!) 𝓛ⁿ X` of an operator under the generator of
eq:noise-gen. The series converges for every real `t` (`Kpz.Noise.Semigroup`). -/
def evolution {d L : ℕ} (J r t : ℝ) (X : Op d L) : Op d L :=
  ∑' n : ℕ, ((t ^ n / n.factorial : ℝ) : ℂ) • (generator J r)^[n] X

/-- The correlation `F_L(k, t) = ⟨e_k, e^{t𝓛} e_k⟩` of the charge wave (ms l.3083). -/
def corrF {d : ℕ} (L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) (J r k t : ℝ) : ℂ :=
  ip (wave L q k) (evolution J r t (wave L q k : Op d L))

/-- **The correlation is positive definite** (lem:noise-pd, ms l.3085), as a statement.

For every ring of `L ≥ 1` sites, every nonzero traceless Hermitian one-site matrix `q`, every
real `J`, every `r > 0` and every wave number `k = 2πn/L`, the correlation
`F(t) = F_L(k, t) = ⟨e_k, e^{t𝓛} e_k⟩` satisfies:
* `F(t)` is real;
* `F(0) = 1`, and the even extension `t ↦ F(|t|)` is continuous and positive definite:
  `Σ_{i,j} z_i z̄_j F(|t_i - t_j|)` is real and nonnegative;
* there is a symmetric probability measure `μ = μ_{L,k}` on `ℝ` with `F(t) = ∫ cos(ωt) dμ(ω)`
  for `t ≥ 0`, and for every `w > 0`, if `(w - 𝓛) Y = e_k` then
  `⟨e_k, Y⟩ = ∫ w / (w² + ω²) dμ(ω)`.

The manuscript takes `k ≠ 0` (mod `2π`); the statement holds for every `n`. -/
def NoisePD : Prop :=
  ∀ (d L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 → 0 < L →
    ∀ J r : ℝ, 0 < r → ∀ n : ℤ,
      (∀ t : ℝ, (corrF L q J r (waveNumber L n) t).im = 0) ∧
      corrF L q J r (waveNumber L n) 0 = 1 ∧
      Continuous (fun t : ℝ => corrF L q J r (waveNumber L n) |t|) ∧
      (∀ (m : ℕ) (z : Fin m → ℂ) (t : Fin m → ℝ),
        0 ≤ (∑ i, ∑ j, z i * star (z j) * corrF L q J r (waveNumber L n) |t i - t j|).re ∧
        (∑ i, ∑ j, z i * star (z j) * corrF L q J r (waveNumber L n) |t i - t j|).im = 0) ∧
      ∃ μ : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure μ ∧
        μ.map (fun ω => -ω) = μ ∧
        (∀ t : ℝ, 0 ≤ t →
          corrF L q J r (waveNumber L n) t = ((∫ ω, Real.cos (ω * t) ∂μ : ℝ) : ℂ)) ∧
        ∀ w : ℝ, 0 < w → ∀ Y : Op d L,
          (w : ℂ) • Y - generator J r Y = wave L q (waveNumber L n) →
          ip (wave L q (waveNumber L n)) Y = ((∫ ω, w / (w ^ 2 + ω ^ 2) ∂μ : ℝ) : ℂ)

/-- **The rescaled frequency law tends to the Cauchy law** (thm:noise-diffusion, part (i),
ms l.3101), as a statement.

Fix `J` and `r > 0`. A frequency law of the correlation is a symmetric probability measure `μ`
on `ℝ` with `F_L(k, t) = ∫ cos(ωt) dμ(ω)` for `t ≥ 0`; by lem:noise-pd (`NoisePD`) it exists, and
it is unique, so it is the law `μ_{L,k}` of the manuscript. Rescaled by `𝒟κ²`, that is, as the
law of `ω / (𝒟κ²)`, it converges weakly to the Cauchy law `dy / (π (1 + y²))` as `κ → 0`,
uniformly in the ring length: for every bounded continuous `f` and every `ε > 0` there is
`κ₀ > 0` such that
`|∫ f(ω / (𝒟κ²)) dμ(ω) - ∫ f(y) dy / (π (1 + y²))| < ε`
whenever `κ < κ₀`, for every ring of `L` sites, every wave number `k = 2πn/L` with `L ∤ n` and
`2⌊1/κ⌋ + 2 < L` (the hypotheses of `NoiseDiffusion`), every number of colours, every nonzero
traceless Hermitian charge `q` and every frequency law `μ`. -/
def NoiseCauchyLimit : Prop :=
  ∀ J r : ℝ, 0 < r → ∀ f : ℝ → ℝ, Continuous f → (∃ M : ℝ, ∀ y, |f y| ≤ M) →
    ∀ ε : ℝ, 0 < ε → ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (d L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
    ∀ n : ℤ, ¬ (L : ℤ) ∣ n → 2 * ⌊1 / kappa (waveNumber L n)⌋₊ + 2 < L →
      kappa (waveNumber L n) < κ₀ →
      ∀ μ : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure μ →
        μ.map (fun ω => -ω) = μ →
        (∀ t : ℝ, 0 ≤ t →
          corrF L q J r (waveNumber L n) t = ((∫ ω, Real.cos (ω * t) ∂μ : ℝ) : ℂ)) →
        |(∫ ω, f (ω / (diffusionConstant J r * kappa (waveNumber L n) ^ 2)) ∂μ) -
          ∫ y, f y / (π * (1 + y ^ 2))| < ε

/-! ### Classical colour updates (thm:classical, ms l.3161) -/

/-- The translation `𝖲` of the ring acting on operators, `(𝖲 X)(w, w') = X(w ∘ ρ, w' ∘ ρ)` with
`ρ j = j + 1 (mod L)`. It maps the one-site operator `o` at the site `x` to `o` at `x + 1`. -/
def translate {d L : ℕ} (X : Op d L) : Op d L :=
  X.submatrix (fun w => w ∘ finRotate L) (fun w => w ∘ finRotate L)

/-- The diagonal action `X ↦ U^{⊗L} X (U^{⊗L})*` of a one-site matrix `U` on the operators of the
ring. -/
def diagAct {d L : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (X : Op d L) : Op d L :=
  (Matrix.of fun w w' : Config d L => ∏ j, U (w j) (w' j)) * X *
    (Matrix.of fun w w' : Config d L => ∏ j, U (w j) (w' j))ᴴ

/-- The series `e^{t𝓛} X = Σ_n (tⁿ/n!) 𝓛ⁿ X` of a linear map `𝓛` of the operators of the ring.
It converges for every real `t` (`Kpz.Noise.Classical`). -/
def linEvolution {d L : ℕ} (𝓛 : Op d L →ₗ[ℂ] Op d L) (t : ℝ) (X : Op d L) : Op d L :=
  ∑' n : ℕ, ((t ^ n / n.factorial : ℝ) : ℂ) • (𝓛 ^ n) X

/-- **Diagonal derivative forces a random walk** (thm:classical, ms l.3161), as a statement.

Let `𝓛` be a linear map of the operators of a ring of `L` sites with `d ≥ 2` colours such that
* `𝓛` commutes with the translation of the ring;
* `e^{t𝓛}` is positive (it maps positive semidefinite operators to positive semidefinite
  operators) and unital (`e^{t𝓛} 1 = 1`) for `t ≥ 0`;
* `𝓛` is covariant under the diagonal action `X ↦ U^{⊗L} X (U^{⊗L})*` of every `U ∈ SU(d)`;
* `𝓛 Q = 0` for the total charge `Q` of every traceless Hermitian one-site matrix.

Let `q` be a nonzero traceless Hermitian one-site matrix that is diagonal, and suppose that
`𝓛 q_{x₀}` is diagonal in the product basis for one site `x₀`. Then there are real `c_y`,
`y ∈ ℤ_L`, with `c_y ≥ 0` for `y ≠ 0` and `Σ_y c_y = 0`, such that
`𝓛 q'_x = Σ_y c_y q'_{x+y}` for every traceless one-site matrix `q'` and every site `x`.
Consequently `c_t(x) = τ(q_{x₀+x} e^{t𝓛} q_{x₀}) / χ` is the transition kernel of the
continuous-time random walk on the ring with jump rates `c_y`: it is real, `c_0(x) = δ_{x,0}`,
it solves the forward equation `d/dt c_t(x) = Σ_y c_y c_t(x - y)`, and for `t ≥ 0` it is
nonnegative with `Σ_x c_t(x) = 1`. If `𝓛 = i[H, ·]` is Hamiltonian, then `[H, q_x] = 0` for every
site `x`.

The manuscript takes `𝓛` of finite range on a ring longer than twice the range, and `x₀ = 0`.
The finite range is not needed on a ring: the jump rates are indexed by `ℤ_L`. The variance and
the central limit theorem of the walk lifted to `ℤ` are stated separately as `ClassicalWalkLift`. -/
def ClassicalWalk : Prop :=
  ∀ (d L : ℕ) (𝓛 : Op d L →ₗ[ℂ] Op d L), 2 ≤ d →
    (∀ X : Op d L, 𝓛 (translate X) = translate (𝓛 X)) →
    (∀ t : ℝ, 0 ≤ t → ∀ X : Op d L, X.PosSemidef → (linEvolution 𝓛 t X).PosSemidef) →
    (∀ t : ℝ, 0 ≤ t → linEvolution 𝓛 t 1 = 1) →
    (∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, ∀ X : Op d L,
      𝓛 (diagAct U X) = diagAct U (𝓛 X)) →
    (∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → trace q = 0 → 𝓛 (charge L q) = 0) →
    ∀ q : Matrix (Fin d) (Fin d) ℂ, q.IsDiag → qᴴ = q → trace q = 0 → q ≠ 0 →
    ∀ x₀ : Fin L, (𝓛 (siteOp x₀ q)).IsDiag →
    ∃ c : Fin L → ℝ, (∀ y : Fin L, y.val ≠ 0 → 0 ≤ c y) ∧ ∑ y, c y = 0 ∧
      (∀ q' : Matrix (Fin d) (Fin d) ℂ, trace q' = 0 → ∀ x : Fin L,
        𝓛 (siteOp x q') = ∑ y, (c y : ℂ) • siteOp (x + y) q') ∧
      (∃ K : ℝ → Fin L → ℝ,
        (∀ (t : ℝ) (x : Fin L),
          ntrace (siteOp (x₀ + x) q * linEvolution 𝓛 t (siteOp x₀ q)) /
            (susceptibility q : ℂ) = K t x) ∧
        (∀ x : Fin L, K 0 x = if x.val = 0 then 1 else 0) ∧
        (∀ (t : ℝ) (x : Fin L), HasDerivAt (fun s => K s x) (∑ y, c y * K t (x - y)) t) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x : Fin L, 0 ≤ K t x) ∧
        (∀ t : ℝ, ∑ x, K t x = 1)) ∧
      (∀ H : Op d L, (∀ X : Op d L, 𝓛 X = Complex.I • (H * X - X * H)) →
        ∀ x : Fin L, H * siteOp x q = siteOp x q * H)

/-- The site `x + z (mod L)` of the ring, for an integer displacement `z`. -/
def ringAdd {L : ℕ} (x : Fin L) (z : ℤ) : Fin L :=
  ⟨(((x : ℕ) + z) % (L : ℤ)).toNat, by
    have hL : (0 : ℤ) < L := by exact_mod_cast x.pos
    rw [Int.toNat_lt (Int.emod_nonneg _ hL.ne')]
    exact Int.emod_lt_of_pos _ hL⟩

/-- The operator `X` acts only on the sites in `S`: it commutes with every one-site operator on
every site outside `S`. Equivalently, `X` is an operator on the sites of `S` tensored with the
identity on the other sites. -/
def ActsOn {d L : ℕ} (S : Set (Fin L)) (X : Op d L) : Prop :=
  ∀ j ∉ S, ∀ o : Matrix (Fin d) (Fin d) ℂ, X * siteOp j o = siteOp j o * X

/-- **The walk lifted to `ℤ`** (thm:classical, ms l.3161, the clause on the lift of the walk),
as a statement.

Assume the hypotheses of `ClassicalWalk`, and suppose moreover that `𝓛 q_{x₀}` acts only on the
window of sites `x₀ + z`, `|z| ≤ R`, where `2R < L` (the manuscript's finite range on a ring
longer than twice the range). Then the jump rates lift to integer displacements: there are real
`c_z`, `z ∈ ℤ`, vanishing for `|z| > R`, with `c_z ≥ 0` for `z ≠ 0` and `Σ_z c_z = 0`, such that
`𝓛 q'_x = Σ_{|z| ≤ R} c_z q'_{x+z}` for every traceless one-site matrix `q'` and every site `x`.
The continuous-time random walk on `ℤ` with jump rates `c_z` has transition probabilities
`P_t(z)` (from `0` to `z`):
* `P_0 = δ_0`, and `P` solves the forward equation `d/dt P_t(z) = Σ_y c_y P_t(z - y)`;
* for `t ≥ 0`, `P_t` is nonnegative with total mass one;
* it projects to the walk on the ring: `Σ_{z : x₀ + z = y} P_t(z) = τ(q_y e^{t𝓛} q_{x₀}) / χ`
  for every site `y` and every real `t`;
* for `t ≥ 0` its mean is `t m` and its variance is `t σ²`, where `m = Σ_y y c_y` and
  `σ² = Σ_y y² c_y`;
* if some `c_y > 0`, then `(X_t - t m) / √t` converges in law to the centred Gaussian of
  variance `σ²`: for every bounded continuous `f`,
  `Σ_z P_t(z) f((z - t m) / √t) → ∫ f(u) e^{-u²/(2σ²)} du / √(2πσ²)` as `t → ∞`.

The finite range enters only through `𝓛 q_{x₀}`. -/
def ClassicalWalkLift : Prop :=
  ∀ (d L : ℕ) (𝓛 : Op d L →ₗ[ℂ] Op d L), 2 ≤ d →
    (∀ X : Op d L, 𝓛 (translate X) = translate (𝓛 X)) →
    (∀ t : ℝ, 0 ≤ t → ∀ X : Op d L, X.PosSemidef → (linEvolution 𝓛 t X).PosSemidef) →
    (∀ t : ℝ, 0 ≤ t → linEvolution 𝓛 t 1 = 1) →
    (∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, ∀ X : Op d L,
      𝓛 (diagAct U X) = diagAct U (𝓛 X)) →
    (∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → trace q = 0 → 𝓛 (charge L q) = 0) →
    ∀ q : Matrix (Fin d) (Fin d) ℂ, q.IsDiag → qᴴ = q → trace q = 0 → q ≠ 0 →
    ∀ x₀ : Fin L, (𝓛 (siteOp x₀ q)).IsDiag →
    ∀ R : ℕ, 2 * R < L →
    ActsOn {j | ∃ z : ℤ, |z| ≤ (R : ℤ) ∧ ringAdd x₀ z = j} (𝓛 (siteOp x₀ q)) →
    ∃ c : ℤ → ℝ, (∀ z : ℤ, (R : ℤ) < |z| → c z = 0) ∧ (∀ z : ℤ, z ≠ 0 → 0 ≤ c z) ∧
      ∑ z ∈ Finset.Icc (-(R : ℤ)) R, c z = 0 ∧
      (∀ q' : Matrix (Fin d) (Fin d) ℂ, trace q' = 0 → ∀ x : Fin L,
        𝓛 (siteOp x q') = ∑ z ∈ Finset.Icc (-(R : ℤ)) R, (c z : ℂ) • siteOp (ringAdd x z) q') ∧
      ∃ P : ℝ → ℤ → ℝ,
        (∀ z : ℤ, P 0 z = if z = 0 then 1 else 0) ∧
        (∀ (t : ℝ) (z : ℤ), HasDerivAt (fun s => P s z)
          (∑ y ∈ Finset.Icc (-(R : ℤ)) R, c y * P t (z - y)) t) ∧
        (∀ t : ℝ, 0 ≤ t → (∀ z : ℤ, 0 ≤ P t z) ∧ HasSum (P t) 1) ∧
        (∀ (t : ℝ) (y : Fin L),
          HasSum (fun z : ℤ => if ringAdd x₀ z = y then (P t z : ℂ) else 0)
            (ntrace (siteOp y q * linEvolution 𝓛 t (siteOp x₀ q)) / (susceptibility q : ℂ))) ∧
        (∀ t : ℝ, 0 ≤ t →
          HasSum (fun z : ℤ => (z : ℝ) * P t z)
            (t * ∑ y ∈ Finset.Icc (-(R : ℤ)) R, (y : ℝ) * c y) ∧
          HasSum (fun z : ℤ =>
              ((z : ℝ) - t * ∑ y ∈ Finset.Icc (-(R : ℤ)) R, (y : ℝ) * c y) ^ 2 * P t z)
            (t * ∑ y ∈ Finset.Icc (-(R : ℤ)) R, (y : ℝ) ^ 2 * c y)) ∧
        ((∃ z : ℤ, 0 < c z) → ∀ f : ℝ → ℝ, Continuous f → (∃ M : ℝ, ∀ u, |f u| ≤ M) →
          Filter.Tendsto (fun t : ℝ => ∑' z : ℤ, P t z *
              f (((z : ℝ) - t * ∑ y ∈ Finset.Icc (-(R : ℤ)) R, (y : ℝ) * c y) / Real.sqrt t))
            Filter.atTop
            (nhds (∫ u : ℝ, f u *
              Real.exp (-u ^ 2 / (2 * ∑ y ∈ Finset.Icc (-(R : ℤ)) R, (y : ℝ) ^ 2 * c y)) /
                Real.sqrt (2 * π * ∑ y ∈ Finset.Icc (-(R : ℤ)) R, (y : ℝ) ^ 2 * c y))))

end Kpz.Noise
