import Kpz.Fibre.Ward

/-!
# The measure-level fields of `LChain` for a general bond

`GenChainData ι I S ct` lists, with the statements of `Kpz.LaxChain.LChain`
(`Kpz/LaxChain/Interface.lean`), the fields `S_prob`, `I_univ` (`I_k(ℝ) = ι`), `ward`, `extend`,
`m1_cont`, `ct_summable`, `ct_sum` and `fourier`: the fields that are statements about the
measures `I_k`, `S_k` and the correlations `c_t(x)` alone.

`Bond.chainData` proves all of them for the chain with site `ℂ^d` and an arbitrary Hermitian
nearest-neighbour bond `η` conserving a Hermitian, traceless, nonzero one-site charge `q`, with
`I = η.Ik q`, `S = η.Sk q`, `ct = η.ct q` and `ι = η.iota q = τ(j²)/χ` (lem:lf-current;
lem:ward in the form of the proof of thm:lax-family). Bochner's and Lévy's theorems enter as
the proved theorems `Kpz.Inputs.bochner`, `Kpz.Inputs.levy`.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Lax
open scoped ENNReal

namespace Kpz.Fibre

/-- The fields of `Kpz.LaxChain.LChain` that are statements about the measures `I_k`, `S_k`
and the correlations `c_t(x)` alone, with the field names and statements of
`Kpz/LaxChain/Interface.lean` (`ι` stands for `c.ι`). -/
structure GenChainData (ι : ℝ) (I S : ℝ → Measure ℝ) (ct : ℝ → ℤ → ℝ) : Prop where
  /-- lem:ward: `S_k(ℝ) = 1`. -/
  S_prob : ∀ k, IsProbabilityMeasure (S k)
  /-- lem:ward for a Lax family (proof of thm:lax-family): `I_k(ℝ) = ι`. -/
  I_univ : ∀ k, I k Set.univ = ENNReal.ofReal ι
  /-- eq:ward: `ω² dS_k = D_k² dI_k` for every `k`. -/
  ward : ∀ k, (S k).withDensity (fun ω => ENNReal.ofReal (ω ^ 2))
    = ENNReal.ofReal (Dk k ^ 2) • I k
  /-- lem:measures-everywhere, last sentence, for `B = 𝗑`. -/
  extend : ∀ (U : Set ℝ) (g : ℝ≥0∞), IsOpen U → (∀ᵐ k, I k U ≤ g) → ∀ k, I k U ≤ g
  /-- Proof of thm:floor: `m_1` is continuous in `k`. -/
  m1_cont : Continuous fun k => m1 (S k)
  /-- lem:symmetries: `Σ_x (1 + x²)|c_t(x)| < ∞`. -/
  ct_summable : ∀ t, Summable fun x : ℤ => (1 + (x : ℝ) ^ 2) * |ct t x|
  /-- lem:symmetries: `Σ_x c_t(x) = 1`. -/
  ct_sum : ∀ t, ∑' x : ℤ, ct t x = 1
  /-- lem:ward, real part: `∫ cos(ωt) dS_k = Σ_x cos(kx) c_t(x)`. -/
  fourier : ∀ k t, ∫ ω, Real.cos (ω * t) ∂(S k) = ∑' x : ℤ, Real.cos (k * x) * ct t x

end Kpz.Fibre

namespace Kpz.Setting

open Kpz.Fibre Kpz.Rows

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- **The measure-level part of the proof of thm:lax-family**: for every Hermitian bond `η` conserving a Hermitian, traceless,
nonzero charge `q`, the measures `I_k = μ^𝗑_k`, `S_k = μ^e_k` and the correlations
`c_t(x) = Re⟨q_x, U_t q_0⟩/χ` of the infinite chain satisfy every measure-level field of
`LChain`, with `ι = τ(j²)/χ`. -/
theorem Bond.chainData (η : Bond d) (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) : GenChainData (η.iota q) (η.Ik q) (η.Sk q) (η.ct q) where
  S_prob := η.Sk_prob hqH hq0 hq
  I_univ := η.Ik_univ hc hqH hq0
  ward := η.Sk_ward hc hqH hq0 hq
  extend := η.Ik_extend hc hqH hq0
  m1_cont := η.Sk_m1_cont hc hqH hq0 hq
  ct_summable := η.ct_summable hq
  ct_sum := η.ct_sum hc hqH hq0 hq
  fourier := η.Sk_fourier hqH hq0 hq

end Kpz.Setting
