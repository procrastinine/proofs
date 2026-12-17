import Kpz.ThermalCurrent.VertexLaurentSample

/-!
# Erasure on a fixed physical interval for every quadratic ladder

At any positive Casimir eigenvalue, repeated crossing with the fresh
register gives geometric decay down to any prescribed power of the
relative width. Earlier levels can repeat, and only their sum of
squared relative widths occurs in the estimate.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

open Kpz.ThermalRegister
open Quadratic

variable {τ ε : Scale I} {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {t : I} {ι : Type} [Fintype ι] [DecidableEq ι]


open ShortRoot Filter

variable [NeZero d]

/-- The constants are uniform in the earlier list, the new width and
the repetition number. The hypothesis on the earlier widths counts
every occurrence, including repeated registers of the same width. -/
theorem erasure (T : Ladder V h) (Q : RationalSquare V)
    (hN : 0 < N)
    {χ : ℝ} (hχ : 0 < χ) (hp : 0 < p) (m : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
      ∀ l : List ℕ, (∀ s ∈ l, 1 ≤ s) → ∀ t : ℕ, 1 ≤ t →
      ∀ e : ℝ, 0 < e → e ≤ 1 → mass l t ≤ e^2 →
      ∀ X : Mat (Cfg d m), physicalLap (generators V m) X = (χ:ℂ) • X → ∀ n : ℕ,
      normalizedHS ((observe (crossing T Q u l t)
        (((T.register t).gate (u*t)).Ug (r:=m)) ^ n)
          (siteHom (Carrier T l) _ X)) ≤ coeffCost X * (C * (q^n + e^p)) := by
  obtain ⟨D,hD,hs⟩ := Sample.estimate T Q hN hχ hp m
  let g := χ / (4*N)
  have hg : 0 < g := by unfold g; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop g,
    eventually_ge_atTop (D/(g/4)),eventually_ge_atTop (Source.generatorCost V h^2 * χ)]
    with u hu ha hb hc
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have h₁ : D * u⁻¹ ≤ g/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hu₀,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hb
  have h₂ : u⁻¹ * (Source.generatorCost V h^2 * χ) ≤ 1 := by
    rw [mul_comm,← div_eq_mul_inv,div_le_one hu₀]
    exact hc
  have h₃ : g * (u⁻¹)^2 ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
    exact ha.trans (by nlinarith)
  have h₄ : 0 < D := zero_lt_one.trans_le hD
  refine ⟨(D+8*D/(g*(u⁻¹)^2))^p,1-g*(u⁻¹)^2/2,by positivity,by linarith,
    sub_lt_self _ (by positivity),?_⟩
  exact fun l hl t ht e he he' he'' X hX n =>
    hs ⟨u,hu,l,hl,t,ht,e,he,he',he''⟩ h₁ h₂ X hX n

end Kpz.ThermalCurrent.Laurent
