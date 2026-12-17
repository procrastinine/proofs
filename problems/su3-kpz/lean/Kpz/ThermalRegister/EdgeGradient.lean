import Kpz.ThermalRegister.FrameTransfer
import Kpz.ThermalCurrent.VertexGradientGap
import Kpz.ThermalRegister.SpinPenalty

/-!
# Gradient bounds with repeated grades

A uniform estimate on commutators with the sector frames controls
derivatives of arbitrary invariant spectral projections. This
permits several tensor summands at one grade.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]
  {Γ : LongRoots I L} {δ : J → L → ℝ} {β : K → L → ℝ}
  {ω ρ ρ₀ : L → ℝ} {W : Matrix α α ℂ} {k : ℝ}

variable (D : LeviBranch A B x s Γ δ ω ρ₀ R)
  (hω : x ⬝ᵥ x = ω ⬝ᵥ ω) (hg : ∀ i, Γ.γ i ⬝ᵥ ω = 1)
  (hb : IsAdjoint B) (hw : B.act x*B.act x*B.act x=B.act x)
  (hr : ρ₀ ⬝ᵥ ω = 0) (hl : WeightLine A s x H)

variable {M : Type} [Fintype M] {P : PairSpectrum A S.V M}

def spread (N : ℕ) : ℝ := max 1 (4*(N:ℝ)*(16*slope N))

lemma spread_one (N : ℕ) : 1 ≤ spread N := le_max_left _ _

lemma adjusted {r C u v : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ C) (hv : 0 ≤ v)
    (h : s^2*u ≤ C*r*v) :
    (s/(2*r))^2 * u ≤ C*v := by
  have hr' := zero_lt_one.trans_le hr
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hs : r ≤ (2*r)^2 := by nlinarith
  linarith only [h,mul_le_mul_of_nonneg_right hs (mul_nonneg hc hv)]

include D hω hg hb hw hr hl in
theorem edge_gradient (P : PairSpectrum A S.V M)
    (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (ha : 0 < N*A.cT) (ht : ∀ X, degree A s x * X = 0 → H * X = X)
    (hs : 0 < s) (hs' : 4*leviRadius Γ ρ₀ ≤ s) (hc : (x ⬝ᵥ x)*s^2 ≤ N*A.cT)
    (he' : ∀ j, j≠0 → 1 ≤ e j) :
    GradientBound P (s/(2*spread N)) := by
  have hh := frame_control D hω hg hb hw hr hl (Sec:=Sec) (e:=e)
  have hK : 0 ≤ 16*slope N := by linarith [slope_bound N]
  obtain ⟨h₁,h₂⟩ := gradient_gap P he hK (s:=s)
    (fun i Y => hh i he ha ht hs hs' hc he' Y)
  exact ⟨fun Y => adjusted (spread_one N) (by norm_num) (sq_nonneg _) (h₁ Y),
    fun {z} hz Y => adjusted (spread_one N) (by norm_num) (sq_nonneg _) (h₂ hz Y)⟩

lemma EdgeGaps.controlled {C L₀ : ℝ} (E : EdgeGaps P s C L₀)
    (h : GradientBound P (s/(2*spread N))) :
    SiteGaps P s C (L₀*spread N) (spread N) := by
  refine ⟨E.edge,spread_one N,h,?_⟩
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) E.size 4)
    (pow_le_pow_right₀ (spread_one N) (by norm_num)) (sq_nonneg _) (by positivity)

end Casimir

end Kpz.ThermalRegister
