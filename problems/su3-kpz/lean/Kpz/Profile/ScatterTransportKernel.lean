import Kpz.Profile.ScatterChargeKernel
import Kpz.Profile.ScatterAnalyticCut

/-!
# Finite-dimensional formula for the transported charge

For Hermitian traceless one-site observables, the two-parameter
kernel is a sum of rational one-site terms and a pairing on the two
rectangular registers. This formula extends the normalized charge as
well, using the same scalar normalization as the charge vector.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d : ℕ} [NeZero d]
  {G : Gate ι d} {H : Gate κ d}
  {Q : Matrix ι ι ℂ} {P : Matrix κ κ ℂ} {q : Matrix (Fin d) (Fin d) ℂ}
  {lam mu : ℂ}

theorem mixed_transport (h : G.ChargeGate Q q lam) (h' : H.ChargeGate P q mu)
    (hh : q.IsHermitian) (ht : trace q = 0) :
    ⟪G.Trow (qv q 0), H.Trow (qv q 0)⟫_ℂ =
      (chi q : ℂ) - (1 - conj lam) * conj (tauA (Q * Q)) - (1 - mu) * tauA (P * P) +
        (2 - conj lam - mu) * ⟪G.bn Q 0, H.bn P 0⟫_ℂ := by
  have h₀ : ⟪G.bn Q 0, qv q 0⟫_ℂ = (1-conj lam) * conj (tauA (Q * Q)) := by
    rw [← inner_conj_symm, charge_current_overlap h hh ht, map_mul, map_sub, map_one]
  have h₁ : ⟪G.bn Q (-1), qv q 0⟫_ℂ = 0 := by
    rw [← inner_conj_symm, charge_previous_overlap h ht, map_zero]
  have h₂ : ⟪G.bn Q 0, H.bn P (-1)⟫_ℂ = conj lam * ⟪G.bn Q 0, H.bn P 0⟫_ℂ := by
    rw [← inner_conj_symm, displaced_cut_pair h H P, map_mul, inner_conj_symm]
  rw [G.Trow_qv h, H.Trow_qv h', zero_sub]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_qv_qv_self hh.eq, h₀, h₁, h₂, charge_current_overlap h' hh ht,
    charge_previous_overlap h' ht, previous_cut_pair, displaced_cut_pair h' G Q]
  ring

namespace RectangleModule

variable {n a s : ℕ} (R : RectangleModule ι d a s)
  (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S) (ha₀ : 1 ≤ a) (ha : a < d)

def siteLoss (S : Kpz.LaxFamily.Setting n d) (a s : ℕ) (u : ℂ) :=
  ((2^2 * S.V.cT * S.𝔤.Cadj / 2 : ℝ) : ℂ) / (u^2 + (halfWidth a s : ℂ)^2)

lemma siteLoss_real (u : ℝ) : siteLoss S a s u =
    ((2^2 * S.V.cT * S.𝔤.Cadj / 2 / (u^2 + halfWidth a s ^ 2) : ℝ) : ℂ) := by
  simp only [siteLoss, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow]

lemma charge_loss (hh : q.IsHermitian) (ht : trace q = 0) (u : ℝ) :
    (R.realGate S hS ha.le ha₀ u).ChargeGate (R.action q) q (1 - siteLoss S a s u) := by
  obtain ⟨y,rfl⟩ := exists_site_charge hS hh ht
  rw [siteLoss_real, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact R.realGate_charge S hS ha.le ha₀ u y

def rawKernel (q : Matrix (Fin d) (Fin d) ℂ) (u v : ℂ) :=
  let Q := R.action q
  (chi q : ℂ) - siteLoss S a s u * conj (tauA (Q * Q)) - siteLoss S a s v * tauA (Q * Q) +
    (siteLoss S a s u + siteLoss S a s v) * R.holomorphicPair ha₀ ha q u v

def chargeKernel (q : Matrix (Fin d) (Fin d) ℂ) (u v : ℂ) :=
  let c : ℂ := (Real.sqrt (chi q) : ℂ)⁻¹
  conj c * (c * R.rawKernel S ha₀ ha q u v)

include hS in
theorem rawKernel_real (hh : q.IsHermitian) (ht : trace q = 0) (u v : ℝ) :
    R.rawKernel S ha₀ ha q u v = ⟪(R.realGate S hS ha.le ha₀ u).Trow (qv q 0),
      (R.realGate S hS ha.le ha₀ v).Trow (qv q 0)⟫_ℂ := by
  rw [mixed_transport (R.charge_loss S hS ha₀ ha hh ht u) (R.charge_loss S hS ha₀ ha hh ht v)
      hh ht, R.cut_pair S hS ha₀ ha hh ht, rawKernel, map_sub, map_one,
      siteLoss_real, Complex.conj_ofReal]
  ring

include hS in
theorem chargeKernel_real (hh : q.IsHermitian) (ht : trace q = 0) (u v : ℝ) :
    R.chargeKernel S ha₀ ha q u v = ⟪(R.realGate S hS ha.le ha₀ u).Trow (ev q),
      (R.realGate S hS ha.le ha₀ v).Trow (ev q)⟫_ℂ := by
  rw [chargeKernel, R.rawKernel_real S hS ha₀ ha hh ht, ev, map_smul, map_smul,
    inner_smul_left, inner_smul_right]

end RectangleModule

end Kpz.Profile.Scatter
