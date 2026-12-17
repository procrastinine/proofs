import Kpz.ThermalVertex.Application
import Kpz.ThermalVertex.SpectralFresh

/-!
# Stability of the physical response under small rapidity shifts

At any fixed register size the set of rapidities to avoid is finite.
It can be avoided in the interval (Λs, 2Λs). Rescaling back to Λ costs
at most a factor eight in the estimates used for the response.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {s : ℕ} {Λ B t u c C K : ℝ} {v : Fin N → ℝ}

open Filter Kpz.ThermalRegister
variable [NeZero d] {Λ' : ℝ}

theorem Good.rescale (H : Good V v A R s Λ' B) (hΛ : 1 ≤ Λ)
    (hl : Λ ≤ Λ') (hu : Λ' ≤ 2*Λ) :
    Good V v A R s Λ (8*B) := by
  have hB := H.bound
  have hb : B ≤ 8*B := le_mul_of_one_le_left (zero_lt_one.trans_le hB).le (by norm_num)
  have hL := hΛ.trans hl
  refine ⟨hB.trans hb,H.spin.trans (by gcongr),?_,?_,?_⟩
  · have hx := H.loss
    have hn : 0 ≤ 2 * SpinInput.variance A v :=
      nonneg_of_mul_nonneg_left (le_trans (by positivity) hx) (zero_lt_one.trans_le hB)
    exact le_trans (by gcongr) (hx.trans (mul_le_mul_of_nonneg_left hb hn))
  · obtain ⟨z,hz,h⟩ := H.singleton
    have hn := (pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)).le
    refine ⟨z,hz,h.trans (mul_le_mul_of_nonneg_right ?_ hn)⟩
    calc
      _ ≤ B * (2*Λ*s)^2 := by gcongr
      _ = 4*B * (Λ*s)^2 := by ring
      _ ≤ _ := by gcongr; norm_num
  obtain ⟨a,b,E,hl',hu',he,hsw⟩ := H.pair
  refine ⟨a,b,E,?_,?_,?_,hsw⟩
  · have hx : |Λ'^3*s*b| ≤ 8*|Λ^3*s*b| := by
      simp only [abs_mul,abs_pow,abs_of_pos (zero_lt_one.trans_le hΛ),
        abs_of_pos (zero_lt_one.trans_le hL)]
      calc
        _ ≤ (2*Λ)^3 * |(s:ℝ)| * |b| := by gcongr
        _ = _ := by ring
    rw [_root_.mul_inv_rev]
    linarith only [hl'.trans hx]
  · refine le_trans ?_ (hu'.trans hb)
    simp only [abs_mul,abs_pow,abs_of_pos (zero_lt_one.trans_le hΛ),
      abs_of_pos (zero_lt_one.trans_le hL)]
    gcongr
  · rcases le_total E 0 with hn|hn
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans
        (zero_lt_one.trans_le (hB.trans hb)).le
    exact le_trans (by gcongr) (he.trans hb)

theorem avoid {r : ℝ} {p : ℝ → Prop} (hp : ∀ᶠ x in cofinite, p x)
    (hr : 0 < r) (hΛ : 1 ≤ Λ) :
    ∃ Λ' : ℝ, Λ ≤ Λ' ∧ Λ' ≤ 2*Λ ∧ p (Λ'*r) := by
  obtain ⟨x,⟨hl,hu⟩,hx⟩ := (Set.Ioo_infinite
    (mul_lt_mul_of_pos_right (show Λ < 2*Λ by linarith) hr)).exists_notMem_finite
    (eventually_cofinite.mp hp)
  exact ⟨x/r,(le_div_iff₀ hr).mpr hl.le,(div_le_iff₀ hr).mpr hu.le,
    by rw [div_mul_cancel₀ _ hr.ne']; exact not_not.mp hx⟩

variable {η : Bond d} {β : ℝ}

/-- Use the absorption criterion only after the size has been fixed. -/
theorem select_gate (R : ℝ → Gate α d) (hf : ∀ᶠ u in cofinite, Fresh η β (R u))
    (hs : 1 ≤ s) (hΛ : 1 ≤ Λ)
    (h : ∀ Λ' : ℝ, Λ ≤ Λ' → Λ' ≤ 2*Λ →
      Nonempty (Train η (R (Λ'*s))) ∧ Nonempty (SpinInput η V v A (R (Λ'*s))) ∧
      Good V v A (R (Λ'*s)) s Λ' B) :
    ∃ R : Gate α d, Nonempty (Train η R) ∧ Fresh η β R ∧
      Nonempty (SpinInput η V v A R) ∧ Good V v A R s Λ (8*B) := by
  obtain ⟨Λ',hl,hu,hf'⟩ := avoid hf (by exact_mod_cast hs : 0 < (s:ℝ)) hΛ
  obtain ⟨ht,hx,hg⟩ := h Λ' hl hu
  exact ⟨R _,ht,hf',hx,hg.rescale hΛ hl hu⟩

/-- Uniform control of the fast row along the ray u = Λs. The size
parameter only compares the generator norm and its variance. -/
def UniformGate (V : Rep G (Fin d)) (v : Fin N → ℝ) (K c : ℝ) : Prop :=
  ∃ B L : ℝ, 1 ≤ B ∧ 1 ≤ L ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
      (A : Rep G α) (R : Gate α d) (s : ℕ) (Λ : ℝ),
      1 ≤ s → L ≤ Λ → (∀ b, ‖A.T b‖ ≤ K*s) → c*(K*s)^2 ≤ A.cT →
      Nonempty (LaxData.Sectors A.T) → GateAt A V (Λ*s) R.R → Good V v A R s Λ B

end Kpz.ThermalVertex
