import Kpz.Fluctuation.Multipliers
import Kpz.Fluctuation.ExpApprox

/-!
# Exponentiating bounded multipliers

The exponential series converges uniformly on a ball. The same
tail bound thus works for the entire sequence of spectral factors.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open MeasureTheory ProbabilityTheory Kpz.Transport Kpz.Fibre Kpz.Profile.Cut
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {q Q : Mat (Fin d)} {D : ChargeSpectrum Q κ} {f g : ℕ → ℝ × Ω → ℂ}
  {X Y Z : ℕ → Hs d}

namespace Preserves

theorem uniform (hd : Function.Surjective D.transform)
    (hm : ∀ N, Measurable (f N)) {B : ℝ} (hb : ∀ N p, ‖f N p‖ ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Preserves D g ∧
      ∀ᶠ N in atTop, ∀ p, ‖f N p - g N p‖ ≤ ε) : Preserves D f := by
  intro X hx hX
  obtain ⟨Y,hy,hY⟩ := multiplier_exists hd hm hb X
  refine ⟨Y,hy,Strong.close fun ε hε => ?_,hY⟩
  obtain ⟨C,hC,hb⟩ := hX.bound
  obtain ⟨g,hg,he⟩ := h (ε/(2*C)) (by positivity)
  obtain ⟨Z,hz,hZ,hh⟩ := hg X hx hX
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hb,he] with N hn hN
  refine (multiplier_distance hy hz hY hh N hN).trans_lt ?_
  rw [coefficient_norm (hx N)]
  exact (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ ε/(2*C))).trans_lt
    (by field_simp; linarith)

theorem exp (hf : Preserves D f) (hd : Function.Surjective D.transform)
    (hm : ∀ N, Measurable (f N)) {B : ℝ} (hb : ∀ N p, ‖f N p‖ ≤ B) :
    Preserves D (fun N p => Complex.exp (f N p)) := by
  refine uniform hd (fun N => (hm N).cexp) (B := Real.exp B) (fun N p => ?_)
    (fun ε hε => ?_)
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hb N p))
  let err := fun j : ℕ => ‖(j.factorial:ℂ)⁻¹ • (B:ℂ)^j‖
  obtain ⟨k,hk⟩ := ((tendsto_sum_nat_add err).eventually (gt_mem_nhds hε)).exists
  refine ⟨_,Preserves.sum (range k)
    (F := fun j N p => (j.factorial:ℂ)⁻¹ * (f N p)^j)
    (fun j _ => (const _ _).mul (hf.pow j)),.of_forall fun N p => ?_⟩
  rw [Complex.exp_eq_exp_ℂ]
  exact (exp_tail (hb N p) k).trans hk.le

end Preserves

end Kpz.Fluctuation
