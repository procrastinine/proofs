import Kpz.Fluctuation.Reach
import Kpz.ThermalState.Order

/-!
# Regularized inverses preserve approximation

For a uniformly bounded positive matrix the regularized inverse
is the fixed point of an affine contraction. Its contraction ratio
depends only on the regularization and the uniform bound.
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

open scoped MatrixOrder ComplexOrder

variable {X Y : Window d L}

omit [NeZero d] in
lemma Controlled.add (h : Controlled X) (g : Controlled Y) :
    Controlled (fun N => X N + Y N) := by
  obtain ⟨a,ha,hA⟩ := h
  obtain ⟨b,hb,hB⟩ := g
  exact ⟨a+b,by positivity,(hA.and hB).mono fun _ h => (norm_add_le _ _).trans (add_le_add h.1 h.2)⟩

omit [NeZero d] in
lemma Controlled.mul (h : Controlled X) (g : Controlled Y) :
    Controlled (fun N => X N * Y N) := by
  obtain ⟨a,ha,hA⟩ := h
  obtain ⟨b,hb,hB⟩ := g
  exact ⟨a*b,by positivity,(hA.and hB).mono fun _ h =>
    (norm_mul_le _ _).trans (mul_le_mul h.1 h.2 (norm_nonneg _) ha.le)⟩

omit [NeZero d] in
lemma Controlled.adj (h : Controlled X) : Controlled (fun N => (X N)ᴴ) := by
  obtain ⟨a,ha,hA⟩ := h
  exact ⟨a,ha,hA.mono fun N h => by rwa [Matrix.l2_opNorm_conjTranspose]⟩

omit [NeZero d] in
lemma controlled_sum {ι : Type} (s : Finset ι) {F : ι → Window d L}
    (h : ∀ i ∈ s, Controlled (F i)) : Controlled (fun N => ∑ i ∈ s, F i N) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1,one_pos,Eventually.of_forall fun _ => by simp⟩
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

variable {ε : ℝ}

omit [Nonempty α] in
lemma fixed_weight (H : Mat α) (hh : H.PosSemidef) (he : 0 < ε) {b : ℝ} (hb : 0 < b) :
    Estimate.weight H ε = (((b+ε)⁻¹:ℝ):ℂ) • (1 : Mat α) +
      (((b+ε)⁻¹:ℝ):ℂ) • ((b:ℂ) • 1 - H) * Estimate.weight H ε := by
  have h₁ := Estimate.right hh he
  have h₂ : (1 : Mat α) + ((b:ℂ) • 1 - H) * Estimate.weight H ε =
      ((b+ε:ℝ):ℂ) • Estimate.weight H ε := by
    have h₃ := h₁
    rw [Estimate.regular,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul] at h₃
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Complex.ofReal_add,add_smul]
    linear_combination (norm := module) -h₃
  rw [Matrix.smul_mul,← smul_add,h₂,Complex.ofReal_inv,inv_smul_smul₀]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

lemma weight_reachable (h : Reach X) (hc : Controlled X)
    (hp : ∀ N, (X N).PosSemidef) (he : 0 < ε) :
    Controlled (fun N => Estimate.weight (X N) ε) ∧
      Reach (fun N => Estimate.weight (X N) ε) := by
  obtain ⟨b,hb,hB⟩ := hc
  let c : ℂ := ((b+ε)⁻¹:ℝ)
  have hn : ‖c‖ = (b+ε)⁻¹ := by
    rw [show c = (((b+ε)⁻¹:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine reach_fixed (reach_one.smul c) (((reach_one.smul (b:ℂ)).sub h).smul c)
    (r:=(b+ε)⁻¹*b) (b:=(b+ε)⁻¹) (by positivity) ?_ ?_ ?_
    (Eventually.of_forall fun N => fixed_weight _ (hp N) he hb)
  · rw [inv_mul_lt_iff₀ (by positivity),mul_one]
    exact lt_add_of_pos_right _ he
  · exact Eventually.of_forall fun _ => by rw [norm_smul,hn,norm_one,mul_one]
  filter_upwards [hB] with N hN
  rw [norm_smul,hn,Complex.coe_smul]
  have h₀ : 0 ≤ X N := Matrix.nonneg_iff_posSemidef.mpr (hp N)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Kpz.ThermalState.norm_of_upper
    (sub_nonneg.mpr (Kpz.ThermalState.upper_of_norm (hp N).isHermitian.eq hN))
    hb.le (sub_le_self _ h₀)

end Kpz.Fluctuation
