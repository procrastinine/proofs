import Kpz.ThermalCurrent.LaxCut
import Kpz.ThermalTransport.RegisterMoment

/-!
# A finite initial segment of an arbitrary family of thermal cuts

For a fixed gate the register observable is a sum of local terms with
a summable first moment. This suffices for a uniform packet bound at
that gate. No spin sector or formula for the singleton is needed.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}


open Filter Topology Kpz.ThermalTransport

variable [NeZero d] [Nonempty α] {η : Bond d} {β : ℝ} {g : GibbsLimit η β}
    {q : One d} {R : Gate α d} {Q : Matrix α α ℂ} {C : g.PhysicalCut q}

set_option maxHeartbeats 520000 in
theorem Realizes.packet_fixed (h : Realizes R Q C) (hp : 0 < g.susceptibility q)
    (hs : Summable (weightedStep η β R)) :
    ∃ B : ℝ, ∀ k W, ‖g.equilibrium.packet k W C.b‖ ≤ B := by
  let a : ℂ := (Real.sqrt (g.susceptibility q):ℂ)
  let A := chargeSeed R Q
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have ht : Tendsto (fun k => g.form.embed (projection R 0 A k)) atTop (𝓝 (a • C.b)) := by
    have hT := (tendsto_const_nhds (x := a)).smul h.spin
    simp only [Complex.ofReal_inv] at hT
    change Tendsto (fun k => a • a⁻¹ • g.form.embed (finiteRegister R Q k))
      atTop (𝓝 (a • C.b)) at hT
    simpa only [A,projection_register,smul_smul, mul_inv_cancel₀ ha, one_smul] using hT
  let y := g.form.embed (projection R 0 A 1)
  let B := g.packetFactor (0+2) * ‖A‖ * registerTail η β R 0 + g.packetFactor (1+0) * ‖y‖
  refine ⟨B / ‖a‖,fun k W => ?_⟩
  rw [le_div_iff₀ (norm_pos_iff.mpr ha),mul_comm,← norm_smul,← map_smul]
  have hb := g.projection_packet (r := 0) (A := A) hs ht 0 k W
  rw [map_sub] at hb
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hb
    (g.packet_of_supported (projection_support (r := 0) R A 1) k W))

/-- A loss bound for all sufficiently large widths can be extended to
every positive width. No change of width in a product is required. -/
theorem packet_prefix {X : ℕ → ℝ → ℕ → ℝ} {B : ℝ}
    (hi : ∀ s : ℕ, 1 ≤ s → ∃ K, ∀ k W, X s k W ≤ K)
    (hb : ∀ᶠ s : ℕ in atTop, ∀ k W, X s k W ≤ B*(s:ℝ)^2) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℕ, 1 ≤ s → ∀ k W, X s k W ≤ D*(s:ℝ)^2 := by
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 hb
  choose! K hK using hi
  let D := max 1 (max B (∑ s ∈ range s₀, |K s|))
  have hd : 1 ≤ D := le_max_left ..
  refine ⟨D,zero_lt_one.trans_le hd,fun s hs k W => ?_⟩
  by_cases hh : s₀ ≤ s
  · exact (hs₀ s hh k W).trans (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) (sq_nonneg _))
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hsum := single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (lt_of_not_ge hh))
  exact (hK s hs k W).trans ((le_abs_self _).trans (hsum.trans
    (((le_max_right ..).trans (le_max_right ..)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hd) (one_le_pow₀ hs')))))

end Kpz.ThermalCurrent
