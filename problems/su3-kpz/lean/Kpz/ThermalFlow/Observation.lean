import Kpz.ThermalFlow.ScalarRenewal

/-!
# Measured correlations for a spin channel with reducible cells

In the stationary interval expansion the matrix suffix acts by a
scalar on the outgoing spin. The marked part gives the remaining
finite observation, including a possible partial last cell.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker InnerProductSpace

namespace Kpz.ThermalFlow

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d N n : ℕ} [NeZero d] {G : LieAlg N} {A : Rep G α}
    {η : Bond d} {β : ℝ} {R : Gate α d} {v : Fin N → ℝ} {q : One d}
    {U : Fin N → One d}

open ThermalCurrent.Quadratic.Endpoint

namespace ScalarRegister

variable (h : ScalarRegister η U v A R)

include h in
theorem split (O : Insertion d) (χ : ℝ) (L : Law) (j : ℤ) :
    pairSeries η β L R (A.act v) 1 O j / (χ:ℂ) =
      L.early (O.leftPart η β R (A.act v) χ) j +
      (O.kernel η β R (A.act v) χ L).signal (tailSpin η β R (A.act v)) j := by
  rw [Insertion.kernel,← Law.signal_split _ _ (O.bound_nonneg _ _)
    (fun m n _ _ => O.left_bound η β R (A.act v) χ m n) (h.tail_bound β),
    pairSeries,← tsum_div_const]
  refine tsum_congr fun b => ?_
  rw [Law.sample,Mark.short,delayed,mul_div_assoc]
  rcases lt_or_ge j (-(Mark.left b:ℤ)) with hb|hb
  · have he : ¬ Mark.endpoint b ≤ j := by unfold Mark.endpoint; omega
    rw [ite_eq_left hb,ite_eq_right (by exact fun h' => hb.not_ge h'.1),ite_eq_right he,
      mul_zero,add_zero,zero_div]
  rw [ite_eq_right hb.not_gt]
  rcases lt_or_ge j (Mark.endpoint b) with he|he
  · rw [ite_eq_left he,ite_eq_left ⟨hb,he⟩,ite_eq_right he.not_ge,mul_zero,add_zero,
      partialPair,one_mul,Insertion.leftPart,Insertion.early,Insertion.test,probe_eq]
    rfl
  rw [ite_eq_right he.not_gt,ite_eq_right (fun h' => he.not_gt h'.2),ite_eq_left he,zero_add,
    h.suffix,map_smul,smul_eq_mul,fullPair_apply,one_mul,Insertion.amplitude,
    Insertion.full,probe_eq]
  ring

open ScalarBlock
variable {g : GibbsLimit η β} {C : g.PhysicalCut q}
    (hC : Realizes R (A.act v) C) (hf : Fresh η β R) (hp : 0 < g.susceptibility q)
    (hc : CurrentSymmetry η q R) (S : Scale (Z η β))
    {w D : ℝ} (hg : Gap (law η β S) (through η β R (A.act v)) w D)
    (hw : 0 < w) (hd : 0 < D)

include h hC hf hp hc hg hw hd

theorem packet (k : ℝ) (W : ℕ) :
    ‖g.equilibrium.packet k W C.b‖^2 ≤
      2 * (‖A.act v‖^2 / g.susceptibility q) *
      ((law η β S).widthMoment 1 + D * w * (law η β S).c⁻¹) := by
  let L := law η β S
  let M := Insertion.spin.kernel η β R (A.act v) (g.susceptibility q) L
  obtain ⟨hy,hu⟩ := h.absolute β S hg hw hd
  obtain ⟨he,he'⟩ := Insertion.spin.initial η β R (A.act v) (g.susceptibility q) L
  have hM := Insertion.spin.kernel_bound η β R (A.act v) (g.susceptibility q) L
  have hb := h.symmetry.box_zero (CommutatorDirection.of_act A v) β
  have hs := (physical_pair hC hf hp hc hb S (h.stationary hf)).1
  refine (M.packet (E := g.equilibrium) (b := C.b) hy he (fun n => ?_) k W).trans ?_
  · rw [← h.split,← hs n (Int.natCast_nonneg n),mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr hp.ne')]
    rfl
  refine (mul_le_mul_of_nonneg_left
    (add_le_add he' (mul_le_mul hM hu (tsum_nonneg fun _ => norm_nonneg _)
      (Insertion.spin.bound_nonneg _ _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [← mul_add,Insertion.bound,abs_of_pos hp,sq,mul_assoc 2]
  rfl

theorem current (k : ℝ) :
    Summable (fun m => ⟪g.normalizedCurrent q,g.form.T m C.b⟫_ℂ) ∧
    ‖currentFunctional g q R (A.act v) (law η β S) k
        (∑' j, ph k 1 ^ j • tailSpin η β R (A.act v) j) -
      g.equilibrium.phi (g.normalizedCurrent q) C.b k 0‖ ≤
      ‖η.jcur2 q‖ * vertexCost R (A.act v) / g.susceptibility q * (law η β S).widthMoment 2 := by
  let L := law η β S
  let M := (Insertion.current (η.jcur2 q)).kernel η β R (A.act v) (g.susceptibility q) L
  have hv : 0 ≤ vertexCost R (A.act v) := norm_nonneg _
  have ht : 0 ≤ ‖η.jcur2 q‖ * vertexCost R (A.act v) / |g.susceptibility q| := by positivity
  obtain ⟨he,h₁⟩ := L.early_bound ht
    (fun m a _ h' => Insertion.current_early η β R (X := η.jcur2 q) (χ := g.susceptibility q)
      (A.ntr_act v) m a h')
  rw [abs_of_pos hp] at h₁
  have hb := h.symmetry.box_zero (CommutatorDirection.of_act A v) β
  have hs := (physical_pair hC hf hp hc hb S (h.stationary hf)).2
  refine And.imp_right (fun h' => h'.trans h₁) (M.pairing (E := g.equilibrium)
    (x := g.normalizedCurrent q) (b := C.b) (h.absolute β S hg hw hd).1 he (fun j => ?_) k)
  rw [← h.split,← hs j,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  rfl

end ScalarRegister
end Kpz.ThermalFlow
