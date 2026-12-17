import Kpz.ThermalCurrent.MarkedSeries
import Kpz.ThermalTransport.PacketNorm

/-!
# Physical correlations obtained from a marked block

The current pairing is two-sided. For the norm of a cut, only cuts
to the right of the observation point need to be computed. Hermitian
symmetry supplies the negative separations. All estimates apply at
finite Fourier resolution.
-/

noncomputable section

open Kpz.Setting Kpz.ThermalTransport
open scoped InnerProductSpace

namespace Kpz.ThermalCurrent.Marked

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {ι : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {E : Equilibrium V} {b x : V} {Y : ℕ → H} (M : Marked ι H)

theorem packet {e : ℕ → ℂ} (hy : Summable fun n => ‖Y n‖)
    (he : Summable fun n => ‖e n‖)
    (h : ∀ n : ℕ, ⟪b,E.T n b⟫_ℂ = e n + M.signal Y n) (k : ℝ) (W : ℕ) :
    ‖E.packet k W b‖^2 ≤
      2 * ((∑' j, ‖e j‖) + (∑' i, ‖M.L i‖) * ∑' n, ‖Y n‖) := by
  let f (n : ℤ) := ‖⟪b,E.T n b⟫_ℂ‖
  have hs (n : ℕ) : f n ≤ ‖e n‖ + ‖M.signal Y n‖ := by
    rw [show f n = _ from congrArg norm (h n)]
    exact norm_add_le ..
  obtain ⟨ht,hb⟩ := M.absolute_signal hy
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro a b h
    dsimp only at h
    exact_mod_cast h
  have hp : Summable (fun i : ℕ => ‖M.signal Y i‖) := ht.comp_injective hi
  have ha := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hs (he.add hp)
  have hr : ∑' n : ℕ, f n ≤ (∑' j, ‖e j‖) + (∑' i, ‖M.L i‖) * ∑' n, ‖Y n‖ := by
    refine (ha.tsum_le_tsum hs (he.add hp)).trans ?_
    rw [he.tsum_add hp]
    exact add_le_add le_rfl ((Summable.tsum_le_tsum_of_inj _ hi
      (fun n _ => norm_nonneg _) (fun j => le_rfl) hp ht).trans hb)
  have heq (n : ℕ) : f (-n) = f n := by
    unfold f
    rw [← E.inner_T,norm_inner_symm]
  have hneg : HasSum (fun n : ℕ => f (-n)) (∑' n : ℕ, f n) :=
    ha.hasSum.congr_fun heq
  have hf : HasSum f ((∑' n : ℕ, f n)+(∑' n : ℕ, f n)-f 0) :=
    HasSum.of_nat_of_neg ha.hasSum hneg
  refine (E.packet_sq_le b k W hf.summable).trans ?_
  rw [hf.tsum_eq, two_mul]
  exact (sub_le_self _ (norm_nonneg _)).trans (add_le_add hr hr)

theorem pairing [CompleteSpace H] {e : ℤ → ℂ} (hy : Summable fun n => ‖Y n‖)
    (he : Summable fun n => ‖e n‖)
    (h : ∀ n : ℤ, ⟪x,E.T n b⟫_ℂ = e n + M.signal Y n) (k : ℝ) :
    Summable (fun m => ⟪x,E.T m b⟫_ℂ) ∧
      ‖M.fourier k (∑' j, ph k 1 ^ j • Y j) - E.phi x b k 0‖ ≤ ∑' n, ‖e n‖ := by
  constructor
  · exact (he.of_norm.add (M.absolute_signal hy).1.of_norm).congr fun j => (h j).symm
  have hv : Summable (fun n => ‖ph k n * e n‖) := by
    simpa only [norm_mul,norm_ph,one_mul] using he
  have ht : E.phi x b k 0 = (∑' n, ph k n * e n) +
      M.fourier k (∑' j, ph k 1 ^ j • Y j) := by
    unfold Equilibrium.phi
    exact ((hv.of_norm.hasSum.add (M.transform hy k)).congr_fun fun i => by
      rw [E.time_zero,h,mul_add]).tsum_eq
  rw [ht,← sub_sub,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact (norm_tsum_le_tsum_norm hv).trans (le_of_eq (tsum_congr fun n => by
    rw [norm_mul,norm_ph,one_mul]))

end Kpz.ThermalCurrent.Marked
