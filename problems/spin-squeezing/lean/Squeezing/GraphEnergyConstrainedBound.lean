module

public import Squeezing.GraphEnergyConstrainedGraph
public import Squeezing.GraphEnergyMeanResponse

@[expose] public section

/-!
# Pressure bounds for signed couplings after fixing the charge distribution
-/

noncomputable section
namespace Squeezing.GraphEnergy.Constrained
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT RotationSpectrum
open scoped InnerProductSpace

open ChargeLimit (avg)
open Finset

variable {N : ℕ} {w : Magnet N} {H σ : Op N} {β p : ℝ}

open GraphSpin.Sparse (centered Kernels restore_rows)
open Filter
open scoped Topology
variable {T U : Mat N} {J Jz δ C η m u r b L q ε : ℝ}

theorem restore_top (hn : 0 < N) (h : Upper T L) (hL : 0 < L) :
    Top (L • uniform N + T) L := by
  apply top_of_psd
  have hh := ((h.scale_to_one hL).restore hn).smul hL.le
  rwa [smul_sub,smul_add,smul_smul,mul_inv_cancel₀ hL.ne',one_smul] at hh

theorem perturbed_signed (h : Local T C) (hn : 0 < N) (hM : |r| * C+|b| ≤ L) :
    Local (perturbed T r b) L := by
  refine ⟨(h.1.smul _).add ((uniform_symm N).smul _),fun i => ?_⟩
  have hh (j) : |perturbed T r b i j| ≤ |r| * |T i j| + |b| * uniform N i j := by
    rw [perturbed,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    apply (abs_add_le _ _).trans_eq
    rw [abs_mul,abs_mul,uniform_apply,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹)]
  apply (sum_le_sum (fun j _ => hh j)).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum,uniform_rows hn,mul_one]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h.2 i) (abs_nonneg r)) le_rfl).trans hM

theorem perturbed_spectral (hx : Upper (centered T J) (J-δ))
    (hz : Upper (centered U Jz) (J-δ)) (hn : 0 < N)
    (hr : 0 ≤ r) (hb : -r*δ ≤ b) (hL : 0 < r*J+b) :
    Top (perturbed T r b) (r*J+b) ∧ Top (perturbed U r (-r*Jz)) (r*J+b) := by
  have hg : r*(J-δ) ≤ r*J+b := by linarith only [hb]
  rw [show perturbed T r b = (r*J+b) • uniform N + r • centered T J by
    unfold perturbed GraphSpin.Sparse.centered; module,
    show perturbed U r (-r*Jz) = r • centered U Jz by unfold perturbed GraphSpin.Sparse.centered; module]
  exact ⟨restore_top hn ((hx.scale hr).mono hg) hL,top_of_psd ((hz.scale hr).mono hg).bound⟩

/-- The axial correction depends only on the conserved charge.
The planar perturbation can have either sign. -/
def test (T U : Mat N) (Jz r b : ℝ) : Op N :=
  ((-2*r:ℝ):ℂ) • (graph T U).H + coupling (uniform N) b (-r*Jz)

theorem test_eq (T U : Mat N) (Jz r b : ℝ) :
    test T U Jz r b = V (perturbed T r b) (perturbed T r b) (perturbed U r (-r*Jz)) := by
  change ((-2*r:ℝ):ℂ) • GraphSpin.Angle.Signed.interaction 0 T U + _ = _
  rw [GraphSpin.Angle.Signed.interaction,perturbed,perturbed,V_add,V_scale,MeanField.coupling]
  push_cast
  module

theorem mean_test (T U : Mat N) (Jz r b : ℝ) (h : FixedCharge σ) (hn : 0 < N) :
    mean σ (test T U Jz r b) =
      -2*r*mean σ (graph T U).H + b/N*mean σ (planar N) - r*Jz/4 := by
  rw [test,mean_add,mean_scale,uniform_coupling,mean_add,mean_scale,mean_scale,h.second]
  have hp : (0:ℝ)<N := by exact_mod_cast hn
  field_simp
  ring

variable {n : ℕ → ℕ} {X Z : ∀ k, Mat (n k)}

structure Network (X Z : ∀ k, Mat (n k)) (J Jz δ C : ℝ) : Prop where
  growing : Tendsto n atTop atTop
  positive : 0 < J
  gap : 0 < δ
  bound : 0 ≤ C
  planar : ∀ᶠ k in atTop, Upper (centered (X k) J) (J-δ)
  axial : ∀ᶠ k in atTop, Upper (centered (Z k) Jz) (J-δ)
  hollow : ∀ᶠ k in atTop, (∀ i, X k i i = 0) ∧ (∀ i, Z k i i = 0)
  localX : ∀ᶠ k in atTop, Local (X k) C
  localZ : ∀ᶠ k in atTop, Local (Z k) C
  smallX : Tendsto (fun k => frob (X k)/n k) atTop (𝓝 0)
  smallZ : Tendsto (fun k => frob (Z k)/n k) atTop (𝓝 0)

theorem vanishing (hn : Tendsto n atTop atTop)
    (hx : Tendsto (fun k => frob (X k)/n k) atTop (𝓝 0)) (a b : ℝ) :
    Tendsto (fun k => frob (perturbed (X k) a b)/n k) atTop (𝓝 0) := by
  have hsize : Tendsto (fun k => (n k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have ht := (hx.const_mul (2*a^2)).add (hsize.const_div_atTop (2*b^2))
  rw [mul_zero,zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun k => div_nonneg (frob_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with k hk
  rw [←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (perturbed_size _ hk _ _) (Nat.cast_nonneg _)

theorem sparse_vanishing (hn : Tendsto n atTop atTop) (hη : 0 < η)
    (hx : ∀ᶠ k in atTop, GraphSpin.Sparse.Rows (X k) C η) :
    Tendsto (fun k => frob (X k)/n k) atTop (𝓝 0) := by
  have hs : Tendsto (fun k => (n k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have ht := (((tendsto_rpow_atTop hη).comp hs).const_div_atTop C).mul_const C
  rw [zero_mul] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun k => div_nonneg (frob_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [hx,hn.eventually (eventually_gt_atTop 0)] with k hk hN
  have hn' : (0:ℝ) < n k := by exact_mod_cast hN
  let A := C/(n k:ℝ)^η
  have hh (i j) : |X k i j| ≤ A := by simpa [A] using hk.mass i {j}
  have hA : 0 ≤ A := (abs_nonneg _).trans (hh ⟨0,hN⟩ ⟨0,hN⟩)
  have hb (i) : ∑ j, (X k i j)^2 ≤ A*C := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hk.absolute hN i) hA)
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      rw [←sq_abs,sq]
      exact mul_le_mul_of_nonneg_right (hh i j) (abs_nonneg _)
  rw [div_le_iff₀ hn',mul_comm _ (n k:ℝ)]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,frob,A,Function.comp_apply]
    using sum_le_sum (s:=univ) fun i _ => hb i

namespace Network

theorem of_rows (hn : Tendsto n atTop atTop) (hJ : 0 < J) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hη : 0 < η)
    (h : ∀ᶠ k in atTop, Kernels (X k) (Z k) J Jz δ C η) :
    Network X Z J Jz δ C := by
  refine ⟨hn,hJ,hδ,hC,h.mono (fun _ hk => hk.planar),h.mono (fun _ hk => hk.axial),
    h.mono (fun _ hk => ⟨hk.hollowX,hk.hollowZ⟩),?_,?_,
    sparse_vanishing hn hη (C:=C) (h.mono (fun _ hk => hk.rows.left)),
    sparse_vanishing hn hη (C:=C) (h.mono (fun _ hk => hk.rows.right))⟩
  · filter_upwards [h,hn.eventually (eventually_gt_atTop 0)] with k hk hN
    exact ⟨(restore_rows hN hk.planar).1,hk.rows.left.absolute hN⟩
  filter_upwards [h,hn.eventually (eventually_gt_atTop 0)] with k hk hN
  exact ⟨(restore_rows hN hk.axial).1,hk.rows.right.absolute hN⟩

variable (h : Network X Z J Jz δ C)
include h

theorem sizes : Tendsto (fun k => (n k:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.growing

end Network


end Squeezing.GraphEnergy.Constrained
