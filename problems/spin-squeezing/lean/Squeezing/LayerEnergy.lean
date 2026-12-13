module

public import Squeezing.LayerProduct
public import Squeezing.BinomialMoment
public import Squeezing.QuarticThermalEnergy

@[expose] public section

/-!
# Equality of the polarized energies

Both layers start in the product polarized along the first axis.
The two energies agree for equal layer sizes. For arbitrary sizes
one can choose $a=2b$ and keep the couplings independent of size.
Both statements allow an arbitrary hidden diagonal interaction.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange SpinBath Mixed GuardHilbert QuarticThermal Axial

variable {N M : ℕ}

theorem charge_zero (N : ℕ) :
    average (law 0) (charge (M:=N)) = 0 := by
  change average (law 0) (fun x : Config N => (∑ i,ThermalQuench.sgn (x i))/2) = 0
  rw [average_div,average_sum]
  simp only [law_sign,Finset.sum_const_zero,zero_div]

theorem charge_second (N : ℕ) :
    average (law 0) (fun x : Config N => charge x^2) = N/4 := by
  simp only [average,law_fair,charge,one_div,←div_eq_inv_mul,←Finset.sum_div]
  exact BinomialMoment.second N

theorem profile_average (N : ℕ) (F : ℝ → ℝ) :
    expval (profile N F) (plusX N) =
      average (law 0) (fun x : Config N => F (charge x)) := by
  rw [profile_form,average]
  apply Finset.sum_congr rfl
  intro x _
  have hx : ‖plusX N x‖^2 = law 0 x := by
    change ‖(((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
    simp [Config,law_fair]
  rw [hx,mul_comm]
  rfl

theorem sector_energy (K : Op N) (χ h e : ℝ) :
    expval (sector K χ h e) (plusX N) = expval K (plusX N) + (χ * (N/4) + e) := by
  rw [sector,form_add,profile_average,average_add,average_add,average_scale,
    average_scale,charge_zero,charge_second,average_const (law_total _ _),mul_zero,add_zero]

theorem good_energy (K : Op N) (a b : ℝ) (V : Config M → ℝ) :
    expval (good K M a b + hidden V) (plusX (N+M)) = expval K (plusX N) +
      (a/(2*N) * (N/4) + ((6*b-a)/(2*N) * (M/4) + average (law 0) V)) := by
  rw [good_eq,block_energy]
  simp only [goodBlock,sector_energy]
  rw [average_add,average_add,average_add,average_scale,average_scale,charge_second,
    average_const (law_total _ _),average_const (law_total _ _)]

theorem bad_energy (K : Op N) (b : ℝ) (V : Config M → ℝ) :
    expval (bad K M b + hidden V) (plusX (N+M)) = expval K (plusX N) +
      (b/N * (N/4) + (2*b/N * (M/4) + average (law 0) V)) := by
  rw [bad_eq,block_energy]
  simp only [badBlock,sector_energy]
  rw [average_add,average_add,average_add,average_scale,average_scale,charge_second,
    average_const (law_total _ _),average_const (law_total _ _)]

theorem energy_difference (K : Op N) (a b : ℝ) (V : Config M → ℝ) :
    expval (good K M a b + hidden V) (plusX (N+M)) -
    expval (bad K M b + hidden V) (plusX (N+M)) =
    (a-2*b)*((N:ℝ)-M)/(8*N) := by
  rw [good_energy,bad_energy]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem equal_energy (K : Op N) (a b : ℝ) (V : Config N → ℝ) :
    expval (good K N a b + hidden V) (plusX (N+N)) =
    expval (bad K N b + hidden V) (plusX (N+N)) := by
  rw [←sub_eq_zero,energy_difference,sub_self,mul_zero,zero_div]

theorem equal_energy_any_size (K : Op N) (b : ℝ) (V : Config M → ℝ) :
    expval (good K M (2*b) b + hidden V) (plusX (N+M)) =
    expval (bad K M b + hidden V) (plusX (N+M)) := by
  rw [←sub_eq_zero,energy_difference,sub_self,zero_mul,zero_div]

end Squeezing.Layer
