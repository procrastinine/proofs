module

public import Squeezing.GraphEnergyRadialPair
public import Squeezing.GraphEnergySharpTorque
public import Squeezing.WeightedTorqueLocal

@[expose] public section

/-!
# The transition measure of a single spin in a Gibbs energy basis
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open HybridGibbs
variable {g q : ι → ℝ} {G Z₀ : Op N} {b : OrthonormalBasis ι ℂ (Space N)}

/-- Sum over sites, retaining both energy indices. -/
def transition (b : OrthonormalBasis ι ℂ (Space N)) (g : ι → ℝ) (i j : ι) :=
  law g (-1) i * ∑ l, ‖⟪b j,site Z l (b i)⟫_ℂ‖^2

theorem transition_nn [Nonempty ι] (b : OrthonormalBasis ι ℂ (Space N))
    (g : ι → ℝ) (i j : ι) : 0 ≤ transition b g i j :=
  mul_nonneg (law_pos _ _ _).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem z_move (l : Fin N) (v w : Space N) :
    ⟪v,site Z l w⟫_ℂ = ⟪site Z l v,w⟫_ℂ :=
  ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (z_axis.site_star l)) v w).symm

theorem reversible (b : OrthonormalBasis ι ℂ (Space N)) (g : ι → ℝ) :
    Balance g (transition b g) := by
  intro i j
  rw [transition,transition,boltzmann_ratio g i j,mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [z_move,←inner_conj_symm (𝕜:=ℂ) (b j) (site Z l (b i)),Complex.norm_conj]

theorem site_sq (l : Fin N) (v : Space N) :
    ‖site Z l v‖^2 = (1/4:ℝ)*‖v‖^2 := by
  rw [←square_form (z_axis.site_star l),z_axis.site_square]
  rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by push_cast; rfl,expval_rsmul,eval_one]

theorem outgoing (b : OrthonormalBasis ι ℂ (Space N)) (g : ι → ℝ) (i : ι) :
    ∑ j, transition b g i j = N/4 * law g (-1) i := by
  simp only [transition,←Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [b.sum_sq_norm_inner_right,site_sq,b.norm_eq_one,one_pow,mul_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem total_mass [Nonempty ι] (b : OrthonormalBasis ι ℂ (Space N)) (g : ι → ℝ) :
    ∑ i, ∑ j, transition b g i j = N/4 := by
  simp only [outgoing,←Finset.mul_sum,sum_law,mul_one]

theorem ad_entry (hs : G.toLinearMap.IsSymmetric)
    (hg : ∀ i, G (b i) = (g i:ℂ) • b i) (A : Op N) (i j : ι) :
    ⟪b j,ad G A (b i)⟫_ℂ = (gap g i j:ℂ)*⟪b j,A (b i)⟫_ℂ := by
  have he : ⟪b j,G (A (b i))⟫_ℂ = ⟪G (b j),A (b i)⟫_ℂ := (hs _ _).symm
  rw [ad_eq,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,inner_sub_right,he,hg,hg,
    map_smul,inner_smul_left,Complex.conj_ofReal,inner_smul_right,gap,Complex.ofReal_sub,sub_mul]

theorem charge_equal (hs : Z₀.toLinearMap.IsSymmetric)
    (hq : ∀ i, Z₀ (b i) = (q i:ℂ) • b i) (hc : ∀ l, Commute Z₀ (site Z l))
    {i j : ι} (h : transition b g i j ≠ 0) : q j = q i := by
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have he := ad_entry hs hq (site Z l) i j
  rw [ad_eq,(hc l).eq,sub_self,zero_apply,inner_zero_right] at he
  have hn : ⟪b j,site Z l (b i)⟫_ℂ ≠ 0 := fun hh => hl (by simp [hh])
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp he.symm).resolve_right hn))

theorem first_site (hs : G.toLinearMap.IsSymmetric)
    (hg : ∀ i, G (b i) = (g i:ℂ) • b i) (l : Fin N) (i : ι) :
    ∑ j, ‖⟪b j,site Z l (b i)⟫_ℂ‖^2 * gap g i j =
      expval (site Z l * ad G (site Z l)) (b i) := by
  rw [expval,mul_apply_eq_comp,z_move,←b.sum_inner_mul_inner,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ad_entry hs hg,←inner_conj_symm (𝕜:=ℂ) (b j) (site Z l (b i)),
    ←mul_assoc,mul_right_comm,Complex.norm_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul,Complex.ofReal_re]

theorem second_site (hs : G.toLinearMap.IsSymmetric)
    (hg : ∀ i, G (b i) = (g i:ℂ) • b i) (l : Fin N) (i : ι) :
    ∑ j, ‖⟪b j,site Z l (b i)⟫_ℂ‖^2 * gap g i j^2 =
      ‖ad G (site Z l) (b i)‖^2 := by
  rw [←b.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ad_entry hs hg,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

theorem fourth_site (hs : G.toLinearMap.IsSymmetric)
    (hg : ∀ i, G (b i) = (g i:ℂ) • b i) (l : Fin N) (i : ι) (z : ℝ) :
    ∑ j, ‖⟪b j,site Z l (b i)⟫_ℂ‖^2 * (gap g i j^2-z)^2 =
      ‖ad G (ad G (site Z l)) (b i) - (z:ℂ) • site Z l (b i)‖^2 := by
  rw [←b.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_right,ad_entry hs hg,ad_entry hs hg,inner_smul_right,
    ←mul_assoc,←sq,←sub_mul,←Complex.ofReal_pow,←Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

end Squeezing.GraphEnergy.Radial
