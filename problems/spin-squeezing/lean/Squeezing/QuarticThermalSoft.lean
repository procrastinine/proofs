module

public import Squeezing.QuarticThermalRare
public import Squeezing.QuarticThermalDefectPlus

@[expose] public section

/-!
# Thermal order and bounded susceptibility with vanishing polarized curvature

For antiferromagnetic exchange, the curvature operator formed from the
spin deficit and the exchange energy is nonnegative. It can be small only
if both the spin deficit and the exchange gain are small. Such sectors
have exponentially little Gibbs weight in the temperature interval of
the energy crossing.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture Axial GuardHilbert
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge] {l r : Edge → Fin N} {J : Edge → ℝ}

theorem form_sub (A B : Op N) (v : Space N) :
    expval (A-B) v = expval A v - expval B v := by
  simp only [expval,sub_apply,inner_sub_right,Complex.sub_re]

theorem defect_form (l r : Edge → Fin N) (J : Edge → ℝ) (v : Space N) (hv : ‖v‖=1) :
    expval (defect l r J) v =
      ((N:ℝ)*(N+2)/4 - expval (casimir N) v)/(N:ℝ)^2 -
        expval (HybridQuench.exchange l r J) v/N := by
  have he : expval (1 : Op N) v = 1 := by
    simp [expval,inner_self_eq_norm_sq_to_K,hv]
  rw [defect,form_sub,CollectiveTraces.expval_rsmul,form_sub,
    CollectiveTraces.expval_rsmul,he,CollectiveTraces.expval_rsmul]
  ring

theorem exchange_nonpos (l r : Edge → Fin N) (hJ : ∀ e, J e ≤ 0) (v : Space N) :
    expval (HybridQuench.exchange l r J) v ≤ 0 := by
  rw [exchange_form]
  exact Finset.sum_nonpos fun e _ => mul_nonpos_of_nonpos_of_nonneg (hJ e) (by positivity)

theorem defect_bounds (hN : 0 < N) (l r : Edge → Fin N) (hJ : ∀ e, J e ≤ 0)
    (hneg : Polarized.negativeMass J ≤ N/32) (v : Space N) (hv : ‖v‖=1) :
    expval (defect l r J) v ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [defect_form _ _ _ _ hv]
  constructor
  · exact sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg
      (exchange_nonpos l r hJ v) hn.le).trans
      (div_nonneg (sub_nonneg.mpr (HybridCap.casimir_upper _ hv)) (sq_nonneg _)))
  · have he : -(1/16:ℝ) ≤ expval (HybridQuench.exchange l r J) v/N := by
      rw [le_div_iff₀ hn]
      linarith only [hneg,(Polarized.exchange_bounds l r J v hv).1]
    have hc : ((N:ℝ)*(N+2)/4-expval (casimir N) v)/(N:ℝ)^2 ≤ 3/4 := by
      rw [div_le_iff₀ (pow_pos hn 2)]
      linarith only [casimir_nonneg v,mul_le_mul_of_nonneg_right hn' hn.le]
    linarith only [hc,he]

theorem negative_absolute (hJ : ∀ e, J e ≤ 0) (hneg : Polarized.negativeMass J ≤ N/32) :
    (∑ e, |J e|) ≤ (1/32 : ℝ)*N := by
  have he (e : Edge) : |J e| = max (-J e) 0 :=
    (abs_of_nonpos (hJ e)).trans (max_eq_left (neg_nonneg.mpr (hJ e))).symm
  simp_rw [he]
  exact hneg.trans_eq (by ring)

namespace Levels

variable (s : Levels (base l r J) (defect l r J))

theorem defect_interval (hN : 0 < N) (hJ : ∀ e, J e ≤ 0)
    (hneg : Polarized.negativeMass J ≤ N/32) (i : Fin (2^N)) :
    s.b i ∈ Set.Icc (0:ℝ) 1 := by
  have he := level_expval (defect l r J) (s.B i) (s.b i) (s.B.norm_eq_one i) (s.hb i)
  exact he ▸ defect_bounds hN l r hJ hneg (s.B i) (s.B.norm_eq_one i)

/-- The low-curvature part of the Gibbs state has exponentially small
probability at every inverse temperature above the hot endpoint. -/
theorem defect_rare (hN : 256 ≤ N) (hJ : ∀ e, J e ≤ 0)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 1/68 ≤ β) :
    s.mass β (fun i => s.b i < 1/10^6) ≤ ((N:ℝ)+1) * Real.exp (-(N:ℝ)/8192) := by
  have hn : 0 < N := by omega
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hb := s.defect_interval hn hJ hneg
  have he (i : Fin (2^N)) : s.b i =
      ((N:ℝ)*(N+2)/4 - expval (HybridCasimir.casimir N) (s.B i))/(N:ℝ)^2 -
        expval (HybridQuench.exchange l r J) (s.B i)/N :=
    (level_expval _ _ _ (s.B.norm_eq_one i) (s.hb i)).symm.trans
      (defect_form _ _ _ _ (s.B.norm_eq_one i))
  apply s.mass_near_top hN (defect_rotational _ _ _) hcut hb _ hβ
  · intro i j hij
    rw [s.fixed i j hij]
  · intro i hi
    rw [he] at hi
    apply (div_le_iff₀ (pow_pos hp 2)).mp
    have hx := div_nonpos_of_nonpos_of_nonneg (exchange_nonpos l r hJ (s.B i)) hp.le
    linarith only [hi,hx]
  · intro i hi
    apply le_trans _ (s.energy_floor hn i (hb i).1)
    rw [he] at hi
    have hc := div_nonneg (sub_nonneg.mpr (HybridCap.casimir_upper _ (s.B.norm_eq_one i)))
      (sq_nonneg (N:ℝ))
    have hx : -(1/10^6:ℝ) ≤ expval (HybridQuench.exchange l r J) (s.B i)/N := by
      linarith only [hi,hc]
    linarith only [(le_div_iff₀ hp).mp hx]

end Levels

theorem soft_axial (hN : 256 ≤ N) (hJ : ∀ e, J e ≤ 0)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 1/68 ≤ β) :
    gibbs (soft l r J) ((jz N)^2) β ≤ (N:ℝ)/(2*(β*(1/10^6))) + 1/4 +
      (N:ℝ)^2/4 * (((N:ℝ)+1) * Real.exp (-(N:ℝ)/8192)) := by
  obtain ⟨s⟩ := levels (base_rotational l r J) (defect_rotational _ _ _) (base_defect _ _ _)
  apply (s.charge_bound (by omega) (by linarith : 0 < β) (by norm_num : (0:ℝ) < 1/10^6)).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (s.defect_rare hN hJ hneg hcut hβ) (by positivity)) _

/-- A volume-independent linear majorant for the exponentially small
remainder, useful for statements uniform in system size. -/
theorem rare_remainder (hN : 0 < N) :
    (N:ℝ)^2/4 * (((N:ℝ)+1) * Real.exp (-(N:ℝ)/8192)) ≤ 2*10^8*(N:ℝ) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have he : (N:ℝ)/16384 ≤ Real.exp ((N:ℝ)/16384) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [sq (Real.exp _),←Real.exp_add] at hs
  have hu : (N:ℝ)^2 * Real.exp (-(N:ℝ)/8192) ≤ 16384^2 := by
    rw [neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    rw [show (N:ℝ)/16384 + N/16384 = (N:ℝ)/8192 by ring] at hs
    linarith only [hs]
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (N:ℝ)+1),hn]

theorem soft_linear (hN : 256 ≤ N) (hJ : ∀ e, J e ≤ 0)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 1/68 ≤ β) :
    gibbs (soft l r J) ((jz N)^2) β ≤ 10^9 * (N:ℝ) := by
  apply (soft_axial hN hJ hneg hcut hβ).trans
  have hn : (256:ℝ) ≤ N := by exact_mod_cast hN
  have ht : (N:ℝ)/(2*(β*(1/10^6))) ≤ (N:ℝ)/(2*((1/68)*(1/10^6))) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have ht' : (N:ℝ)/(2*(β*(1/10^6))) ≤ 34000000 * N := ht.trans_eq (by ring)
  linarith only [ht',hn,rare_remainder (show 0 < N by omega)]

/-- The same energy crossing has planar order and bounded charge
fluctuations per spin. All coefficients of the Hamiltonian are fixed
independently of the temperature. -/
theorem soft_match (hN : 256 ≤ N) (hJ : ∀ e, J e ≤ 0)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J) :
    let H := soft l r J
    ∃ β ∈ Set.Icc (1/68:ℝ) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β ∧ gibbs H ((jz N)^2) β ≤ 10^9*(N:ℝ) := by
  obtain ⟨s⟩ := levels (base_rotational l r J) (defect_rotational _ _ _) (base_defect _ _ _)
  obtain ⟨β,hβ,he,hp⟩ := curved_match hN l r J (by norm_num : (0:ℝ) ≤ 1/32)
    (negative_absolute hJ hneg) hneg hcut (defect_rotational _ _ _) s
    (s.defect_interval (by omega) hJ hneg)
  rw [show Polarized.hot (1/32) = 1/68 by norm_num [Polarized.hot]] at hβ
  exact ⟨β,hβ,he,hp,soft_linear hN hJ hneg hcut hβ.1⟩

end Squeezing.QuarticThermal
