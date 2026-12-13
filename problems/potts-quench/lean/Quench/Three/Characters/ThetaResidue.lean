module

public import Quench.Three.Characters.ThetaRoot

/-!
# Poisson summation in the residue classes modulo sixty
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Complex hiding eta
open scoped Real
open FourPhase ModularForm

variable {z : ℂ}

def twist (m : ℤ) (k : ℕ) : ℂ := exp ((m:ℂ)*k*π/30*I)

def wave (k : ℕ) : ℂ := Real.cos (k*π/30)

theorem residue_term (m : ℤ) (k : Fin 60) (n : ℤ) (z : ℂ) :
    jacobiTheta₂_term (n*60+k.val) (m/60) (z/60) =
      twist m k.val * turn (power k.val n) z := by
  rw [jacobiTheta₂_term,twist,turn,← exp_add,exp_eq_exp_iff_exists_int]
  refine ⟨n*m,?_⟩
  unfold power
  push_cast
  ring

theorem residue_expansion (m : ℤ) (hz : 0 < z.im) :
    jacobiTheta₂ (m/60) (z/60) = ∑ k : Fin 60, twist m k.val * theta k.val z := by
  let e := (Equiv.prodComm (Fin 60) ℤ).trans (Int.divModEquiv 60).symm
  let F (n : ℤ) := jacobiTheta₂_term n (m/60) (z/60)
  have hs : Summable F := (summable_jacobiTheta₂_term_iff _ _).2
    (by rw [div_ofNat_im];positivity)
  have h := (e.summable_iff.mpr hs).tsum_prod
  have hs' : (∑' p, (F ∘ ⇑e) p) = ∑' n, F n := e.tsum_eq F
  rw [hs',tsum_fintype (fun k : Fin 60 => _)] at h
  refine h.trans (sum_congr rfl fun k _ => ?_)
  rw [theta,← tsum_mul_left]
  exact tsum_congr fun n => residue_term m k n z

theorem twist_fold (m k : ℕ) : twist m k + twist (-(m:ℤ)) k = 2*wave (m*k) := by
  rw [twist,twist,wave,ofReal_cos,Complex.cos]
  push_cast
  rw [show -(m:ℂ)*k*π/30*I = -((m:ℂ)*k*π/30)*I by ring]
  ring

theorem cosine_expansion (m : ℕ) (hz : 0 < z.im) :
    jacobiTheta₂ (m/60) (z/60) = ∑ k : Fin 60, wave (m*k.val) * theta k.val z := by
  have h := residue_expansion (m:ℤ) hz
  have h' := residue_expansion (-(m:ℤ)) hz
  rw [Int.cast_neg,neg_div,jacobiTheta₂_neg_left] at h'
  rw [Int.cast_natCast] at h h'
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
  rw [two_mul,congrArg₂ (· + ·) h h',← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun k _ => by rw [← add_mul,twist_fold,mul_assoc]

theorem theta_inverted (m : ℕ) (hz : 0 < z.im) :
    theta m (-(1/z)) = (-I*(z/60))^(1/2:ℂ) * jacobiTheta₂ (m/60) (z/60) := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  have hr : (-I*(z/60))^(1/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr
    (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (by exact div_ne_zero hn (by norm_num))))
  rw [jacobiTheta₂_functional_equation,← mul_assoc,← mul_assoc,mul_one_div,
    div_self hr,one_mul,theta_eq,← jacobiTheta₂_neg_left ((m:ℂ) * -(1/z))]
  congr 1
  · rw [turn,power]
    push_cast
    congr 1
    field_simp
    ring
  congr 1 <;> field_simp


theorem strand_S (m : ℕ) (z : ℂ) (hz : 0 < z.im) :
    strand m (-(1/z)) =
      (∑ k : Fin 60, wave (m*k.val) * strand k.val z) / (2 * (Real.sqrt 15:ℂ)) := by
  have h₁ := eta_ne_zero hz
  have h₂ := eta_ne_zero (pos_inverse hz)
  have h₃ : (Real.sqrt 15:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  simp_rw [strand,← mul_div_assoc,← sum_div]
  rw [theta_inverted m hz,cosine_expansion m hz]
  rw [div_div,div_eq_div_iff h₂ (mul_ne_zero h₁ (mul_ne_zero two_ne_zero h₃)),← root_ratio hz]
  ring
end Quench.Potts.Three.Modular
end
