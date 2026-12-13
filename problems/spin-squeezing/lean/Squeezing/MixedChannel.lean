module

public import Squeezing.MixedStationary

@[expose] public section

/-!
# A pair of dephasings separated by spin evolution

The two dephasing parameters multiply even when an exchange Hamiltonian
acts for an arbitrary time between them. More generally the intervening
spin operation can be any unital Kraus sum whose individual operators
commute with the total spins along the first and third axes.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange

variable {N : ℕ} {A U : Op N}

def output (U : Op N) (p q μ : ℝ) : Op N :=
  dephase q (evolve (U * twist N μ) (dephase p (projector (plusX N))))

theorem output_eq (hx : Commute U (jx N)) (hz : Commute U (jz N))
    (hu : U * star U = 1) (p q μ : ℝ) :
    output U p q μ = state N (p*q) μ := by
  rw [output,dephase_initial,(twist_commutes hz μ).eq,evolve_product,stationary hx hu,
    twist_product,dephase_state]

theorem exchange (hA : A.toLinearMap.IsSymmetric) (hx : Commute A (jx N))
    (hz : Commute A (jz N)) (t p q μ : ℝ) :
    output (propagator A t) p q μ = state N (p*q) μ :=
  output_eq (propagator_commutes hx t) (propagator_commutes hz t)
    (Unitary.mem_iff.mp (propagator_unitary hA t)).2 _ _ _

theorem combined (hz : Commute A (jz N)) (t χ : ℝ) :
    propagator (A + (χ:ℂ) • (jz N)^2) t = propagator A t * twist N (t*χ) := by
  let s := -Complex.I*(t:ℂ)
  have he : s • (A + (χ:ℂ) • (jz N)^2) =
      s • A + (-Complex.I*((t*χ:ℝ):ℂ)) • (jz N)^2 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [smul_apply,add_apply,add_apply,smul_apply,smul_apply,smul_apply,
      smul_add,smul_smul,Complex.ofReal_mul,←mul_assoc]
  have hc := HybridQuench.commute_scalar
    (HybridQuench.commute_scalar (hz.pow_right 2).symm (-Complex.I*((t*χ:ℝ):ℂ))).symm s
  unfold twist propagator
  rw [he,exp_commuting hc]

theorem combined_exchange (hA : A.toLinearMap.IsSymmetric) (hx : Commute A (jx N))
    (hz : Commute A (jz N)) (t χ p q : ℝ) :
    dephase q (evolve (propagator (A + (χ:ℂ) • (jz N)^2) t)
      (dephase p (projector (plusX N)))) = state N (p*q) (t*χ) := by
  rw [combined hz]
  exact exchange hA hx hz _ _ _ _

theorem unital {ι : Type*} [Fintype ι] (V : ι → Op N)
    (hu : (∑ i, V i * star (V i)) = 1) (hx : ∀ i, Commute (V i) (jx N))
    (hz : ∀ i, Commute (V i) (jz N)) (p q μ : ℝ) :
    dephase q (∑ i, evolve (V i * twist N μ) (dephase p (projector (plusX N)))) =
      state N (p*q) μ := by
  have he (i : ι) : evolve (V i) (state N p 0) = state N p 0 * (V i * star (V i)) := by
    rw [evolve,(commutes_product (hx i) p).eq,mul_assoc]
  have hf (i : ι) : V i * twist N μ = twist N μ * V i := (twist_commutes (hz i) μ).eq
  simp_rw [dephase_initial,hf,evolve_product,he]
  rw [show (∑ i, evolve (twist N μ) (state N p 0 * (V i * star (V i)))) =
      evolve (twist N μ) (state N p 0) by
        simp only [evolve,←Finset.sum_mul,←Finset.mul_sum,hu,mul_one],
    twist_product,dephase_state]

end Squeezing.Mixed
