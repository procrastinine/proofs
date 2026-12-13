module

public import Squeezing.IsingAlignment

@[expose] public section

/-!
# The sharp finite obstruction on the qubit Hilbert space

The axis in the witness can be any unit vector normal to the
actual mean. An overall change of azimuth leaves every bond and the
bound on its spatial reach unchanged.
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

namespace Angles
variable (d : Angles N)
open GuardHilbert Protection Conjecture
open Complex (I)

theorem aligned_budget (hn : 0 < N) (hy : expval (jy N) d.ket = 0)
    (hw : squeezeWitness d.ket q) :
    0 ≤ q ∧ ∃ u v h, Budget d u v 0 h (Real.sqrt q) 1 := by
  simp only [squeezeWitness,hy,d.zero_z,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hw
  obtain ⟨hp,w,u,v,haxis,ho,hr⟩ := hw
  let X := expval (jx N) d.ket
  have hx : X ≠ 0 := by
    intro he
    change 0 < X^2 at hp
    rw [he] at hp
    norm_num at hp
  have hw₀ := (mul_eq_zero.mp ho).resolve_right hx
  subst w
  rw [SpinLimit.zero_axis] at hr
  rw [zero_pow (by decide : 2 ≠ 0),zero_add] at haxis
  have hu : N * d.power u v 0 ≤ q*(2*X)^2 := by
    rw [d.aligned_readout hy]
    unfold X
    linarith only [hr]
  have h₀ : 0 ≤ d.power u v 0 := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hq := nonneg_of_mul_nonneg_left
    ((mul_nonneg hN.le h₀).trans hu) (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hx))
  let h := |2*X|/(N:ℝ)
  have hs : |∑ i, d.localX i| = N*h := by
    rw [←d.x_signal]
    unfold h X
    field_simp
  have hh : 0 < h := by unfold h; positivity
  refine ⟨hq,u,v,h,hn,zero_lt_one,le_rfl,hh,hs,Real.sqrt_nonneg _,u,(one_mul _).symm,haxis,?_⟩
  refine le_trans (b:=d.power u v 0) ?_ ?_
  · rw [power,add_comm]
    exact add_le_add le_rfl (d.normal_cost u)
  apply le_of_mul_le_mul_left _ hN
  rw [mul_pow,Real.sq_sqrt hq]
  refine hu.trans_eq ?_
  unfold h
  rw [div_pow,sq_abs]
  field_simp

theorem readout (hn : 0 < N) (hw : squeezeWitness d.ket q) :
    0 ≤ q ∧ ∃ t u v h, Budget (d.shift t) u v 0 h (Real.sqrt q) 1 := by
  obtain ⟨t,ht⟩ := d.align
  obtain ⟨hq,he⟩ := (d.shift t).aligned_budget hn ht ((d.shift_witness t q).mpr hw)
  exact ⟨hq,t,he⟩

theorem finite {V : ℝ} (hn : 0 < N) (hV : d.Reach V) (hw : squeezeWitness d.ket q) :
    0 ≤ q ∧ 1 ≤ price V (Real.sqrt q) := by
  obtain ⟨hq,t,u,v,h,p⟩ := d.readout hn hw
  exact ⟨hq,by simpa only [one_pow,one_mul] using p.finite (show (d.shift t).Reach V from hV)⟩

theorem scale_reach {V : ℝ} (hV : d.Reach V) (t : ℝ) : (d.scale t).Reach V := by
  intro i
  refine le_trans ?_ (hV i)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have he := (Finset.mem_filter.mp hj).2
  simp only [scale] at he
  rcases he with h|h|⟨k,ha,hb⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (right_ne_zero_of_mul h))
  exact Or.inr (Or.inr ⟨k,right_ne_zero_of_mul ha,right_ne_zero_of_mul hb⟩)

theorem quench_bound {V : ℝ} (hn : 0 < N) (hV : d.Reach V)
    (hw : squeezeWitness (schrodinger d.H t (plusX N)) q) :
    0 ≤ q ∧ 1 ≤ price V (Real.sqrt q) := by
  rw [d.quench] at hw
  exact (d.scale t).finite hn (d.scale_reach hV t) hw

end Angles

end Squeezing.Ising
