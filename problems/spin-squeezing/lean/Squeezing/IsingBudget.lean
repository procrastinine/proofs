module

public import Squeezing.IsingContraction

@[expose] public section

/-!
# A finite readout with specified root mean square cost

The quantity a is the initial polarization and x is the square
root of the detector cost multiplied by a. The response uses the
attenuated coefficient u while the noise bound keeps the full
transverse coefficient w. This distinction gives the fifth power
of the polarization in the scaling law.
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}


variable {V W h c : ℝ}

theorem sum_sq_abs {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, |f i|)^2 ≤ (Fintype.card ι:ℝ) * (∑ i, f i^2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => |f i|)

theorem sum_le {f : Fin N → ℝ} (ha : 0 ≤ a) (hf : ∑ i, f i^2 ≤ N*a^2) :
    ∑ i, |f i| ≤ N*a := by
  have he := sum_sq_abs f
  rw [Fintype.card_fin] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,show (N:ℝ)^2*a^2=N*(N*a^2) by ring]
  exact he.trans (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))

structure Budget (d : Angles N) (u v c h x a : ℝ) : Prop where
  size : 0 < N
  pol : 0 < a
  cap : a ≤ 1
  pos : 0 < h
  signal : |∑ i, d.localX i| = N*h
  root : 0 ≤ x
  reading : ∃ w : ℝ, u = a*w ∧ w^2+v^2=1 ∧
    w^2*d.mass + normSq (d.signal u v c) ≤ N*(x*h)^2

namespace Budget
variable {d : Angles N} (H : Budget d u v c h x a)
include H

theorem h_le : h ≤ 1 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast H.size
  refine le_of_mul_le_mul_left ?_ hN
  rw [←H.signal,mul_one]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => d.localX_bound i).trans_eq (by simp))

theorem mass_ge : N*h^2 ≤ d.mass := by
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) d.localX
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  unfold Angles.mass
  rw [←sq_abs,H.signal,mul_pow] at ht
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr H.size : (0:ℝ)<N)
  rwa [←mul_assoc,←sq]

theorem projected :
    ∃ w : ℝ, u = a*w ∧ w^2+v^2=1 ∧
      w^2*d.mass + ∑ i, d.error u v i ^ 2 ≤ N*(x*h)^2 := by
  obtain ⟨w,h₀,h₁,h₂⟩ := H.reading
  have he := first_bound (d.signal u v c)
  simp only [d.linear] at he
  exact ⟨w,h₀,h₁,(add_le_add le_rfl he).trans h₂⟩

theorem linear : u^2*d.mass + ∑ i, d.error u v i ^ 2 ≤ N*(x*h)^2 := by
    obtain ⟨w,rfl,_,hw⟩ := H.projected
    have hle : (a*w)^2 ≤ w^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ H.pol.le H.cap)
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_right hle d.mass_nn) le_rfl) hw

theorem normal_sq : u^2*d.mass ≤ N*(x*h)^2 :=
  le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) H.linear

theorem err_sq : ∑ i, d.error u v i^2 ≤ N*(x*h)^2 :=
  le_trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) d.mass_nn)) H.linear

theorem err_abs : ∑ i, |d.error u v i| ≤ N*(x*h) :=
  sum_le (mul_nonneg H.root H.pos.le) H.err_sq

theorem transverse (hw : w^2*d.mass + normSq (d.signal u v c) ≤ N*(x*h)^2) :
    |w| ≤ x := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr H.size
  have hp := H.pos
  have hh := (mul_le_mul_of_nonneg_left H.mass_ge (sq_nonneg w)).trans
    ((le_add_of_nonneg_right (normSq_nonneg _)).trans hw)
  apply le_of_sq_le_sq _ H.root
  rw [sq_abs]
  apply le_of_mul_le_mul_right _ (show 0 < N*h^2 by positivity)
  linarith only [hh]

theorem u_le : |u| ≤ a*x := by
  obtain ⟨w,rfl,_,hw⟩ := H.reading
  rw [abs_mul,abs_of_pos H.pol]
  exact mul_le_mul_of_nonneg_left (H.transverse hw) H.pol.le

theorem u_one : |u| ≤ 1 := by
  obtain ⟨w,rfl,ha,_⟩ := H.reading
  rw [abs_mul,abs_of_pos H.pol]
  refine (mul_le_of_le_one_left (abs_nonneg _) H.cap).trans ?_
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  linarith only [ha,sq_nonneg v]

theorem v_one : |v| ≤ 1 := by
  obtain ⟨w,_,ha,_⟩ := H.reading
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  linarith only [ha,sq_nonneg w]

theorem v_cube : 1-2*x^2 ≤ |v|^3 := by
  obtain ⟨w,_,ha,hw⟩ := H.reading
  have hu := pow_le_pow_left₀ (abs_nonneg _) (H.transverse hw) 2
  rw [sq_abs] at hu
  have hl : 0 ≤ (1-|v|)^2*(1+|v|) := by positivity
  have he : |v|^2 = v^2 := sq_abs v
  linarith only [ha,hu,hl,he,mul_nonneg (abs_nonneg v) (sub_nonneg.mpr H.v_one)]

theorem D_sq (hV : d.Reach V) :
    ∑ i, (u * (d.localX i * d.D₂ i))^2 ≤ N*(Real.sqrt V*(x*h))^2 := by
  have hv : 0 ≤ V := le_trans (Nat.cast_nonneg _) (hV ⟨0,H.size⟩)
  simp only [mul_pow u,←Finset.mul_sum,mul_pow (Real.sqrt V),Real.sq_sqrt hv]
  refine (mul_le_mul_of_nonneg_left (d.D_sum hV) (sq_nonneg u)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left H.normal_sq hv]

end Budget

end Squeezing.Ising
