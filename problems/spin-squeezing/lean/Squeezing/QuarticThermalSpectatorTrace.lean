module

public import Squeezing.QuarticThermalRank
public import Squeezing.QuarticThermalCrossing

@[expose] public section

/-!
# Charge and total-spin estimates for free spectator spins

A central charge level carries at least a fraction $1/(N+1)$ of an
isotropic partition function. Separately, the total-spin moments at
infinite temperature are controlled by binomial charge moments. Neither
estimate needs an explicit decomposition into spin representations.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture
open Axial GuardHilbert

variable {N : ℕ} {K L : Op N}

def cap (N : ℕ) := (N:ℝ)*(N+2)/4

theorem cap_pos (hN : 0 < N) : 0 < cap N := by
  unfold cap
  positivity

namespace Levels

variable (s : Levels K L)

def isotropic (β : ℝ) (i : Fin (2^N)) := Real.exp (-β*s.E i)

def quadratic (β : ℝ) (i : Fin (2^N)) :=
  Real.exp (-β*(s.E i+potential N 1 (s.m i)))

/-- An outward linear test with a single jump at the origin. -/
def central (N : ℕ) (m : ℝ) :=
  if m ≤ 0 then -m-(N:ℝ)/2 else (N:ℝ)/2+1-m

theorem central_transfer (β : ℝ) :
    (∑ i, s.isotropic β i * central N (s.m i)) ≤
      ∑ i, s.isotropic β i * central N (s.m i+1) := by
  apply s.d.normalize.transfer
  · intro i hi
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    rw [central,ite_eq_left hi]
    linarith only [(abs_le.mp (s.charge_cap i)).1]
  · intro i hi
    apply mul_nonneg (Real.exp_pos _).le
    rw [central,ite_eq_right (by linarith : ¬s.m i+1 ≤ 0)]
    linarith only [(abs_le.mp (s.charge_cap i)).2]
  · intro i j h
    rw [isotropic,isotropic,s.d.conserved i j h,s.d.normalize.step i j h]

theorem central_level (hN : 256 ≤ N) {β m : ℝ} (hβ : β ≤ 64)
    (hm : -1 ≤ m) (hm' : m ≤ 0) :
    β * potential N 1 m ≤ 1 := by
  have hn : (256:ℝ) ≤ N := by exact_mod_cast hN
  have h₂ : m^2 ≤ 1 := by nlinarith
  have h₄ : m^4 ≤ 1 := by nlinarith
  have hn₃ : (256:ℝ) ≤ (N:ℝ)^3 :=
    hn.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h : potential N 1 m ≤ 1/256+1/256 := by
    unfold potential
    exact add_le_add (div_le_div₀ zero_le_one (by simpa using h₂) (by norm_num) hn)
      (div_le_div₀ zero_le_one h₄ (by norm_num) hn₃)
  have hf : 0 ≤ potential N 1 m := by unfold potential; positivity
  linarith only [mul_le_mul hβ h hf (by norm_num)]

/-- The quadratic-plus-quartic tilt costs at most a polynomial fraction
of the partition function, uniformly in the rotational base energy. -/
theorem central_partition (hN : 256 ≤ N) {β : ℝ} (hβ : β ≤ 64) :
    (∑ i, s.isotropic β i) ≤ ((N:ℝ)+1)*Real.exp 1 * ∑ i, s.quadratic β i := by
  have hp (i : Fin (2^N)) :
      s.isotropic β i + s.isotropic β i * central N (s.m i+1) ≤
        s.isotropic β i * central N (s.m i) + ((N:ℝ)+1)*Real.exp 1 * s.quadratic β i := by
    have hn : 0 ≤ ((N:ℝ)+1)*Real.exp 1*s.quadratic β i := by
      unfold quadratic
      positivity
    by_cases hm : s.m i ≤ 0
    · rw [central,central,ite_eq_left hm]
      by_cases hm' : s.m i+1 ≤ 0
      · rw [ite_eq_left hm']
        linarith only [hn]
      rw [ite_eq_right hm']
      have he : s.isotropic β i ≤ Real.exp 1 * s.quadratic β i := by
        rw [isotropic,quadratic,←Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [central_level hN hβ (by linarith : -1 ≤ s.m i) hm]
      linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)+1)]
    · rw [central,central,ite_eq_right hm,ite_eq_right (by linarith : ¬s.m i+1 ≤ 0)]
      linarith only [hn]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at h
  linarith only [h,s.central_transfer β]

variable (t : Levels (HybridCasimir.casimir N) L)

theorem total_range (i : Fin (2^N)) : t.E i ∈ Set.Icc (0:ℝ) (cap N) := by
  have he := level_expval (HybridCasimir.casimir N) _ _ (t.B.norm_eq_one i) (t.hE i)
  rw [←he]
  exact ⟨casimir_nonneg _,HybridCap.casimir_upper _ (t.B.norm_eq_one i)⟩

theorem total_identity (k : ℕ) :
    ∑ i, t.E i^k * (t.E i - 3*t.m i^2) = 0 := by
  have hh (i j : Fin (2^N)) :
      t.d.a i j * ((t.E i^k - t.E j^k) * (t.m i + 1/2)) = 0 := by
    by_cases h : t.d.a i j = 0
    · rw [h,zero_mul]
    · rw [(t.d.jump i j h).1,sub_self,zero_mul,mul_zero]
  have h := flux t.d (fun i => t.E i^k) (fun x => x)
  simp only [hh,Finset.sum_const_zero] at h
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro i _
  have he := (level_expval (HybridCasimir.casimir N) _ _ (t.B.norm_eq_one i)
    (t.hE i)).symm.trans (t.casimir i)
  exact congrArg (t.E i^k * ·) (by linarith only [he])

theorem total_power (k : ℕ) :
    (∑ i, t.E i^k) ≤ 6^k * ∑ i, t.m i^(2*k) := by
  rcases k with _|k
  · simp
  have hp (i : Fin (2^N)) : t.E i^(k+1) ≤
      2*(t.E i^k * (t.E i-3*t.m i^2)) + 6^(k+1)*t.m i^(2*(k+1)) := by
    have he := (t.total_range i).1
    by_cases h : t.E i ≤ 6*t.m i^2
    · have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he h k)
        (by positivity : 0 ≤ 6*t.m i^2)
      rw [←pow_succ,mul_pow,←pow_mul] at hb
      rw [pow_succ (t.E i)]
      linarith only [hb,mul_nonneg (pow_nonneg he k) he]
    · have hc := mul_le_mul_of_nonneg_left (le_of_not_ge h) (pow_nonneg he k)
      have hr : 0 ≤ 6^(k+1)*t.m i^(2*(k+1)) := by
        rw [pow_mul]
        positivity
      rw [pow_succ (t.E i)]
      linarith only [hc,hr]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,total_identity,mul_zero,zero_add] at hs
  exact hs

def momentConstant (k : ℕ) := 24^k*BinomialMoment.C k

theorem momentConstant_pos (k : ℕ) : 0 < momentConstant k :=
  mul_pos (by positivity) (BinomialMoment.C_pos _)

theorem total_moment (hN : 0 < N) (k : ℕ) :
    (∑ i, (t.E i / cap N)^k) ≤ momentConstant k/(N:ℝ)^k * (2:ℝ)^N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hc : (N:ℝ)^2/4 ≤ cap N := by unfold cap; linarith
  simp_rw [div_pow,←Finset.sum_div]
  have ht := t.total_power k
  rw [t.charge_trace (fun x => x^(2*k))] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity : 0 < (2:ℝ)^N)).mp (BinomialMoment.even hN k)) (by positivity))
  apply (div_le_div₀ (by have := BinomialMoment.C_pos k; positivity) hu
    (by positivity) (pow_le_pow_left₀ (by positivity) hc k)).trans_eq
  unfold momentConstant
  rw [div_pow,pow_right_comm (N:ℝ),show (24:ℝ) = 6*4 by norm_num,mul_pow]
  field_simp

end Levels
end Squeezing.QuarticThermal
