module

public import Quench.Potts.Rectangles.TorusStability

/-!
# Resolving the leading exponential on odd as well as even rings
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

variable (S : RowSpectrum C n) {x₀ x₁ b₀ : ℝ}

variable {r : ℕ} {K ε : ℝ}

/-- The vacuum term is removed exactly. Each remaining weight has the
candidate first exponential divided out. -/
def excitedTrace (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (P : Bulk l) (x₁ : ℝ) (n : ℕ) (t : ℝ) :=
  exp (t*x₁) * (torusValue C l n t - exp (-t*(n*(ringVacuum C n).line.rate P)))

include D in
theorem Calibrated.excited_sum (x₁ t : ℝ) :
    excitedTrace C P x₁ n t = ∑ i, if 0 < (S.line i).gap (ringVacuum C n) l then
        exp (t*(x₁-S.scaled P i)) else 0 := by
  have h := S.ground_count (ringVacuum C n) D.ang D.acute
  rw [excitedTrace,D.torus_sum S,← one_mul (exp (-t*_)),← h,sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [zero_mul,sub_zero,← exp_add,RowSpectrum.scaled]
    congr 1
    ring
  rename_i h₀
  have he := S.scaled_ground P D.ang D.acute h₀
  unfold RowSpectrum.scaled at he
  rw [one_mul,he,sub_self,mul_zero]

theorem parity_bound {F : ℕ → ℝ}
    (he : ∀ᶠ n : ℕ in atTop, Even n → |F n-a| ≤ K)
    (hs : ∀ᶠ n : ℕ in atTop, F (n+1)-F n ≤ K) (hk : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, |F n-a| ≤ 2*K := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and hs)
  filter_upwards [eventually_ge_atTop (N+1)] with m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have ⟨h₀,h₃⟩ := hN n (by omega)
  have ⟨h₁,h₄⟩ := hN (n+1) (by omega)
  have h₂ := (hN (n+2) (by omega)).1
  by_cases h : Even (n+1)
  · exact (h₁ h).trans (by linarith)
  have hn := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (Nat.not_even_iff_odd.mp h))
  have ha := abs_le.mp (h₀ hn)
  have hb := abs_le.mp (h₂ (hn.add (by decide : Even 2)))
  rw [abs_le]
  constructor <;> linarith

namespace Isolated

variable (I : Isolated C P x₀ x₁ b)
include I D

theorem resolved (hh : BoundedHeat C l)
    (hc : ∀ᶠ n : ℕ in atTop, Even n → ∀ S : RowSpectrum C n, S.lowCount P b = r) :
    ∃ U : ℝ, 0 < U ∧ ∀ t : ℝ, 1 ≤ t → ∀ᶠ n : ℕ in atTop,
      |excitedTrace C P x₁ n t - r| ≤ U * exp (b - t*(b-x₁)) := by
  obtain ⟨V,hV,hv⟩ := D.torus_upper hh one_pos
  have hp := zero_lt_one.trans_le hV
  refine ⟨3*V,by positivity,?_⟩
  intro t ht
  let E := exp (b - t*(b-x₁))
  let K := V * E
  have hE : 0 < E := exp_pos _
  have hK : 0 < K := mul_pos hp hE
  let F (n : ℕ) := exp (t*x₁) * (torusValue C l n t - exp (-t*x₀))
  have he : ∀ᶠ n : ℕ in atTop, Even n → |F n-r| ≤ K := by
    filter_upwards [hc,I.estimate D hE ht le_rfl,eventually_gt_atTop 0] with n hn hi hn₀
    intro he
    obtain ⟨S⟩ := row_spectrum C n
    rw [← hn he S]
    exact (hi he S).trans ((mul_le_mul_of_nonneg_left (hv n hn₀) hE.le).trans_eq (mul_comm _ _))
  have hs : ∀ᶠ n : ℕ in atTop, F (n+1)-F n ≤ K := by
    filter_upwards [D.step_small hh (by linarith : 0 < t)
      (show 0 < K/exp (t*x₁) by positivity)] with n hn
    rw [lt_div_iff₀ (exp_pos _)] at hn
    unfold F
    linarith
  have ht₀ := (((I.ground.const_mul (-t)).rexp).const_sub (exp (-t*x₀))).const_mul (exp (t*x₁))
  rw [sub_self,mul_zero] at ht₀
  filter_upwards [parity_bound he hs hK.le,ht₀.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < K by rwa [abs_zero]))] with n hn hn'
  refine (abs_sub_le _ (F n) _).trans (le_trans (b := K+2*K) (add_le_add ?_ hn) ?_)
  · unfold F
    rw [excitedTrace,← mul_sub,sub_sub_sub_cancel_left]
    exact le_of_lt hn'
  change K+2*K ≤ 3*V*E
  unfold K
  linarith

end Isolated

end Quench.Potts
end
