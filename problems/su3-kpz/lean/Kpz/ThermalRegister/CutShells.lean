import Kpz.ThermalCurrent.Lower

/-!
# A lower bound at one of finitely many frequency scales

A cut at size s has norm at most B s² and current overlap at least A s.
Splitting the spectrum into a central interval, finitely many annuli,
and an outer interval forces an excess of current mass at one of these
scales. No upper power law for the frequency distribution is assumed.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
open Kpz.ThermalTransport

namespace Kpz.ThermalCurrent

variable {X : ThermalTransport.Spectrum}

namespace Cut

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H} {x : H}
  (R : Cut V x) (hv : Inputs.UGroup V) (hp : Inputs.SpecRes V P)

include hv hp

/-- The radii increase by a factor of eight. At the critical exponent
the corresponding bounds on the pairing decrease by a factor of two. -/
theorem finite_tail {M t : ℝ} (hM : 0 < M) (ht : 0 < t) (n : ℕ)
    (h : ∀ i : ℕ, i ≤ n → let w := (2:ℝ)^i * t
      (hp.sm x).real (Icc (-(w^3)) (w^3)) ≤ M*w^2) :
    ‖⟪x,P (Icc (-(t^3)) (t^3))ᶜ R.b⟫_ℂ‖ ≤
      16*M/t + 2*‖x‖^2 / ((2:ℝ)^n*t)^3 := by
  induction n generalizing t with
  | zero =>
    have hb := R.away_pairing hv hp (by positivity : 0 < t^3)
      (measurableSet_Icc (a := -(t^3)) (b := t^3)).compl
      (fun _ h => le_of_not_gt fun hc => h (abs_le.mp hc.le))
    have hu := measureReal_mono (μ := hp.sm x) (subset_univ (Icc (-(t^3)) (t^3))ᶜ)
    rw [hp.sm_real_univ] at hu
    rw [pow_zero,one_mul]
    exact hb.trans ((by gcongr : _ ≤ 2*‖x‖^2 / t^3).trans
      (le_add_of_nonneg_left (by positivity)))
  | succ n ih =>
    let A := Icc (-(t^3)) (t^3)
    let B := Icc (-((2*t)^3)) ((2*t)^3)
    have hA : MeasurableSet A := measurableSet_Icc
    have hB : MeasurableSet B := measurableSet_Icc
    have hlt : t^3 ≤ (2*t)^3 := pow_le_pow_left₀ ht.le (by linarith) _
    have hsub : A ⊆ B := Icc_subset_Icc (neg_le_neg hlt) hlt
    have hs : Aᶜ = (B \ A) ∪ Bᶜ := by
      ext z
      constructor
      · intro hz
        exact if hb : z ∈ B then Or.inl ⟨hb,hz⟩ else Or.inr hb
      · rintro (hz | hz)
        · exact hz.2
        · exact fun h => hz (hsub h)
    have hd : Disjoint (B \ A) Bᶜ := disjoint_left.mpr fun _ hu hv => hv hu.1
    have hm : (hp.sm x).real (B \ A) ≤ M*(2*t)^2 :=
      (measureReal_mono sdiff_subset).trans (by simpa [B] using h 1 (by omega))
    have he : ‖⟪x,P (B \ A) R.b⟫_ℂ‖ ≤ 8*M/t := by
      have hb := R.away_pairing hv hp (by positivity : 0 < t^3) (hB.diff hA)
        (fun _ h => le_of_not_gt fun hc => h.2 (abs_le.mp hc.le))
      exact hb.trans ((by gcongr : _ ≤ 2*(M*(2*t)^2) / t^3).trans_eq (by field_simp; ring))
    have hu := ih (t:=2*t) (by positivity) (by
      intro i hi
      simpa only [pow_succ,mul_assoc] using h (i+1) (by omega))
    change ‖⟪x,P Aᶜ R.b⟫_ℂ‖ ≤ _
    rw [hs,hp.union (hB.diff hA) hB.compl hd,add_apply,inner_add_right]
    refine (norm_add_le ..).trans ((add_le_add he hu).trans_eq ?_)
    rw [pow_succ (2:ℝ) n,mul_assoc ((2:ℝ)^n) 2 t]
    ring

theorem finite_pairing {M t : ℝ} (hM : 0 < M) (ht : 0 < t) (n : ℕ)
    (h : ∀ i : ℕ, i ≤ n → let w := (2:ℝ)^i * t
      (hp.sm x).real (Icc (-(w^3)) (w^3)) ≤ M*w^2) :
    ‖⟪x,R.b⟫_ℂ‖ ≤ Real.sqrt M * t * ‖R.b‖ +
      (16*M/t + 2*‖x‖^2 / ((2:ℝ)^n*t)^3) := by
  let A := Icc (-(t^3)) (t^3)
  have hA : MeasurableSet A := measurableSet_Icc
  have h₀ : (hp.sm x).real A ≤ M*t^2 := by simpa [A] using h 0 (Nat.zero_le _)
  have hn : ‖P A x‖ ≤ Real.sqrt M * t := by
    rw [hp.sm_real _ hA] at h₀
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hM.le,Real.sqrt_sq ht.le]
      using Real.sqrt_le_sqrt h₀
  have hs : R.b = P A R.b + P Aᶜ R.b := by
    rw [← add_apply,← hp.union hA hA.compl disjoint_compl_right,
      union_compl_self,hp.univ,one_apply_eq_self]
  conv_lhs => rw [hs,inner_add_right]
  rw [← hp.inner_proj_left hA]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
    (R.finite_tail hv hp hM ht n h))

end Cut

end Kpz.ThermalCurrent
