import Kpz.ThermalTransport.WaveScales
import Kpz.ThermalTransport.Arcs

/-!
# Filling the gaps between integer observation times

The observation times are powers of the positive integers. For fixed
exponent the ratio of consecutive times is bounded uniformly, so
testing all such times suffices even for estimates uniform in momentum.
-/

noncomputable section

open Filter

namespace Kpz.ThermalTransport.WaveScales

lemma select_radius {E J : ℕ} (he : 1 ≤ E) (hj : 1 ≤ J)
    {w : ℝ} (hw : 0 < w) (h : (J:ℝ)^E * w ≤ 1/2) :
    ∃ r : ℕ, J ≤ r ∧ (r:ℝ)^E * w ≤ 1/2 ∧ 1 ≤ (2*2^E) * w * (r:ℝ)^E := by
  have hh : ∃ n : ℕ, 1/2 < (n:ℝ)^E * w := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((1/2)/w)
    have hp : (n:ℝ) ≤ (n:ℝ)^E := by exact_mod_cast Nat.le_pow he
    exact ⟨n,(div_lt_iff₀ hw).mp (hn.trans_le hp)⟩
  have hj' : J < Nat.find hh := by
    by_contra! hj'
    have hf := Nat.find_spec hh
    exact (not_le.mpr hf) (le_trans (by gcongr) h)
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hh ≠ 0 by omega)
  have hr' : J ≤ r := by omega
  refine ⟨r,hr',le_of_not_gt (Nat.find_min hh (by omega : r < Nat.find hh)),?_⟩
  have hl := Nat.find_spec hh
  rw [hr,Nat.cast_succ] at hl
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hj.trans hr'
  have hb : ((r:ℝ)+1)^E * w ≤ (2*(r:ℝ))^E * w := by gcongr; linarith
  rw [mul_pow] at hb
  linarith

lemma interpolation {p w r : ℝ} {B E : ℕ} (hp : 0 ≤ p)
    (he : (E:ℝ) * p ≤ B) (hw : 0 < w) (hr : 1 ≤ r)
    (h : 1 ≤ (2*2^E) * w * r^E) :
    (r^B)⁻¹ ≤ (2*2^E:ℝ)^p * w^p := by
  have hr' := zero_lt_one.trans_le hr
  have h₀ := Real.one_le_rpow h hp
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hw.le,← Real.rpow_natCast_mul hr'.le] at h₀
  have hl := Real.rpow_le_rpow_of_exponent_le hr he
  rw [Real.rpow_natCast] at hl
  rw [← one_div,div_le_iff₀ (by positivity)]
  exact h₀.trans (mul_le_mul_of_nonneg_left hl (by positivity))

variable {Ψ : ℝ → ℝ → ℝ}

def Bounds (Ψ : ℝ → ℝ → ℝ) (E B : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ k w : ℝ,
    0 < w → (r:ℝ)^E * w ≤ 1/2 → Ψ k w ≤ C * ((r:ℝ)^B)⁻¹

theorem Bounds.power {p : ℝ} {B E : ℕ} (h : Bounds Ψ E B)
    (he : 1 ≤ E) (hp : 0 ≤ p) (hb : (E:ℝ)*p ≤ B) :
    ∃ C w₀ : ℝ, 0 < C ∧ 0 < w₀ ∧ w₀ ≤ 1 ∧
      ∀ k w : ℝ, 0 < w → w ≤ w₀ → Ψ k w ≤ C * w^p := by
  obtain ⟨D,hD,hd⟩ := h
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hd.and (eventually_ge_atTop 1))
  have hj := (hJ J le_rfl).2
  have hj' : (0:ℝ) < J := by exact_mod_cast hj
  refine ⟨D*(2*2^E:ℝ)^p,min 1 ((1/2)/(J:ℝ)^E),by positivity,by positivity,
    min_le_left _ _,?_⟩
  intro k w hw hw'
  have h₁ := (le_div_iff₀ (show 0 < (J:ℝ)^E by positivity)).mp
    (hw'.trans (min_le_right _ _))
  rw [mul_comm] at h₁
  obtain ⟨r,hr,h₂,h₃⟩ := select_radius he hj hw h₁
  rw [mul_assoc]
  exact ((hJ r hr).1 k w hw h₂).trans (mul_le_mul_of_nonneg_left
    (interpolation hp hb hw (by exact_mod_cast hj.trans hr) h₃) hD.le)

theorem upper (h : ∀ n : ℕ, 1 ≤ n → Bounds Ψ (duration n n) (2*gain n n)) :
    UpperArc Ψ := by
  intro δ hδ
  let p := 2/3 - min δ (1/3)
  have hp : 0 ≤ p := by unfold p; linarith [min_le_right δ ((1:ℝ)/3)]
  have hp' : p < 2/3 := sub_lt_self _ (by positivity)
  obtain ⟨n,hn,he⟩ := exponent hp'
  obtain ⟨C,w₀,hC,h₀,h₁,hh⟩ := (h n hn).power (duration_pos n n) hp he
  refine ⟨C,w₀,hC,h₀,fun k w hw hw' => (hh k w hw hw').trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hw
    (hw'.trans h₁) (sub_le_sub_left (min_le_left _ _) _)) hC.le

end Kpz.ThermalTransport.WaveScales
