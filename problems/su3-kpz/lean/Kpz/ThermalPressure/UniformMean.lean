import Kpz.ThermalPressure.ProfileSum

/-!
# From the coefficients to the value at one momentum

The value of a function of the momentum of a cell is compared with the transform of the limiting
covariance. The hypotheses are a modulus of continuity on a scale slightly finer than `1/N²` and the
limit of the cosine coefficients on the scale `N²`, while the sine coefficients are small. The second
part passes from a cell to a site: the other momenta that belong to a small momentum of a cell are
not small, and there the function of the site is bounded.
-/

noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology

namespace Kpz.ThermalPressure.Fejer
open Kpz.Fibre Kpz.Transport Kpz.ThermalTransport

/-- A modulus of continuity on one period gives a modulus on the line. -/
lemma modulus_periodic {V : ℝ → ℝ} (hp : Function.Periodic V (2*π)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : ∀ k l, |k| ≤ π → |l| ≤ π → |V k - V l| ≤ a + b*|k-l|) {k : ℝ} (hk : |k| ≤ π)
    (l : ℝ) : |V k - V l| ≤ 2*a + b*|k-l| := by
  have hπ := pi_pos
  rcases le_or_gt |l| π with hl | hl
  · linarith [h k l hk hl]
  obtain ⟨j,hj⟩ := Joint.exists_shift l
  obtain ⟨l',hl'⟩ : ∃ l', l' = l + j*(2*π) := ⟨_,rfl⟩
  rw [← hl'] at hj
  have hV : V l' = V l := by rw [hl']; exact hp.int_mul j l
  have hVπ : V (-π) = V π := by
    have := hp (-π)
    rw [show -π+2*π = π by ring] at this
    exact this.symm
  have hπ₁ : |π| ≤ π := (abs_of_pos hπ).le
  have hπ₂ : |-π| ≤ π := by rw [abs_neg]; exact hπ₁
  obtain ⟨hk₁,hk₂⟩ := abs_le.mp hk
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
  rcases lt_abs.mp hl with hl₁ | hl₁
  · have h₁ := h k π hk hπ₁
    have h₂ := h (-π) l' hπ₂ hj
    rw [hVπ,hV] at h₂
    have hjn : j ≤ -1 := by
      have h₃ : (j:ℝ)*(2*π) < 0 := by linarith
      have h₄ : (j:ℝ) < 0 := by
        by_contra h₅
        have := mul_nonneg (not_lt.mp h₅) (by positivity : (0:ℝ) ≤ 2*π)
        linarith
      have h₅ : j < 0 := by exact_mod_cast h₄
      omega
    have hjn' : (j:ℝ)*(2*π) ≤ -1*(2*π) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) (by positivity)
    have h₃ : |k-π| + |-π-l'| ≤ |k-l| := by
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      linarith
    have h₄ := mul_le_mul_of_nonneg_left h₃ hb
    have h₅ := abs_sub_le (V k) (V π) (V l)
    linarith [mul_add b |k-π| |-π-l'|]
  · have h₁ := h k (-π) hk hπ₂
    have h₂ := h π l' hπ₁ hj
    rw [hV] at h₂
    rw [hVπ] at h₁
    have hjn : 1 ≤ j := by
      have h₃ : 0 < (j:ℝ)*(2*π) := by linarith
      have h₄ : 0 < (j:ℝ) := pos_of_mul_pos_left h₃ (by positivity)
      have h₅ : 0 < j := by exact_mod_cast h₄
      omega
    have hjn' : 1*(2*π) ≤ (j:ℝ)*(2*π) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) (by positivity)
    have h₃ : |k-(-π)| + |π-l'| ≤ |k-l| := by
      rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      linarith
    have h₄ := mul_le_mul_of_nonneg_left h₃ hb
    have h₅ := abs_sub_le (V k) (V π) (V l)
    linarith [mul_add b |k-(-π)| |π-l'|]

/-- **The value of a function of the momentum of a cell** at the momentum `θ = p h`. The first error is
the one of the Fejér mean, the second comes from the coefficients and the third from the lattice
sum. -/
lemma cell_error {V g : ℝ → ℝ} (hV : Continuous V) (hp : Function.Periodic V (2*π)) {χ χ₀ N h p a b e₁ e₂ I : ℝ} (hχ : 0 < χ) (hχ₀ : 0 < χ₀) (hN : 0 < N)
    (hh : 0 < h) (hb : 0 ≤ b) (hmod : ∀ l, |V (p*h) - V l| ≤ a + b*|p*h-l|) {L : ℕ} (hL : 0 < L)
    (hcoef : ∀ j < L, |χ/(4*π)*(∫ θ, cos (j*θ)*V θ ∂circleMeasure)/N^2 - χ₀*g (j*h)/2| ≤ e₁)
    (hsin : ∀ j < L, |χ/(4*π)*(∫ θ, sin (j*θ)*V θ ∂circleMeasure)/N^2| ≤ e₁)
    (hlat : |h*∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*g (j*h)) - I| ≤ e₂) :
    |χ*V (p*h)/(2*N^4) - χ₀/(2*(h*N^2))*I| ≤
      χ/(2*N^4)*(a + b*(2*π*log (1+π*L)/L)) + L/N^2*(4*e₁) + χ₀/(2*(h*N^2))*e₂ := by
  have hπ := pi_pos
  have h₁ := mean_error hV hp hb hmod hL
  obtain ⟨c,hc⟩ : ∃ c : ℕ → ℝ, c = fun j : ℕ => χ/(4*π)*(∫ θ, cos (j*θ)*V θ ∂circleMeasure)/N^2 :=
    ⟨_,rfl⟩
  have hcoef' (j : ℕ) (hj : j < L) : |c j - χ₀*g (j*h)/2| ≤ e₁ := by rw [hc]; exact hcoef j hj
  obtain ⟨b',hb'⟩ : ∃ c : ℕ → ℝ, c = fun j : ℕ => χ/(4*π)*(∫ θ, sin (j*θ)*V θ ∂circleMeasure)/N^2 :=
    ⟨_,rfl⟩
  have hsin' (j : ℕ) (hj : j < L) : |b' j| ≤ e₁ := by rw [hb']; exact hsin j hj
  have h₂ : χ/(2*N^4)*mean V L (p*h) =
      (∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*c j + sin (p*(j*h))*b' j))/N^2 := by
    unfold mean
    rw [Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc,hb',show (j:ℝ)*(p*h) = p*(j*h) by ring]
    simp only
    field_simp
    ring
  have h₃ : |(∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*c j + sin (p*(j*h))*b' j))/N^2 -
      χ₀/(2*(h*N^2))*(h*∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*g (j*h)))| ≤
        L/N^2*(4*e₁) := by
    have h₄ : (∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*c j + sin (p*(j*h))*b' j))/N^2 -
        χ₀/(2*(h*N^2))*(h*∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*g (j*h))) =
          (∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*(c j - χ₀*g (j*h)/2) +
            sin (p*(j*h))*b' j))/N^2 := by
      have h₅ : χ₀/(2*(h*N^2))*(h*∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*g (j*h))) =
          (∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*(χ₀*g (j*h)/2)))/N^2 := by
        rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
      rw [h₅,← sub_div,← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h₄,abs_div,abs_of_pos (by positivity : 0 < N^2),div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 4*e₁)
      fun j hj => ?_).trans (le_of_eq (by simp)))
    have hj' := Finset.mem_range.mp hj
    obtain ⟨h₆,h₇⟩ := weight_bounds hj'
    rw [abs_mul,abs_of_nonneg h₆,show 4*e₁ = 2*(e₁+e₁) by ring]
    refine mul_le_mul h₇ ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) (by norm_num)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (hcoef' j hj')
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (hsin' j hj')
  have h₄ : |χ*V (p*h)/(2*N^4) - χ/(2*N^4)*mean V L (p*h)| ≤
      χ/(2*N^4)*(a + b*(2*π*log (1+π*L)/L)) := by
    rw [show χ*V (p*h)/(2*N^4) = χ/(2*N^4)*V (p*h) by ring,← mul_sub,abs_mul,
      abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h₅ : |χ₀/(2*(h*N^2))*(h*∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*g (j*h))) -
      χ₀/(2*(h*N^2))*I| ≤ χ₀/(2*(h*N^2))*e₂ := by
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hlat (by positivity)
  rw [h₂] at h₄
  refine (abs_sub_le _ _ _).trans ((add_le_add h₄ ((abs_sub_le _ (χ₀/(2*(h*N^2))*(h*
    ∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*g (j*h)))) _).trans
      (add_le_add h₃ h₅))).trans (le_of_eq ?_))
  ring

/-- The momentum factor at the momenta of a site that belong to a small momentum of a cell, except
for the small one. -/
lemma momentum_gap {m j : ℕ} (hj : 0 < j) (hjm : j < m) {θ : ℝ} (hθ : |θ| ≤ 1) :
    2 - 2*cos (1/m) ≤ Dk ((θ + 2*π*j)/m)^2 := by
  have hπ := pi_gt_three
  have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_le j).trans_lt hjm
  have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj₂ : (j:ℝ) + 1 ≤ m := by exact_mod_cast hjm
  have hm₁ : (1:ℝ) ≤ m := by linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp hθ
  obtain ⟨z,hz⟩ : ∃ z, z = (θ + 2*π*j)/m := ⟨_,rfl⟩
  have h₃ : 1/m ≤ z := by
    rw [hz]
    refine div_le_div_of_nonneg_right ?_ hm.le
    nlinarith
  have h₄ : z ≤ 2*π - 1/m := by
    rw [hz,le_sub_iff_add_le,← add_div,div_le_iff₀ hm]
    nlinarith
  have h₅ : (0:ℝ) ≤ 1/m := by positivity
  rw [← hz,Dk_sq]
  have h₆ : cos z ≤ cos (1/m) := by
    rcases le_total z π with h | h
    · exact cos_le_cos_of_nonneg_of_le_pi h₅ h h₃
    · rw [← cos_two_pi_sub z]
      exact cos_le_cos_of_nonneg_of_le_pi h₅ (by linarith) (by linarith)
  linarith

/-- **From a cell to a site.** At a small momentum the function of a site is determined by the
function of a cell up to a bounded error. -/
lemma site_error {m : ℕ} [NeZero m] {W : ℝ → ℝ} {χ χ' v B N p G e : ℝ} (hχ' : 0 < χ')
    (hB₀ : 0 ≤ B) (hB : ∀ k, Dk k^2*|W k| ≤ B) (hN : 0 < N) (hp : |p*(m/N^2)| ≤ 1)
    (hfold : m*(χ*v) = χ'*fold m W (p*(m/N^2)))
    (h : |χ*v/(2*N^4) - χ'/m*G| ≤ e) :
    |W (p/N^2)/(2*N^4) - G| ≤ m/χ'*e + m*(B/(2 - 2*cos (1/m)))/N^4 := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hπ := pi_gt_three
  have hc : 0 < 2 - 2*cos (1/m) := by
    have h₁ : cos (1/m) < 1 := by
      have h₂ := cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 1/m) le_rfl
        (((div_le_one hm).mpr (by exact_mod_cast NeZero.one_le)).trans (by linarith)) (by positivity)
      rwa [cos_zero] at h₂
    linarith
  obtain ⟨s,hs⟩ : ∃ s, s = ∑ j ∈ Finset.range (m-1), W ((p*(m/N^2) + 2*π*(j+1:ℕ))/m) := ⟨_,rfl⟩
  have hsplit : fold m W (p*(m/N^2)) = s + W (p/N^2) := by
    unfold fold
    obtain ⟨r,hr⟩ : ∃ r, m = r+1 := ⟨m-1,by have := NeZero.pos m; omega⟩
    have h₁ : p/N^2 = (p*(m/N^2) + 2*π*(0:ℕ))/m := by push_cast; field_simp; ring
    rw [h₁,hs]
    have h₂ : Finset.range m = Finset.range (m-1+1) := by congr 1; omega
    rw [h₂]
    exact Finset.sum_range_succ' (fun j : ℕ => W ((p*(m/N^2) + 2*π*j)/m)) (m-1)
  have hs₁ : |s| ≤ m*(B/(2 - 2*cos (1/m))) := by
    rw [hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => B/(2 - 2*cos (1/m))) fun j hj => ?_).trans ?_)
    · have h₁ := momentum_gap (m := m) (Nat.succ_pos j) (by
        have := Finset.mem_range.mp hj; omega) hp
      rw [le_div_iff₀ hc,mul_comm]
      exact (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans (hB _)
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.sub_le m 1
  rw [hsplit] at hfold
  have h₁ : W (p/N^2)/(2*N^4) - G = m/χ'*(χ*v/(2*N^4) - χ'/m*G) - s/(2*N^4) := by
    have h₂ : W (p/N^2) = m*(χ*v)/χ' - s := by rw [hfold]; field_simp; ring
    rw [h₂]; field_simp; ring
  rw [h₁]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · rw [abs_div,abs_of_pos (by positivity : 0 < 2*N^4)]
    have : 0 < N^4 := by positivity
    calc |s|/(2*N^4) ≤ |s|/N^4 := div_le_div_of_nonneg_left (abs_nonneg s) this (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right hs₁ this.le

end Kpz.ThermalPressure.Fejer
