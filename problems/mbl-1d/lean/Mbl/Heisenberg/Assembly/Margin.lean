module

public import Mbl.Heisenberg.Assembly.Geometry

/-!
# Stability of the local cut conditions

Changing the fields by h changes any bare difference on a set S by
at most |S|h. On each active core the larger cut domains therefore
contain the entire field neighborhood used in the spectral estimate.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Mbl.Memory

variable {b : Grid} {u : ℝ} {I : Finset ℤ} {x y : Sample}

lemma bare_energy_variation (s : Config I) {h : ℝ} (hx : ∀ i ∈ I, |x i-y i| ≤ h) :
    |energy I 1 x s - energy I 1 y s| ≤ I.card*(h/2) := by
  rw [energy,energy,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hv (i : ↥I) (_ : i ∈ (univ : Finset ↥I)) :
      |1*x i/2*Ising.spin i s - 1*y i/2*Ising.spin i s| ≤ h/2 := by
    rw [← sub_mul,one_mul,one_mul,← sub_div,abs_mul,abs_div,
      show |Ising.spin i s| = 1 by unfold Ising.spin; split <;> simp,
      mul_one,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hx _ i.property) (by norm_num)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hv

lemma power_saving (hu : 1 ≤ u) {p q : ℕ} (h : p+1 ≤ q) :
    u*(u^q)⁻¹ ≤ (u^p)⁻¹ := by
  have hp : 0 < u := by linarith
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_comm,← pow_succ]
  exact pow_le_pow_right₀ hu h

lemma margin_size (hu : 1 ≤ u) (hc : (I.card:ℝ) ≤ u) :
    (I.card:ℝ)*(u^200)⁻¹ ≤ (u^64)⁻¹ := by
  have hp : 0 < u := by linarith
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    (power_saving hu (by decide))

lemma clean_margin (hu : 1 ≤ u) (hc : (I.card:ℝ) ≤ u)
    (hy : Clean I 1 (2*(u^64)⁻¹) y) (hx : ∀ z ∈ I, |x z-y z| ≤ (u^200)⁻¹) :
    Clean I 1 (u^64)⁻¹ x := by
  intro s t hne
  have ha := abs_le.mp (bare_energy_variation s hx)
  have hb := abs_le.mp (bare_energy_variation t hx)
  have hm := margin_size hu hc
  have hg := hy s t hne
  rcases le_abs.mp hg with h | h
  · exact le_trans (by linarith only [ha,hb,hm,h] :
      (u^64)⁻¹ ≤ energy I 1 x s - energy I 1 x t) (le_abs_self _)
  · exact le_trans (by linarith only [ha,hb,hm,h] :
      (u^64)⁻¹ ≤ -(energy I 1 x s - energy I 1 x t)) (neg_le_abs _)

lemma perturbation_size (hu : 2^20 ≤ u) :
    (u^1000)⁻¹ + (u^1000)⁻¹ + (u^4096)⁻¹*u ≤ (u^900)⁻¹ := by
  have hu' : 1 ≤ u := by linarith
  have hp : 0 < u := by linarith
  have ha := power_saving (p := 1000) (q := 4096) hu' (by decide)
  have hb := power_saving (p := 900) (q := 1000) hu' (by decide)
  have hc := mul_le_mul_of_nonneg_right (show 3 ≤ u by linarith)
    (show 0 ≤ (u^1000)⁻¹ by positivity)
  linarith only [ha,hb,hc]

namespace Windows

variable (w : Windows b) (k : ℤ) (hk : k ∈ b.cells) (i j : Fin w.t)
    (hu : 2^20 ≤ u) (hB : (2:ℝ)^(6*b.B) ≤ u)

include hk hB

lemma fields_le : ((w.fields k i j).card:ℝ) ≤ u := by
  have hc := w.fields_card k hk i j
  have h : (w.fields k i j).card ≤ 2^(6*b.B) :=
    (show (w.fields k i j).card ≤ 6*b.B by omega).trans Nat.lt_two_pow_self.le
  exact (show ((w.fields k i j).card:ℝ) ≤ (2:ℝ)^(6*b.B) by exact_mod_cast h).trans hB

lemma fields_pow : (2:ℝ)^(w.fields k i j).card ≤ u := by
  have hc := w.fields_card k hk i j
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show (w.fields k i j).card ≤ 6*b.B by omega)).trans hB

include hu

theorem margin (hy : y ∈ w.active u k i j)
    (hx : ∀ z ∈ w.fields k i j, |x z-y z| ≤ (u^200)⁻¹) : x ∈ w.domain u k i j := by
  have hu' : 1 ≤ u := by linarith
  have hp : 0 < u := by linarith
  have hsmall : (u^200)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu')
  have hb (z : ℤ) (hz : z ∈ w.fields k i j) : |x z| ≤ 2 := by
    have h₀ := abs_add_le (x z-y z) (y z)
    rw [sub_add_cancel] at h₀
    exact h₀.trans (by linarith [hy.1 z hz,hx z hz])
  have hcut (c : Cut) (hs : c.sites ⊆ w.fields k i j)
      (hg : Clean c.sites 1 (2*(u^64)⁻¹) y) : x ∈ c.domain u := by
    have hc : (c.sites.card:ℝ) ≤ (w.fields k i j).card := by exact_mod_cast card_le_card hs
    exact ⟨fun z hz => hb z (hs hz),clean_margin hu'
      (hc.trans (w.fields_le k hk i j hB)) hg (fun z hz => hx z (hs hz))⟩
  exact ⟨hb,fun h => hcut _ (w.left_sites k i j h) (hy.2.1 h),
    fun h => hcut _ (w.right_sites k i j h) (hy.2.2 h)⟩

lemma active_domain (hy : y ∈ w.active u k i j) : y ∈ w.domain u k i j := by
  have hp : 0 < u := by linarith
  exact w.margin k hk i j hu hB hy (fun z _ => by simp; positivity)

end Windows
end Mbl.Heisenberg.Rotation
