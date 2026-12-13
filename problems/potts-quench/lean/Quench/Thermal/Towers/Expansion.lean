module

public import Quench.Thermal.Towers.Frequency

/-!
# The chiral tests as limits of monomials

An ordinary binomial series supplies the singular factor at each
endpoint. We sum only its Fourier readings, so the absolute estimate
for a shifted pole suffices to justify the limit. The finite
polynomials multiplying that factor satisfy a first-order recurrence.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

def factorAt (o : Offsets) (j : ℕ) :=
  (o.B-1) * R o.B 1 j / (J j * Gamma o.B)

def kernel (o : Offsets) : ℕ → ℝ → ℝ
  | 0, x => Gamma o.B * Gamma x / Gamma (x+o.B)
  | j+1, x => kernel o j (x+1) + o.factorAt j * (Gamma o.B * Gamma x / Gamma (x+o.B))

def trial (o : Offsets) (a : ℝ) (m j : ℕ) (z : ℝ) :=
  sin (π*(1-a+z)) / π * o.kernel j (1-a+z+m)

def monomial (o : Offsets) (a : ℝ) (m n : ℕ) (z : ℝ) :=
  (R (1-o.B) 1 n / Gamma (1-o.B) * (-1:ℝ)^(n+m)) *
      raw (1-a+(n+m:ℕ)) z

variable {o : Offsets} {a v z : ℝ} {i : ℕ}

theorem monomial_eq (ha : o.Family a) (hz : o.Frequency i z) (m n : ℕ) :
    o.monomial a m n z = sin (π*(1-a+z)) / (π*Gamma (1-o.B)) *
      betaTerm (1-o.B) (1-a+z+m) n := by
  have hu := ha.nonPole hz m n
  have hp := pi_pos
  have hg := Gamma_pos_of_pos o.beta_range.1
  have hs : sin (π*(1-a+(n+m:ℕ)+z)) =
      (-1:ℝ)^(n+m) * sin (π*(1-a+z)) := by
    rw [show π*(1-a+(n+m:ℕ)+z) = π*(1-a+z) + ((n+m:ℕ):ℝ)*π by ring,sin_add_nat_mul_pi]
  have hh : 1-a+((n+m:ℕ):ℝ)+z = n+(1-a+z+m) := by push_cast;ring
  rw [monomial,raw,sinc_of_ne_zero (mul_ne_zero hp.ne' (hh.symm ▸ hu)),hs,hh,betaTerm]
  have he : (-1:ℝ)^(n+m) * (-1:ℝ)^(n+m) = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  rw [mul_assoc _ ((-1:ℝ)^(n+m)),← mul_div_assoc,← mul_assoc ((-1:ℝ)^(n+m)),he]
  field_simp

theorem monomial_sum (ha : o.Family a) (hz : o.Frequency i z) (m : ℕ) :
    HasSum (fun n => o.monomial a m n z) (o.trial a m 0 z) := by
  let x := 1-a+z+m
  have hh := (betaSeries_hasSum o.beta_range x).mul_left
    (sin (π*(1-a+z)) / (π*Gamma (1-o.B)))
  rw [betaSeries_eq o.beta_range (ha.nonPole hz m),sub_sub_cancel,
    show x+1-(1-o.B) = x+o.B by ring] at hh
  have hg := Gamma_pos_of_pos o.beta_range.1
  have he : sin (π*(1-a+z)) / (π*Gamma (1-o.B)) *
      (Gamma (1-o.B) * Gamma o.B * Gamma x / Gamma (x+o.B)) = o.trial a m 0 z := by
    rw [trial,kernel]
    unfold x
    field_simp
  rw [he] at hh
  exact hh.congr_fun (monomial_eq ha hz m)

theorem monomial_decay (ha : o.Family a) (hv : v ∈ Ioo 0 o.B) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, o.Decay v
      (fun z => ∑ n ∈ Finset.range N, o.monomial a m n z) C := by
  obtain ⟨C,hC,h⟩ := majorant_valid ha hv m
  have hg := Gamma_pos_of_pos o.beta_range.1
  have hp := mul_pos pi_pos hg
  refine ⟨(π*Gamma (1-o.B))⁻¹ * C,mul_nonneg (inv_pos.mpr hp).le hC,fun N i z hz => ?_⟩
  have ht := betaTerm_sum o.beta_range (1-a+z+m)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (n : ℕ) : |o.monomial a m n z| ≤
      (π*Gamma (1-o.B))⁻¹ * |betaTerm (1-o.B) (1-a+z+m) n| := by
    rw [monomial_eq ha hz,abs_mul,abs_div,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (abs_sin_le_one _) hp.le).trans_eq (one_div _))
      (abs_nonneg _)
  refine (Finset.sum_le_sum fun n _ => he n).trans ?_
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((ht.abs.sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans
    ((le_abs_self _).trans (h i z hz))) (inv_pos.mpr hp).le

theorem generated_base (ha : o.Family a) (hv : v ∈ Ioo 0 o.B) (m : ℕ) :
    o.Generated v (o.trial a m 0) := by
  obtain ⟨C,hC,h⟩ := monomial_decay ha hv m
  refine Generated.limit hC (fun N => ?_) h fun i z hz => (monomial_sum ha hz m).tendsto_sum_nat
  exact Generated.sum (F := o.monomial a m) (fun n => (Generated.basic _).scale _) N

theorem generated (ha : o.Family a) (hv : v ∈ Ioo 0 o.B) (m j : ℕ) :
    o.Generated v (o.trial a m j) := by
  induction j generalizing m with
  | zero => exact generated_base ha hv m
  | succ j ih =>
    have he : o.trial a m (j+1) =
        fun z => o.trial a (m+1) j z + o.factorAt j * o.trial a m 0 z := by
      funext z
      simp only [trial,kernel,Nat.cast_succ,← add_assoc]
      ring
    rw [he]
    exact (ih (m+1)).add ((generated_base ha hv m).scale _)

end Offsets

end Quench.Tower
end
