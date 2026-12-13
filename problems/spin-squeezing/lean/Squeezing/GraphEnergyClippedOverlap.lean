module

public import Squeezing.GraphEnergyClippedWalk

@[expose] public section

/-!
# From a local mixture to a common reference intensity

The bond with the smallest spin difference controls all other bonds.
A uniform overlap of their Fourier symbols is enough.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)


theorem overlap_lower {m : Γ} (hm : m ≠ 0) (h : ∀ e, e ≠ 0 → bond A m ≤ bond A e) :
    volume Γ * (p.average A - bond A m) ≤
      ∑ k, step m k * (p.rate k * (p.mixture A k - bond A m)) := by
  have he (k : Mode Γ) :
      step m k * (p.rate k * (p.mixture A k - bond A m)) =
        ∑ e, p.w e * (bond A e - bond A m) * (step m k * step e k) := by
    rw [mul_sub (p.rate k),p.mixture_eq,rate,Finset.sum_mul,←sum_sub_distrib,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [sum_comm]
  have hv : volume Γ * (p.average A - bond A m) =
      ∑ e, p.w e * (bond A e - bond A m) * volume Γ := by
    rw [average,←sum_mul]
    simp only [mul_sub,sum_sub_distrib,←sum_mul,p.total,one_mul]
    ring
  rw [hv]
  apply sum_le_sum
  intro e _
  rw [←Finset.mul_sum]
  by_cases he : e = 0
  · simp [he,p.zero]
  exact mul_le_mul_of_nonneg_left (overlap he hm)
    (mul_nonneg (p.nonneg e) (sub_nonneg.mpr (h e he)))

theorem minimum_gap (ha : Valid A) {m : Γ} (hm : m ≠ 0)
    (h : ∀ e, e ≠ 0 → bond A m ≤ bond A e) :
    volume Γ * (p.average A - bond A m) ≤ 4*p.deficit A := by
  have hu (k : Mode Γ) : step m k * (p.rate k * (p.mixture A k - bond A m)) ≤
      2 * (step m k * (p.mixture A k - bond A m)) := by
    by_cases hk : k = 0
    · simp [hk,step_zero]
    rw [mul_left_comm _ (p.rate k)]
    exact mul_le_mul_of_nonneg_right (p.rate_le k) (mul_nonneg (step_nonneg _ _)
      (sub_nonneg.mpr (p.mixture_ge ha h m hm hk)))
  have hg : ∑ k, step m k * (p.mixture A k-bond A m) =
      ∑ k, step m k * (p.mixture A k-A k) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,sum_step hm,bond_pair]
  refine (p.overlap_lower hm h).trans ((sum_le_sum fun k _ => hu k).trans ?_)
  rw [←Finset.mul_sum,hg,deficit,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hh := mul_le_mul_of_nonneg_left (show p.mixture A k-A k ≤ p.excess A k from
    le_max_left _ _) (step_nonneg m k)
  linarith only [hh,mul_le_mul_of_nonneg_right (step_le m k) (p.excess_nonneg A k)]

theorem common_gap (ha : Valid A) {b : ℝ} (hb : b ≤ p.average A) :
    (∑ k ∈ univ.erase (0 : Mode Γ), max (b-A k) 0) ≤ 5*p.deficit A := by
  obtain ⟨m,hm,h⟩ := p.exists_minimum A
  have hmin := p.minimum_le h
  have ht (k : Mode Γ) : (if k = 0 then 0 else max (b-A k) 0) ≤
      (p.average A - bond A m) + p.excess A k := by
    have hn := p.excess_nonneg A k
    split
    · linarith only [hn,hmin]
    rename_i hk
    refine max_le ?_ (add_nonneg (sub_nonneg.mpr hmin) hn)
    linarith only [hb,p.mixture_ge ha h m hm hk,
      show p.mixture A k-A k ≤ p.excess A k from le_max_left _ _]
  have hs := sum_le_sum (s:=univ) fun k _ => ht k
  rw [sum_add_distrib,sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul] at hs
  have he : ∑ k, (if k = 0 then 0 else max (b-A k) 0) =
      ∑ k ∈ univ.erase (0 : Mode Γ), max (b-A k) 0 := by
    rw [←sum_erase_add _ _ (mem_univ (0:Mode Γ)),ite_eq_left rfl,add_zero]
    exact sum_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1
  rw [he] at hs
  change _ ≤ volume Γ * _ + p.deficit A at hs
  linarith only [hs,p.minimum_gap ha hm h]

end Walk


end Squeezing.GraphEnergy.Clipped
