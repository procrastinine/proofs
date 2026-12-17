import Kpz.ThermalState.FusionInitialRows

/-!
# Testing the rectangular path with a single class sum

For vectors symmetric within rows, the total excess over the
prescribed contents is a sum of positive row symmetrizations.
Vanishing of the total implies every individual content equation.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

def RowSymmetric (ψ : Cfg d (b*m) → ℂ) :=
  ∀ i j : Fin (b*m), i.divNat = j.divNat → swapAction i j ψ = ψ

def OnPath (ψ : Cfg d (b*m) → ℂ) :=
  ∀ p, murphy p ψ = (content p : ℂ) • ψ

lemma OnPath.symmetric (h : OnPath ψ) (hb : b ≤ d) : RowSymmetric ψ := by
  have hh : ∀ p q : Fin (b*m), row hb p = row hb q →
      ∀ w : Cfg d (b*m), ψ (w ∘ swap p q) = ψ w := by
    apply exchange_rows (row_mono hb)
    intro p q hp hy
    refine murphy_fix hp (h p) ?_
    rw [h,content_increment hp hy,Complex.ofReal_add,Complex.ofReal_one]
  exact fun i j he => funext (hh i j (congrArg (Fin.castLE hb) he))

lemma RowSymmetric.initial (h : RowSymmetric ψ) (p : Fin (b*m)) :
    (∑ r ∈ Iio p.divNat, rowSum p (rowSlots m r) ψ) =
      murphy p ψ - (content p : ℂ) • ψ := by
  have h₁ : ∑ q ∈ Iio p \ earlier p, swapAction p q ψ = p.modNat.val • ψ := by
    rw [← own_size p,← sum_const]
    exact sum_congr rfl fun q hq => h _ _ (own_row p q hq).symm
  have h₂ := Finset.sum_sdiff (f:=fun q => swapAction p q ψ) (earlier_subset p)
  rw [h₁] at h₂
  simp only [rowSum,sum_add_distrib,sum_const,Fin.card_Iio,sum_earlier]
  rw [murphy,← h₂,content,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast,
    sub_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  abel

lemma RowSymmetric.within (h : RowSymmetric ψ) (r : Fin b) :
    ∀ i ∈ rowSlots m r, ∀ j ∈ rowSlots m r, swapAction i j ψ = ψ :=
  fun i hi j hj => h i j ((mem_rowSlots.mp hi).trans (mem_rowSlots.mp hj).symm)

lemma not_earlier {p : Fin (b*m)} {r : Fin b} (hr : r ∈ Iio p.divNat) :
    p ∉ rowSlots m r := fun he => (mem_Iio.mp hr).ne (mem_rowSlots.mp he).symm

lemma RowSymmetric.vanish (h : RowSymmetric ψ)
    (he : (∑ p, murphy p ψ) = (∑ p : Fin (b*m), (content p : ℂ)) • ψ)
    (p : Fin (b*m)) (r : Fin b) (hr : r ∈ Iio p.divNat) :
    rowSum p (rowSlots m r) ψ = 0 := by
  have hv : (∑ p : Fin (b*m), ∑ r ∈ Iio p.divNat,
      star ψ ⬝ᵥ rowSum p (rowSlots m r) ψ) = 0 := by
    simp only [← dotProduct_sum,h.initial,sum_sub_distrib,he,← sum_smul,
      sub_self,dotProduct_zero]
  have hn (p : Fin (b*m)) (r : Fin b) (hr : r ∈ Iio p.divNat) :
      0 ≤ star ψ ⬝ᵥ rowSum p (rowSlots m r) ψ :=
    rowSum_nonneg (not_earlier hr) (h.within r)
  have hh := (sum_eq_zero_iff_of_nonneg (fun p _ => sum_nonneg (hn p))).mp hv p (mem_univ p)
  exact rowSum_zero (not_earlier hr) (h.within r)
    ((sum_eq_zero_iff_of_nonneg (hn p)).mp hh r hr)

lemma OnPath.total (h : OnPath ψ) :
    (∑ p, murphy p ψ) = (∑ p : Fin (b*m), (content p : ℂ)) • ψ := by
  rw [sum_smul]
  exact sum_congr rfl fun p _ => h p

theorem RowSymmetric.onPath (h : RowSymmetric ψ)
    (he : (∑ p, murphy p ψ) = (∑ p : Fin (b*m), (content p : ℂ)) • ψ) :
    OnPath ψ := by
  intro p
  exact sub_eq_zero.mp ((h.initial p).symm.trans (sum_eq_zero (h.vanish he p)))

end Kpz.ThermalState.Fusion
