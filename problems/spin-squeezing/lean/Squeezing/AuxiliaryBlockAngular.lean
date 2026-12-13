module

public import Squeezing.LayerConcentrated

@[expose] public section

/-!
# A weak field on a large spin multiplet

In an irreducible spin-j sector the axial charge takes each integer
from -j to j once. Discrete summation by parts gives the normalized
angular response exactly, including the endpoint corrections.
-/

noncomputable section
namespace Squeezing.AuxiliaryBlock

open Layer.Thermal Filter
open scoped Topology

variable {n j : ℕ} {t w : ℝ}

def band (j : ℕ) (t : ℝ) := ∑ k ∈ charges j, Real.exp (t*k)

def first (j : ℕ) (t : ℝ) := ∑ k ∈ charges j, (k:ℝ)*Real.exp (t*k)

def angular (n j : ℕ) (w : ℝ) := first j (w/volume n) / band j (w/volume n) / volume n

def endpoints (w r h : ℝ) :=
  ((r+h)*Real.exp (w*(r+h)) + r*Real.exp (-(w*r))) /
    (Real.exp (w*(r+h)) - Real.exp (-(w*r)))

def offset (w h : ℝ) := h*Real.exp (w*h)/(Real.exp (w*h)-1)

def response (w r : ℝ) := endpoints w r 0 - 1/w

theorem band_pos (j : ℕ) (t : ℝ) : 0 < band j t :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0,zero_charge j⟩

theorem telescope (j : ℕ) (f : ℤ → ℝ) :
    (∑ k ∈ charges j, (f (k+1)-f k)) = f (j+1)-f (-(j:ℤ)) := by
  have he : (∑ k ∈ Finset.range (2*j+1),
      (f (((k+1:ℕ):ℤ)-j)-f ((k:ℤ)-j))) =
      ∑ k ∈ charges j, (f (k+1)-f k) := by
    refine Finset.sum_bij' (fun k _ => (k:ℤ)-j)
      (fun k _ => (k+j).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range,charges,Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [Finset.mem_range,charges,Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk
      omega
    · intro k hk
      simp only [charges,Finset.mem_Icc] at hk
      omega
    · intro k hk
      rw [show ((k+1:ℕ):ℤ)-j = (k:ℤ)-j+1 by omega]
  rw [←he,Finset.sum_range_sub (fun k => f ((k:ℤ)-j)),
    show ((2*j+1:ℕ):ℤ)-j = j+1 by omega,Int.natCast_zero,zero_sub]

theorem band_identity (j : ℕ) (t : ℝ) :
    (Real.exp t-1)*band j t = Real.exp (t*((j:ℝ)+1))-Real.exp (-(t*j)) := by
  have h := telescope j (fun k => Real.exp (t*k))
  push_cast at h
  simp only [mul_add,mul_one,mul_neg,Real.exp_add] at h
  rw [band,Finset.mul_sum]
  rw [mul_add t _ 1,mul_one,Real.exp_add]
  apply Eq.trans _ h
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem first_identity (j : ℕ) (t : ℝ) :
    (Real.exp t-1)*first j t + Real.exp t*band j t =
      ((j:ℝ)+1)*Real.exp (t*((j:ℝ)+1)) + j*Real.exp (-(t*j)) := by
  have h := telescope j (fun k => (k:ℝ)*Real.exp (t*k))
  push_cast at h
  simp only [mul_add,mul_one,mul_neg,Real.exp_add,neg_mul,sub_neg_eq_add] at h
  rw [first,band,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  rw [mul_add t _ 1,mul_one,Real.exp_add]
  apply Eq.trans _ h
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem angular_bound (hn : 0 < n) (hj : j ∈ Finset.range (n+1)) (w : ℝ) :
    |angular n j w| ≤ 1/2 := by
  have ht := volume_pos hn
  have hb := band_pos j (w/volume n)
  apply le_trans _ (radius_bound hn hj).2
  rw [angular,abs_div,abs_div,abs_of_pos ht,abs_of_pos hb,radius]
  apply div_le_div_of_nonneg_right _ ht.le
  rw [div_le_iff₀ hb,first,band,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  simp only [charges,Finset.mem_Icc] at hk
  rw [abs_le]
  exact_mod_cast hk

theorem angular_formula (hn : 0 < n) (j : ℕ) (hw : 0 < w) :
    angular n j w = endpoints w (radius n j) (1/volume n) - offset w (1/volume n) := by
  have ht := volume_pos hn
  have hh : 0 < Real.exp (w/volume n)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hb := band_pos j (w/volume n)
  have he := first_identity j (w/volume n)
  rw [angular,endpoints,offset,radius,
    show w*((j:ℝ)/volume n+1/volume n) = w/volume n*(j+1:ℝ) by ring,
    show w*((j:ℝ)/volume n) = w/volume n*j by ring,mul_one_div,←band_identity]
  rw [div_mul_eq_mul_div w _ (j+1:ℝ),div_mul_eq_mul_div w _ (j:ℝ)] at he
  field_simp
  linear_combination he

theorem response_eq (w r : ℝ) :
    response w r = r / Real.tanh (w*r) - 1/w := by
  have hp : 0 < Real.exp (w*r) + Real.exp (-(w*r)) := by positivity
  rw [response,endpoints,add_zero,Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,
    div_div_eq_mul_div]
  congr 1
  field_simp

end Squeezing.AuxiliaryBlock
