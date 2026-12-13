import Kpz.Profile.JetMoment

/-!
# The two branches in the fusion rule

The difference of the currents at consecutive widths can be evaluated
one vertex at a time. The terms involving the other heights cancel
after summation over the heights. The resulting pairing uses the row
transition and its transpose with the same coefficients.
-/

noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

variable {d : ℕ}


abbrev Plane (d : ℕ) := Fin (d-1)

def lateral (a : Plane d) (n : ℕ) : ℝ :=
  1 - branch d (height a) ((n:ℝ)+1)

def vertical (a b : Plane d) (n : ℕ) : ℝ :=
  if a.val + 1 = b.val ∨ b.val + 1 = a.val then
    branch d (height a) ((n:ℝ)+1)
  else 0

def adjoint (j : Fin 2) (a : Plane d) (n : ℕ) : ℝ → ℝ :=
  green d (height a) j ((n:ℝ)+1)

variable (a b : Plane d) (j : Fin 2) (n : ℕ)

lemma lateral_mul (u : ℝ) :
    lateral a n * adjoint j a n u = widthGreen d (height a) j ((n:ℝ)+1) u :=
  (widthGreen_eq (height_lt a).le (by positivity) j u).symm

lemma probability : branch d (height a) ((n:ℝ)+1) ∈ Ico (0:ℝ) 1 := by
  have he : 0 ≤ (d:ℝ) - height a := sub_nonneg.mpr (by exact_mod_cast (height_lt a).le)
  unfold branch
  have hx : 0 < (n:ℝ)+1 + d - height a := by linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) d)]

lemma lateral_mem : lateral a n ∈ Ioc (0:ℝ) 1 :=
  ⟨sub_pos.mpr (probability a n).2, sub_le_self _ (probability a n).1⟩

lemma vertical_mem : vertical a b n ∈ Icc (0:ℝ) 1 := by
  unfold vertical
  split
  · exact ⟨(probability a n).1, (probability a n).2.le⟩
  · simp

lemma adjoint_integrable : Integrable (adjoint j a n) := by
  have hi := (widthGreen_integrable (height_pos a) (s := (n:ℝ)+1) (by simp) d j).const_mul
    (lateral a n)⁻¹
  convert hi using 1
  funext u
  rw [← lateral_mul, inv_mul_cancel_left₀ (lateral_mem a n).1.ne']

def inward (j : Fin 2) (a : Plane d) (n : ℕ) (u : ℝ) :=
  lateral a (n+1) * adjoint j a (n+1) u +
  previous (fun m => lateral a m * adjoint j a m u) n +
  ∑ b : Plane d, vertical b a n * adjoint j b n u

lemma inward_integrable : Integrable (inward j a n) := by
  have hp : Integrable (fun u => previous (fun m => lateral a m * adjoint j a m u) n) := by
    cases n with
    | zero => exact integrable_zero _ _ _
    | succ m => exact (adjoint_integrable a j m).const_mul _
  exact (((adjoint_integrable a j (n+1)).const_mul _).add hp).add
    (integrable_finsetSum _ fun b _ => (adjoint_integrable b j n).const_mul _)

namespace Response

variable (p : Response d)

def outward (p : Response d) (a : Plane d) (n : ℕ) (u : ℝ) :=
  lateral a n * (p.p (a,n+1) u + previous (fun m => p.p (a,m) u) n) +
  ∑ b : Plane d, vertical a b n * p.p (b,n) u

lemma adjoint_test (a b : Plane d) (j : Fin 2) (n m : ℕ) :
    Integrable (fun u => adjoint j a n u * p.p (b,m) u) :=
  integrable_weighted_at (adjoint_integrable a j n) p.measurable p.bound (b,m)

private lemma sum_integrable {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun u => f u + g u) := hf.add hg

lemma outgoing (a : Plane d) (j : Fin 2) (n : ℕ) :
    (∫ u, adjoint j a n u * p.outward a n u) =
      p.forward a j n + previous (p.backward a j) n +
        ∑ b : Plane d, vertical a b n * ∫ u, adjoint j a n u * p.p (b,n) u := by
  have h (u : ℝ) : adjoint j a n u * p.outward a n u =
      widthGreen d (height a) j ((n:ℝ)+1) u * p.p (a,n+1) u +
      widthGreen d (height a) j ((n:ℝ)+1) u * previous (fun m => p.p (a,m) u) n +
      ∑ b : Plane d, vertical a b n * (adjoint j a n u * p.p (b,n) u) := by
    rw [outward, mul_add, Finset.mul_sum, ← lateral_mul, mul_left_comm _ (lateral _ _),
      ← mul_assoc, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _
  have hp : Integrable (fun u => widthGreen d (height a) j ((n:ℝ)+1) u *
      previous (fun m => p.p (a,m) u) n) := by
    cases n with
    | zero => simp [previous]
    | succ m => exact p.integrable a j (m+1) m
  have ht (b : Plane d) (_ : b ∈ Finset.univ) :=
    (p.adjoint_test a b j n n).const_mul (vertical a b n)
  simp_rw [h]
  rw [integral_add (sum_integrable (p.integrable a j n (n+1)) hp) (integrable_finsetSum _ ht),
    integral_add (p.integrable a j n (n+1)) hp,integral_finsetSum _ ht]
  simp_rw [integral_const_mul]
  cases n <;> simp [previous,forward,backward,pair]

lemma incoming (a : Plane d) (j : Fin 2) (n : ℕ) :
    (∫ u, inward j a n u * p.p (a,n) u) =
      p.backward a j n + previous (p.forward a j) n +
        ∑ b : Plane d, vertical b a n * ∫ u, adjoint j b n u * p.p (a,n) u := by
  have h (u : ℝ) : inward j a n u * p.p (a,n) u =
      widthGreen d (height a) j (((n+1:ℕ):ℝ)+1) u * p.p (a,n) u +
      previous (fun m => widthGreen d (height a) j ((m:ℝ)+1) u) n * p.p (a,n) u +
      ∑ b : Plane d, vertical b a n * (adjoint j b n u * p.p (a,n) u) := by
    simp only [inward, add_mul, lateral_mul, Finset.sum_mul, mul_assoc]
  have hp : Integrable (fun u => previous (fun m =>
      widthGreen d (height a) j ((m:ℝ)+1) u) n * p.p (a,n) u) := by
    cases n with
    | zero => simp [previous]
    | succ m => exact p.integrable a j m (m+1)
  have ht (b : Plane d) (_ : b ∈ Finset.univ) :=
    (p.adjoint_test b a j n n).const_mul (vertical b a n)
  simp_rw [h]
  rw [integral_add (sum_integrable (p.integrable a j (n+1) n) hp) (integrable_finsetSum _ ht),
    integral_add (p.integrable a j (n+1) n) hp,integral_finsetSum _ ht]
  simp_rw [integral_const_mul]
  cases n <;> simp [previous,forward,backward,pair]

def balance (j : Fin 2) (a : Plane d) (n : ℕ) :=
  (∫ u, adjoint j a n u * p.outward a n u) - ∫ u, inward j a n u * p.p (a,n) u

/-- The net contribution of all height steps at one width is zero. -/
theorem balance_sum (j : Fin 2) (n : ℕ) :
    ∑ a : Plane d, p.balance j a n = divergence (p.flux j) n := by
  simp_rw [balance,p.outgoing,p.incoming]
  rw [p.flux_diff]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => vertical b a n * ∫ u, adjoint j b n u * p.p (a,n) u)]
  cases n <;> simp [divergence, previous, Finset.sum_sub_distrib]
  ring

end Response
end Kpz.Profile.Cut.Jet
