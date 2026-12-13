module

public import Squeezing.WaveQuantumHPRaw

@[expose] public section

/-!
# The error of restricting the auxiliary dynamics to small occupations
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

variable {J U : ℝ}

def mask (i j : ι) (R : ℝ) (r : ℕ) (m : Config ι) : ℝ := by
  classical
  exact if i=j then cutoff R r (m i) else cutoff R r (m i)*cutoff R r (m j)

def restricted (i j : ι) (R : ℝ) (r : ℕ) (A : Observable ι ℂ) :=
  mult (mask i j R r)*A*mult (mask i j R r)

def residual (i j : ι) (R : ℝ) (r : ℕ) (A : Observable ι ℂ) := A-restricted i j R r A

theorem mask_bound (i j : ι) (hR : 0 < R) (r : ℕ) (m : Config ι) : |mask i j R r m| ≤ 1 := by
  rw [mask]
  split
  · rw [abs_of_nonneg (cutoff_nonneg _ _ _)]
    exact cutoff_le hR _ _
  rw [abs_of_nonneg (mul_nonneg (cutoff_nonneg _ _ _) (cutoff_nonneg _ _ _))]
  exact (mul_le_of_le_one_right (cutoff_nonneg _ _ _) (cutoff_le hR _ _)).trans (cutoff_le hR _ _)

theorem mask_eq (hR : 0 < R) (r : ℕ) (h : Within i j R v) :
    mult (mask i j R r) v = v := by
  funext m
  rw [mult_apply]
  by_cases hv : v m=0
  · simp [hv]
  have hi := cutoff_one hR r (x:=m i) (by exact_mod_cast (h m hv).1)
  have hj := cutoff_one hR r (x:=m j) (by exact_mod_cast (h m hv).2)
  simp [mask,hi,hj]

theorem Relative.kill (h : Relative M i j c A) (hR : 4 ≤ R) (r : ℕ)
    (hv : Within i j (R/2) v) : residual i j R r A v = 0 := by
  have ht : 0 < R := by linarith
  have h₀ := mask_eq ht r (hv.mono (by linarith : R/2 ≤ R))
  have h₁ := mask_eq ht r ((h.moves hv).mono (by linarith : R/2+2 ≤ R))
  rw [residual,restricted,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,h₀,h₁,sub_self]

theorem Relative.tail_support (h : Relative M i j c A) (hR : 4 ≤ R) (r : ℕ) (v : Config ι → ℂ) :
    residual i j R r A v = residual i j R r A (outside i j R v) := by
  apply sub_eq_zero.mp
  rw [←map_sub]
  exact h.kill hR r (inside i j R v)

theorem Relative.residual_bound (h : Relative M i j c A) (hR : 0 < R) (r : ℕ)
    (hL : 0 ≤ L) (hv : Limited (weight (load M i j) v) L) :
    Limited (residual i j R r A v) (2*c*L) := by
  have hh := mask_bound i j hR r
  have h₀ := h.bound hL hv
  have h₁ := mult_limited hh (h.bound hL (mult_weight hh hv))
  rw [two_mul,add_mul]
  exact h₀.sub h₁ (mul_nonneg h.pos hL) (mul_nonneg h.pos hL)

theorem Relative.rare (h : Relative M i j c A) (hR : 4 ≤ R) (r : ℕ)
    (hi : Limited ((create i^(2*k+2)) v) (L^(2*k+2)))
    (hj : Limited ((create j^(2*k+2)) v) (L^(2*k+2))) :
    Limited (residual i j R r A v) (2*c*pairTail M R L k) := by
  have ht : 0 < R := by linarith
  rw [h.tail_support hR]
  exact h.residual_bound ht r (pairTail_nonneg _ ht _ _) (pair_tail M ht hi hj)

/-- Both the modified field and the modified Hamiltonian agree with
the spin formulas on inputs of sufficiently small occupation. Two
extra powers in the creation moment pay for the unbounded terms. -/
theorem raw_rare (hm : 0 < M) (hR : 4 ≤ R) (r : ℕ) (J U : ℝ)
    (hi : Limited ((create i^(2*k+2)) v) (L^(2*k+2)))
    (hj : Limited ((create j^(2*k+2)) v) (L^(2*k+2))) :
    Limited (residual i j R r (raw M i j J U) v) (34*(|J|+|U|)*pairTail M R L k) := by
  rw [show (34:ℝ)*(|J|+|U|) = 2*(17*(|J|+|U|)) by ring]
  exact (raw_bound hm i j J U).rare hR r hi hj

theorem field_rare (hm : 0 < M) (hR : 4 ≤ R) (r : ℕ) (a : Bool)
    (hi : Limited ((create i^(2*k+2)) v) (L^(2*k+2))) :
    Limited (residual i i R r (fieldDiff M i a) v) (16*pairTail M R L k) := by
  rw [show (16:ℝ)=2*8 by norm_num]
  exact (field_bound hm i a).rare hR r hi hi

end HP
end Spin
end Squeezing.WaveQuantum
