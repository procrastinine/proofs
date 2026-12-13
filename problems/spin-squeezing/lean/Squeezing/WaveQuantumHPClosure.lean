module

public import Squeezing.WaveQuantumHPIncident
public import Squeezing.WaveQuantumHPCentered

@[expose] public section

/-!
# Local symmetric approximations to occupation-bounded perturbations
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

variable {S : Spins ι (E →L[ℂ] E)}

def capacity (M : ℕ) (R : ℝ) := M+1+2*(R+R/4)

theorem capacity_nonneg (M : ℕ) (hR : 0 < R) : 0 ≤ capacity M R := by
  unfold capacity
  positivity

theorem mask_support (i j : ι) (R : ℝ) (r : ℕ) (m : Config ι)
    (h : mask i j R r m ≠ 0) : (m i:ℝ) ≤ R+R/4 ∧ (m j:ℝ) ≤ R+R/4 := by
  have he (l : ι) (hl : cutoff R r (m l) ≠ 0) : (m l:ℝ) ≤ R+R/4 :=
    le_of_not_gt (fun ht => hl (cutoff_zero r (by simpa using ht)))
  rw [mask] at h
  split at h
  next hij =>
    subst j
    exact ⟨he _ h,he _ h⟩
  exact ⟨he _ (left_ne_zero_of_mul h),he _ (right_ne_zero_of_mul h)⟩

theorem mask_weight (M : ℕ) (i j : ι) (hR : 0 < R) (r : ℕ) (hv : Limited v L) :
    Limited (weight (load M i j) (mult (mask i j R r) v)) (capacity M R*L) := by
  have hh := hv.scale (Complex.ofReal (capacity M R))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (capacity_nonneg _ hR)] at hh
  apply hh.dominate
  intro m
  rw [weight_norm _ _ (load_pos _ _ _ _).le,Pi.smul_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (capacity_nonneg _ hR)]
  by_cases hm : mask i j R r m=0
  · rw [mult_apply,hm,Complex.ofReal_zero,zero_mul,norm_zero,mul_zero]
    exact mul_nonneg (capacity_nonneg _ hR) (norm_nonneg _)
  obtain ⟨hi,hj⟩ := mask_support i j R r m hm
  exact mul_le_mul (by unfold load capacity; linarith) (mult_norm (mask_bound i j hR r) v m)
    (norm_nonneg _) (capacity_nonneg _ hR)

theorem Relative.restrict (h : Relative M i j c A) (hR : 0 < R) (r : ℕ) :
    Relative M i j c (restricted i j R r A) := by
  have hh := mask_bound i j hR r
  refine ⟨h.pos,?_,?_⟩
  · intro v L hv
    have he : Moves i j 0 (mult (mask i j R r)) := moves_mult i j (mask i j R r)
    have hv' : Within i j L (mult (mask i j R r) v) := (he hv).mono (add_zero _).le
    have hz := he (h.moves hv')
    rw [add_zero] at hz
    exact hz
  intro v L hL hv
  exact mult_limited hh (h.bound hL (mult_weight hh hv))

theorem Relative.residual (h : Relative M i j c A) (hR : 0 < R) (r : ℕ) :
    Relative M i j (2*c) (residual i j R r A) := by
  rw [two_mul]
  exact h.sub (h.restrict hR r)

theorem Away.restrict (h : Away i j A) (R : ℝ) (r : ℕ) : Away i j (restricted i j R r A) :=
  ((mask_away i j R r).mul h).mul (mask_away i j R r)

theorem Relative.realize (h : Relative M i j c A) (hR : 0 < R) (r : ℕ)
    (e : HilbertBasis (Config ι) ℂ E) :
    ∃ X, Realizes e (restricted i j R r A) X ∧ ‖X‖ ≤ c*capacity M R := by
  have hn := capacity_nonneg M hR
  apply Spin.realize _ _ (mul_nonneg h.pos hn)
  intro v
  rw [mul_assoc]
  exact mult_limited (mask_bound i j hR r) (h.bound (mul_nonneg hn (norm_nonneg _))
    (mask_weight M i j hR r (coeff_limited e v)))

theorem Away.localized [DecidableEq ι] (h : Away i j A)
    (hs : Representation M e S) (hx : Realizes e A X) : Localized S {i,j} X := by
  intro l hl a
  simp only [mem_insert,mem_singleton,not_or] at hl
  exact realizes_commute (hs l a) hx (h.matrix_commute (Ne.symm hl.1) (Ne.symm hl.2) M a).symm

variable [CompleteSpace E] [DecidableEq ι]

theorem Relative.truncation (h : Relative M i j c A) (hd : Dual A A) (ha : Away i j A)
    (hs : Representation M e S) (hR : 0 < R) (r : ℕ) :
    ∃ X, Realizes e (restricted i j R r A) X ∧ IsSelfAdjoint X ∧ Localized S {i,j} X := by
  obtain ⟨X,hx,_⟩ := h.realize hR r e
  have hh : Dual (restricted i j R r A) (restricted i j R r A) := (mult_dual _).sandwich hd
  exact ⟨X,hx,hh.star hx hx,(ha.restrict R r).localized hs hx⟩

end HP
end Spin
end Squeezing.WaveQuantum
