module

public import Quench.Kubo.Release

/-!
# Positive channels for a real cosine field

The two opposite characters receive half weight each. This notation
also accounts for the uniform mode and the zone boundary where the
two channels coincide.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)

open Real
variable (S : RowSpectrum C n)

def character (p : ℝ) := Complex.exp (p * Complex.I)

theorem character_period (hp : ∃ l : ℤ, p*n = 2*π*l) :
    character p ^ n = 1 := by
  obtain ⟨l,hl⟩ := hp
  rw [character,← Complex.exp_nat_mul,
    show (n:ℂ) * (p * Complex.I) = (l:ℂ) * (2*π*Complex.I) by
      have h := congrArg Complex.ofReal hl
      push_cast at h
      linear_combination Complex.I * h,
    Complex.exp_int_mul_two_pi_mul_I]

theorem character_cos (p : ℝ) (j : ℕ) :
    (cos (p*j) : ℂ) = (character p ^ j + character (-p) ^ j) / 2 := by
  rw [Complex.ofReal_cos,Complex.cos,character,character,
    ← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  push_cast
  ring_nf

def band (p : ℝ) (i j : X) := if S.ratio i j = character p then (n:ℝ) else 0

def channel (p : ℝ) (i j : X) := (band S p i j + band S (-p) i j) / 2

omit [Nonempty C] in
theorem channel_nonneg (p : ℝ) (i j : X) : 0 ≤ channel S p i j := by
  unfold channel band
  positivity

theorem select (hp : ∃ l : ℤ, p*n = 2*π*l) (i j : X) :
    (∑ k : Fin n, character p ^ k.val * star (S.ratio i j ^ k.val)) =
      (band S p i j : ℂ) := by
  rw [S.ratio_sum i j (character_period hp),band]
  simp [apply_ite Complex.ofReal]

theorem select_cos (hp : ∃ l : ℤ, p*n = 2*π*l) (i j : X) :
    (∑ k : Fin n, (cos (p*k.val) : ℂ) * star (S.ratio i j ^ k.val)) =
      (channel S p i j : ℂ) := by
  have hp' : ∃ l : ℤ, -p*n = 2*π*l := by
    obtain ⟨l,hl⟩ := hp
    exact ⟨-l,by rw [Int.cast_neg,neg_mul,hl,mul_neg]⟩
  simp only [character_cos,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib,
    select S hp,select S hp',channel,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat]

def field (p : ℝ) (f : C → ℝ) (x : Fin n → C) :=
  ∑ k : Fin n, cos (p*k.val) * f (x k)

omit [Nonempty C] [Fintype C] in
theorem source_diag (p : ℝ) (f : C → ℝ) (n : ℕ) :
    source p f n = diagonal (field p f) := by
  ext x y
  by_cases h : x = y <;> simp [h,source,field,Twist.site,Matrix.sum_apply]

variable [NeZero n]

theorem field_entry (p : ℝ) (f : C → ℝ) (i j : X) :
    S.entry (field p f) i j =
      ∑ k : Fin n, (cos (p*k.val) : ℂ) * (S.ratio i j ^ k.val * S.spin f i j) := by
  simp only [← S.spin_site,RowSpectrum.entry_sum,field,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => ?_
  ring

theorem matrix_element (hp : ∃ l : ℤ, p*n = 2*π*l) (f : C → ℝ) (i j : X) :
    S.spin f i j * S.entry (field p f) j i =
      ((channel S p i j * ‖S.spin f i j‖^2 : ℝ) : ℂ) := by
  have he : S.spin f i j * star (S.spin f i j) = ((‖S.spin f i j‖^2:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [S.entry_swap,field_entry,Complex.ofReal_mul,← he,← select_cos S hp i j,
    star_sum,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [star_mul,star_mul,show star ((cos (p*k.val) : ℝ):ℂ) = cos (p*k.val) by rw [Complex.star_def,Complex.conj_ofReal]]
  ring

end Quench.Potts.Kubo
end
