module

public import Squeezing.WaveQuantumBond

@[expose] public section

/-!
# The nested commutator bound for the XXZ interaction
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {X Y : Block E} {v : ℕ → ℕ → E}
variable {l k : ℕ} {R s c d : ℝ}

/-- An ordered bond after the constant, the linear number terms and
the canonical transverse fields are removed. The longitudinal formula
uses only occupations below twice the spin after both cutoffs. -/
def difference (s J U : ℝ) : Block E :=
  ((-J/(2*s):ℝ):ℂ) • pair number number +
  ((-J/2:ℝ):ℂ) • exchange s false + ((-U/2:ℝ):ℂ) • exchange s true

def interaction (R : ℝ) (k : ℕ) (s J U : ℝ) : Block E := cutPair R k (difference s J U)

def single (R : ℝ) (k : ℕ) (s U : ℝ) : Mode E :=
  ((-U/2:ℝ):ℂ) • wrap R k (physical s true^2 - free true^2)

theorem Local.scale (h : Local R k c A) (z : ℂ) : Local R k (‖z‖*c) (z • A) :=
  ⟨h.support.scale z,fun m hm => (h.form m hm).scale z⟩

theorem Local.real (h : Local R k c A) (z : ℝ) : Local R k (|z| * c) ((z:ℂ) • A) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h.scale z

theorem single_bound (hR : 8 ≤ R) (hk : (k:ℝ) ≤ R/4) (hs : 8*R ≤ s) (U : ℝ) :
    Local R k (96*|U| * (R^2/s)) (single R k s U : Mode E) := by
  apply ((local_square (R:=R) (k:=k) (by linarith) (by linarith) hs true).real (-U/2)).grow
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

theorem interaction_bound (hR : 8 ≤ R) (hk : (k:ℝ) ≤ R/4) (hs : 8*R ≤ s) (J U : ℝ) :
    NestedOn R k (104*(|J|+|U|)*(R^2/s)) (interaction R k s J U : Block E) := by
  have hp : 0 < R := by linarith
  have ht : 0 < s := by linarith
  have hn := local_number (E:=E) hp k
  have hj := (local_pair hR hk hn hn).real (-J/(2*s))
  have hy := (exchange_bound (E:=E) hR hk hs false).real (-J/2)
  have hz := (exchange_bound (E:=E) hR hk hs true).real (-U/2)
  simp only [interaction,difference,cutPair_add,cutPair_scale,cutPair_pair]
  apply ((hj.add hy).add hz).grow hp
  simp only [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*s),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h0 : 0 ≤ |U| * (R^2/s) := by positivity
  linear_combination 8*h0

/-- An estimate on arbitrarily large finite occupation boxes. There
is no factor counting the number of spectator sites. -/
theorem nested_interaction (hR : 8 ≤ R) (hk : (k:ℝ) ≤ R/4) (hs : 8*R ≤ s)
    {J U K : ℝ} (hJ : |J|+|U| ≤ K) (xs : List (Bool × Bool)) (hx : xs.length ≤ k)
    (hl : edge R+k ≤ l) (v : ℕ → ℕ → E) :
    box l (nested (xs.map input) (interaction R k s J U) v) ≤
      104*K*(R^2/s)*(128*(xs.length+1:ℝ)^3/Real.sqrt R)^xs.length*box l v := by
  have hp : 0 < R := by linarith
  have ht : 0 < s := by linarith
  exact ((interaction_bound hR hk hs J U).grow hp (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJ (by norm_num : (0:ℝ) ≤ 104))
    (by positivity : 0 ≤ R^2/s))).bound xs hx l hl v

end Squeezing.WaveQuantum
