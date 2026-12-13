module

public import Mbl.Heisenberg.Thermal.Interaction

/-!
# Uniform imaginary-time locality on a chain

Increasing the radius by one forces a commutator with the preceding
change in the evolved observable. An exponential envelope absorbs the
cost of these two extra bonds. At times in [0,1] one exponential in
the distance remains, uniformly in the number of sites.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal.Interaction

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {J : ℝ} {p : ℤ} {r : ℕ} {X : Op Λ}

/-- The cost of the two boundary bonds in the recursive estimate. -/
def rate (J : ℝ) := 4*J*Real.exp (4*J+1)

def cost (J : ℝ) (r : ℕ) := Real.exp (4*J*r + rate J)

def shell (F : Interaction Λ J) (p : ℤ) (r : ℕ) (X : Op Λ) (t : ℝ) : ℕ → Op Λ
  | 0 => imag (F.window p r) X t
  | n+1 => imag (F.window p (r+n+1)) X t - imag (F.window p (r+n)) X t

variable (F : Interaction Λ J)

private lemma shell_commutator (hX : Supported (region p r) X) (t : ℝ) (n : ℕ) :
    let G := F.window p (r+n)
    let D := G - F.window p (r+n+1)
    D * imag G X t - imag G X t * D =
      D * F.shell p r X t n - F.shell p r X t n * D := by
  cases n with
  | zero => rfl
  | succ n =>
    have hi := F.imag_window_supported p (r+n) (hX.mono (region_mono p (Nat.le_add_right _ _))) t
    have hc := F.window_diff_commute p (r+n) hi
    have he {D Y : Op Λ} (h : Commute D Y) (Z : Op Λ) :
        D*Z-Z*D = D*(Z-Y)-(Z-Y)*D := by
      rw [mul_sub, sub_mul, h.eq]
      abel
    exact he hc (imag (F.window p (r+n+1)) X t)

private lemma comm_norm (D Y : Op Λ) :
    ‖D * Y - Y * D‖ ≤ 2 * ‖D‖ * ‖Y‖ := by
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  ring

private lemma shell_exponent (hJ : 0 ≤ J) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    4*J * Real.exp ((4*J*((r:ℝ)+n)+rate J)*s-(4*J+1)*n) ≤
      Real.exp ((4*J*((r:ℝ)+n+1)+rate J)*s-(4*J+1)*((n:ℝ)+1)) * rate J := by
  conv_rhs => rhs; unfold rate
  rw [mul_left_comm _ (4*J), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith [mul_nonneg hJ hs]

private lemma shell_bound (hJ : 0 ≤ J) (hX : Supported (region p r) X) (n : ℕ) :
    ∀ t : ℝ, 0 ≤ t → ‖F.shell p r X t n‖ ≤
      ‖X‖ * Real.exp ((4*J*((r:ℝ)+n)+rate J)*t-(4*J+1)*n) := by
  induction n with
  | zero =>
    intro t ht
    rw [shell, mul_comm ‖X‖]
    apply (imag_norm _ _ ht).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_zero,add_zero,mul_zero,sub_zero]
    apply mul_le_mul_of_nonneg_right _ ht
    have hr : 0 ≤ rate J := by unfold rate; positivity
    linarith [F.window_norm p r]
  | succ n ih =>
    intro t ht
    rw [shell,Nat.cast_succ]
    refine imag_step ht (norm_nonneg _) ?_ ?_
    · have hh := F.window_norm p (r+n+1)
      push_cast at hh
      linarith
    intro s hs
    rw [F.shell_commutator hX s n]
    apply (comm_norm _ _).trans
    have hd : 2 * ‖F.window p (r+n) - F.window p (r+n+1)‖ ≤ 4*J := by
      linarith [F.window_diff_norm p (r+n)]
    refine (mul_le_mul hd (ih s hs.1) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm, ← add_assoc (r:ℝ) (n:ℝ) 1]
    exact mul_le_mul_of_nonneg_left (shell_exponent (r := r) hJ n hs.1) (norm_nonneg _)

lemma shell_decay (hJ : 0 ≤ J) (hX : Supported (region p r) X) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖F.shell p r X t n‖ ≤ ‖X‖ * cost J r * Real.exp (-(n:ℝ)) := by
  refine (F.shell_bound hJ hX n t ht.1).trans ?_
  rw [cost,mul_assoc ‖X‖,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hR : 0 ≤ rate J := by unfold rate; positivity
  have h := mul_le_mul_of_nonneg_left ht.2
    (by positivity : 0 ≤ 4*J*((r:ℝ)+n)+rate J)
  linarith

private lemma telescope (hJ : 0 ≤ J) (hX : Supported (region p r) X)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (m n : ℕ) (h : m ≤ n) :
    ‖imag (F.window p (r+n)) X t - imag (F.window p (r+m)) X t‖ ≤
      ‖X‖ * cost J r * (Real.exp (-(m:ℝ)) - Real.exp (-(n:ℝ))) := by
  have hp : 0 ≤ ‖X‖ * cost J r := by unfold cost; positivity
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (imag (F.window p (r+n)) X t) _).trans ?_
    refine (add_le_add (F.shell_decay hJ hX (n+1) ht) ih).trans ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hp
    have he : 2 * Real.exp (-((↑(n+1):ℝ))) ≤ Real.exp (-(n:ℝ)) := by
      have hc : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    linarith

theorem imag_locality (hJ : 0 ≤ J) (hX : Supported (region p r) X)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    ‖imag F.generator X t - imag (F.window p (r+m)) X t‖ ≤
      ‖X‖ * cost J r * Real.exp (-(m:ℝ)) := by
  obtain ⟨s,hs,he⟩ := F.window_full p (r+m)
  have h := F.telescope hJ hX ht m (s-r) (by omega)
  rw [show r+(s-r)=s by omega,he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le)
    (by unfold cost; positivity))

theorem imag_bound (hJ : 0 ≤ J) (hX : Supported (region p r) X)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖imag F.generator X t‖ ≤ 2 * (‖X‖ * cost J r) := by
  have ha := F.imag_locality hJ hX ht 0
  have hb := F.shell_decay hJ hX 0 ht
  simp only [shell,Nat.add_zero,Nat.cast_zero,neg_zero,Real.exp_zero,mul_one] at ha hb
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ha hb).trans_eq (two_mul _).symm)

end Mbl.Heisenberg.Thermal.Interaction
