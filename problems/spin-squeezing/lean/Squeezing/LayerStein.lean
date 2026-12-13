module

public import Squeezing.LayerResample

@[expose] public section

/-!
# Gaussian integration by parts with a finite error

For any function with a Lipschitz derivative, the rescaled hidden
charge satisfies the Gaussian integration by parts identity up to
the Lipschitz constant divided by $\sqrt N$. The covariance with
the unscaled dimer energy stays bounded. The latter uses cancellation
of both the constant and the linear Taylor term.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Exchange

variable {n : ℕ} {f g : ℝ → ℝ} {L : ℝ}

structure Smooth (f g : ℝ → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  derivative : ∀ x, HasDerivAt f (g x) x
  lip : ∀ x y, |g x-g y| ≤ L*|x-y|

theorem lipschitz {g' : ℝ → ℝ} (h : ∀ x, HasDerivAt g (g' x) x)
    (hb : ∀ x, |g' x| ≤ L) (x y : ℝ) : |g x-g y| ≤ L*|x-y| := by
  simp only [←Real.norm_eq_abs]
  exact (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (h t).hasDerivWithinAt) (fun t _ => by simpa using hb t)
    (Set.mem_univ _) (Set.mem_univ _)

theorem Smooth.remainder (h : Smooth f g L) (t : ℝ) {u a : ℝ} (hu : |u| ≤ a) :
    |f (t+u) - f t - u*g t| ≤ L*a^2 := by
  let F s := f s - (s-t)*g t
  have hF (s : ℝ) : HasDerivAt F (g s-g t) s := by
    simpa only [one_mul] using! (h.derivative s).sub
      (((hasDerivAt_id' s).sub_const t).mul_const (g t))
  have ha := (abs_nonneg u).trans hu
  have ht : t ∈ Set.Icc (t-a) (t+a) := ⟨by linarith,by linarith⟩
  have htu : t+u ∈ Set.Icc (t-a) (t+a) := by rw [abs_le] at hu; exact ⟨by linarith,by linarith⟩
  have hg (s : ℝ) (hs : s ∈ Set.Icc (t-a) (t+a)) : ‖g s - g t‖ ≤ L*a := by
    rw [Real.norm_eq_abs]
    apply (h.lip _ _).trans
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩) h.nonneg
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hF s).hasDerivWithinAt) hg ht htu
  simp only [Real.norm_eq_abs,F,add_sub_cancel_left,sub_self,zero_mul,sub_zero] at hh
  rw [sub_right_comm]
  rw [pow_two,←mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg h.nonneg ha))

namespace Dimer

variable {κ α : ℝ}

theorem amount_bound (y : Pair) : |amount y| ≤ 1 := by
  rcases y with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [amount,sign]

theorem bond_bound (hκ : 0 ≤ κ) (α : ℝ) (y : Pair) :
    |bond κ y - meanBond κ α| ≤ κ := by
  have hm := mul_nonneg hκ (nu_pos κ α).le
  have ht := mul_le_mul_of_nonneg_left (nu_lt κ α).le hκ
  rcases y with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [abs_le,bond,meanBond,sign] <;>
    constructor <;> linarith

theorem pair_bound (κ α : ℝ) {f : Pair → ℝ} {a : ℝ} (h : ∀ y, |f y| ≤ a) :
    |∑ y, prob κ α y * f y| ≤ a := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, prob κ α y * a := by
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul,abs_of_pos (prob_pos _ _ _)]
      exact mul_le_mul_of_nonneg_left (h _) (prob_pos _ _ _).le
    _ = _ := by rw [←Finset.sum_mul,sum_prob,one_mul]

theorem stein_cell (κ α : ℝ) (h : Smooth f g L) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    |∑ y, prob κ α y * (a*amount y*f (t+a*amount y) -
      (2*nu κ α*a^2)*g (t+a*amount y))| ≤ 2*L*a^3 := by
  let R y := a*amount y * (f (t+a*amount y) - f t - (a*amount y)*g t) -
    (2*nu κ α*a^2)*(g (t+a*amount y)-g t)
  have he : (∑ y, prob κ α y * (a*amount y*f (t+a*amount y) -
      (2*nu κ α*a^2)*g (t+a*amount y))) = ∑ y, prob κ α y * R y := by
    simp [Fintype.sum_prod_type,amount,sign,prob,R]
    ring
  rw [he]
  apply pair_bound
  intro y
  have hu : |a*amount y| ≤ a := by
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (amount_bound y)
  have hv : |g (t+a*amount y) - g t| ≤ L*a := by
    apply (h.lip _ _).trans
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left hu h.nonneg
  have hw : 2*nu κ α*a^2 ≤ a^2 := by
    linarith only [mul_le_mul_of_nonneg_right (nu_lt κ α).le (sq_nonneg a)]
  have hn := nu_pos κ α
  have hh := h.nonneg
  unfold R
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul (2*nu κ α*a^2),abs_of_pos (by positivity : 0 < 2*nu κ α*a^2)]
  have h₁ := mul_le_mul hu (h.remainder t hu) (abs_nonneg _) ha.le
  have h₂ := mul_le_mul hw hv (abs_nonneg _) (sq_nonneg a)
  linarith only [h₁,h₂]

theorem bond_cell (hκ : 0 ≤ κ) (α : ℝ) (h : Smooth f g L) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    |∑ y, prob κ α y * ((bond κ y-meanBond κ α)*f (t+a*amount y) - 0)| ≤ κ*L*a^2 := by
  let R y := (bond κ y-meanBond κ α) * (f (t+a*amount y) - f t - (a*amount y)*g t)
  have he : (∑ y, prob κ α y * ((bond κ y-meanBond κ α)*f (t+a*amount y) - 0)) =
      ∑ y, prob κ α y * R y := by
    simp [Fintype.sum_prod_type,amount,sign,prob,bond,meanBond,R]
    ring
  rw [he]
  apply pair_bound
  intro y
  have hu : |a*amount y| ≤ a := by
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (amount_bound y)
  rw [show R y = _ from rfl,abs_mul,mul_assoc κ]
  exact mul_le_mul (bond_bound hκ α y) (h.remainder t hu) (abs_nonneg _) hκ

theorem stein (hn : 0 < n) (κ α : ℝ) (h : Smooth f g L) :
    |E (n:=n) κ α (fun x => ell x*f (ell x)) -
      nu κ α * E (n:=n) κ α (fun x => g (ell x))| ≤ L*step n := by
  have ht := test n (fun y => step n*amount y) f (fun t => (2*nu κ α*step n^2)*g t)
    (stein_cell κ α h (step_pos hn))
  have he (x : Config (2*n)) : (∑ i, step n*amount (pairs n x i)) = ell x := by
    rw [ell,charge_sum,Finset.mul_sum]
  have hv : 2*(n:ℝ)*step n^2 = 1 := step_scale hn
  simp_rw [he] at ht
  rw [E_mul κ α (2*nu κ α*step n^2),←mul_assoc,
    show (n:ℝ)*(2*nu κ α*step n^2) = nu κ α by linear_combination nu κ α*hv,
    show (n:ℝ)*(2*L*step n^3) = L*step n by linear_combination L*step n*hv] at ht
  exact ht

theorem bond_covariance (hn : 0 < n) (hκ : 0 ≤ κ) (α : ℝ) (h : Smooth f g L) :
    |E (n:=n) κ α (fun x => (energy κ x - (n:ℝ)*meanBond κ α)*f (ell x))| ≤ κ*L/2 := by
  have ht := test n (fun y => bond κ y - meanBond κ α) f (fun _ => 0)
    (bond_cell hκ α h (step_pos hn))
  have hv : 2*(n:ℝ)*step n^2 = 1 := step_scale hn
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,E_const,mul_zero,sub_zero] at ht
  exact ht.trans_eq (by linear_combination (κ*L/2)*hv)

theorem second (hn : 0 < n) (κ α : ℝ) : E (n:=n) κ α (fun x => ell x^2) = nu κ α := by
  have hf : Smooth (fun t => t) (fun _ => 1) 0 :=
    ⟨le_rfl,hasDerivAt_id',by intros; simp⟩
  have h := stein hn κ α hf
  rw [E_const,mul_one,zero_mul,abs_nonpos_iff,sub_eq_zero] at h
  simpa only [pow_two] using h

theorem energy_mean (hn : 0 < n) (hκ : 0 ≤ κ) (α : ℝ) :
    E (n:=n) κ α (energy κ) = (n:ℝ)*meanBond κ α := by
  have hf : Smooth (fun _ => 1) (fun _ => 0) 0 :=
    ⟨le_rfl,fun t => hasDerivAt_const t 1,by intros; simp⟩
  have h := bond_covariance hn hκ α hf
  simp only [mul_one,E_sub,E_const,mul_zero,zero_div,abs_nonpos_iff,sub_eq_zero] at h
  exact h

end Dimer
end Squeezing.Layer.Thermal
