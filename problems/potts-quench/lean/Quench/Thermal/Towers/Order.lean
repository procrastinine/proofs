module

public import Quench.Thermal.Towers.Stationary

/-!
# Order preservation of the lower transition

The Cauchy denominator makes every ordered two by two minor
nonnegative. Since the columns are probability laws, the difference
of two columns changes sign at most once. This gives stochastic
monotonicity and allows us to compare all initial states with zero.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

variable (o : Offsets) {f : ℕ → ℝ} {i l k j : ℕ}

theorem P_cross (hil : i ≤ l) (hkj : k ≤ j) :
    o.P k l * o.P j i ≤ o.P k i * o.P j l := by
  have ht : 0 < 2*o.α := by linarith [o.positive]
  have hk := R_pos o.c_pos zero_lt_one k
  have hj := R_pos o.c_pos zero_lt_one j
  have hi := o.amp_pos ht i
  have hl := o.amp_pos ht l
  have hu : (i:ℝ) ≤ l := by exact_mod_cast hil
  have hv : (k:ℝ) ≤ j := by exact_mod_cast hkj
  unfold P D betaTerm
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

theorem P_above (hil : i ≤ l) (hkj : k ≤ j) (hk : o.P k i < o.P k l) :
    o.P j i ≤ o.P j l := by
  apply le_of_mul_le_mul_left _ (o.P_pos k i)
  exact (mul_le_mul_of_nonneg_right hk.le (o.P_pos j i).le).trans (o.P_cross hil hkj)

private theorem threshold (hil : i ≤ l) (hf : Bound ones f) (ha : Antitone f) :
    ∃ a : ℝ, ∀ j, o.P j l * (f j-a) ≤ o.P j i * (f j-a) := by
  classical
  by_cases h : ∃ k, o.P k i < o.P k l
  · let k := Nat.find h
    refine ⟨f k,fun j => ?_⟩
    rcases le_or_gt k j with hj|hj
    · exact mul_le_mul_of_nonpos_right (o.P_above hil hj (Nat.find_spec h)) (sub_nonpos.mpr (ha hj))
    exact mul_le_mul_of_nonneg_right (le_of_not_gt (Nat.find_min h hj)) (sub_nonneg.mpr (ha hj.le))
  obtain ⟨C,_,hc⟩ := hf
  refine ⟨-C,fun j => mul_le_mul_of_nonneg_right
    (le_of_not_gt fun h' => h ⟨j,h'⟩) (sub_nonneg.mpr ?_)⟩
  exact (abs_le.mp (by simpa [ones] using hc j : |f j| ≤ C)).1

theorem P_shift (hf : Bound ones f) (a : ℝ) (i : ℕ) :
    HasSum (fun j => o.P j i * (f j-a)) (act o.P f i - a) := by
  have hh := ((o.P_bounded.map hf).sum i).hasSum.sub ((o.P_hasSum i).mul_right a)
  rw [one_mul] at hh
  exact hh.congr_fun fun j => mul_sub _ _ _

theorem P_anti (hf : Bound ones f) (ha : Antitone f) : Antitone (act o.P f) := by
  intro i l hil
  obtain ⟨a,hh⟩ := o.threshold hil hf ha
  exact (sub_le_sub_iff_right a).mp (hasSum_le hh (o.P_shift hf a l) (o.P_shift hf a i))

theorem P_mono (hf : Bound ones f) (ha : Monotone f) : Monotone (act o.P f) := by
  have hh := o.P_anti (hf.mono (g := fun i => -f i) fun i => (abs_neg _).le)
    (fun _ _ hij => neg_le_neg (ha hij))
  intro i j hij
  simpa only [act,mul_neg,tsum_neg,neg_le_neg_iff] using hh hij

def iter (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | n+1 => act o.P (iter f n)

theorem iter_add (f : ℕ → ℝ) (n m : ℕ) :
    o.iter f (n+m) = o.iter (o.iter f n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc,iter,ih]; rfl

theorem iter_bound {C : ℝ} (hf : ∀ i, |f i| ≤ C) (n i : ℕ) : |o.iter f n i| ≤ C := by
  induction n generalizing i with
  | zero => exact hf i
  | succ n ih => exact o.P_bound ih i

theorem iter_bounded (hf : Bound ones f) (n : ℕ) : Bound ones (o.iter f n) := by
  obtain ⟨C,hC,h⟩ := hf
  exact bounded_of_le hC (o.iter_bound (fun i => by simpa [ones] using h i) n)

theorem iter_anti (hf : Bound ones f) (ha : Antitone f) (n : ℕ) : Antitone (o.iter f n) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact o.P_anti (o.iter_bounded hf n) ih

theorem iter_mono (hf : Bound ones f) (ha : Monotone f) (n : ℕ) : Monotone (o.iter f n) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact o.P_mono (o.iter_bounded hf n) ih

theorem iter_mean (hf : Bound ones f) (n : ℕ) : o.mean (o.iter f n) = o.mean f := by
  induction n with
  | zero => rfl
  | succ n ih => exact (o.mean_act (o.iter_bounded hf n)).trans ih

theorem iter_zero_anti (hf : Bound ones f) (ha : Antitone f) :
    Antitone (fun n => o.iter f n 0) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hm := o.iter_anti hf ha n
  have hs := (o.P_bounded.map (o.iter_bounded hf n)).sum 0
  have hh := (o.P_hasSum 0).mul_right (o.iter f n 0)
  rw [one_mul] at hh
  exact hasSum_le (fun j => mul_le_mul_of_nonneg_left (hm (Nat.zero_le j))
    (o.P_pos _ _).le) hs.hasSum hh

end Offsets

end Quench.Tower
end
