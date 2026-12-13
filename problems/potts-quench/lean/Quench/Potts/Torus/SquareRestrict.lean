module

public import Quench.Potts.Torus.SpinRectangle

/-!
# Restricting both endpoints of a spin average on the torus
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.SpinTorus

open Heat
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m j : ℕ} [NeZero m]
  {l : ℝ} {P : Bulk l} {f : C → ℝ}

theorem intervalMean_subset {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hj : 0 < j) (hm : j ≤ m) (a : Fin m) :
    intervalMean j (fun i => w (Fin.ofNat m i.val - a)) ≤
      ((m:ℝ)/j) * intervalMean m w := by
  let g : Fin j → Fin m := fun i => Fin.ofNat m i.val - a
  have hg : g = (Equiv.subRight a) ∘ Fin.castLE hm := by
    funext i
    have he : Fin.ofNat m i.val = Fin.castLE hm i := Fin.ext (Nat.mod_eq_of_lt (i.isLt.trans_le hm))
    exact congrArg (· - a) he
  have hi : Function.Injective g := by
    rw [hg]
    exact (Equiv.subRight a).injective.comp (Fin.castLE_injective hm)
  unfold intervalMean
  rw [← mul_assoc,show ((m:ℝ)/j) * (m:ℝ)⁻¹ = (j:ℝ)⁻¹ by
    have h := hj.trans_le hm
    field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change ∑ i, w (g i) ≤ _
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw i)

variable [NeZero n]

omit [Nonempty C] in
theorem pair_shift (a r : ℝ) (f : C → ℝ) (i k : Fin m) (p t : Fin n) :
    (∑ x : Fin m → Fin n → C, weight a r x * f (x i p) * f (x k t)) =
      point a r f (k-i) (t-p) := by
  rw [point_sum]
  conv_rhs => rw [← Equiv.sum_comp (translate i p)]
  simp only [weight_translate,translate_apply,add_zero,add_sub_cancel]

omit [Nonempty C] in
theorem block_identity (a r : ℝ) (f : C → ℝ) (hm : j ≤ m) :
    blockSum a r f n m j =
      intervalMean j fun i => intervalMean j fun p =>
        intervalMean j fun k => intervalMean j fun t =>
          point a r f (Fin.ofNat m k.val - Fin.ofNat m i.val)
            (Fin.ofNat n t.val - Fin.ofNat n p.val) := by
  rw [block_sum _ _ _ hm]
  simp only [← pair_shift,intervalMean_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [sample,intervalMean_mul,mul_intervalMean,sq,mul_assoc]

omit [NeZero n] in
theorem moment_restrict (D : Calibrated C P) (hf : ∑ i, f i = 0)
    (hj : 0 < j) (hm : j ≤ m) :
    moment P f m m j ≤ ((m:ℝ)/j)^2 * meanSpin P f m := by
  let : NeZero j := ⟨hj.ne'⟩
  rw [moment_eq,block_identity _ _ _ hm,meanSpin_eq,susceptibility]
  let w := point (m := m) (n := m) (scale P) (bond l) f
  have hw (i p : Fin m) : 0 ≤ w i p :=
    point_nonneg _ (bond_dual D) (bond_pos D.ang D.acute) hf _ _
  refine le_trans ?_ (intervalMean_const (j := j) _).le
  refine intervalMean_mono fun i => ?_
  refine le_trans ?_ (intervalMean_const (j := j) _).le
  refine intervalMean_mono fun p => ?_
  refine le_trans (intervalMean_mono fun k =>
    intervalMean_subset (hw _) hj hm (Fin.ofNat m p.val)) ?_
  rw [mul_intervalMean,sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left
    (intervalMean_subset (w := fun i => intervalMean m (w i)) ?_ hj hm _) (by positivity)
  exact fun i => mul_nonneg (by positivity) (sum_nonneg fun p _ => hw i p)

end Quench.Potts.SpinTorus
end
