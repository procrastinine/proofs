module

public import Quench.Potts.Marks.Damping
public import Quench.Matrices.GramMonotone
public import Quench.Potts.Torus.SquarePower

/-!
# A two-point function on the time axis

At fixed time the spatially translated covariance is bounded in
absolute value by its value at zero displacement. Along the time
axis the same expression decreases up to half of the period, and
a short interval average bounds it after an explicit error.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Heat RowSpectrum

variable {C : Type*} [Fintype C] [DecidableEq C]
  {n m t s k d : ℕ} [NeZero n] {l : ℝ} {P : Bulk l}

def axis (P : Bulk l) (f : C → ℝ) (n : ℕ) [NeZero n] (t s : ℕ) :=
  spinWord (transfer C n (scale P) (bond l)) (fun x => f (x 0)) (fun x => f (x 0)) t s

theorem axis_swap (P : Bulk l) (f : C → ℝ) (t s : ℕ) :
    axis P f n t s = axis P f n s t := spinWord_swap _ _ _ _ _

theorem axis_point [NeZero m] (P : Bulk l) (f : C → ℝ) (i : Fin m) :
    point (scale P) (bond l) f i (0 : Fin n) = axis P f n i.val (m-i.val) := rfl

variable [Nonempty C] (D : Calibrated C P)

include D

theorem axis_nonneg (f : C → ℝ) (t s : ℕ) : 0 ≤ axis P f n t s := by
  unfold axis
  let g := gram n (scale P) (bond_dual D)
  rw [← g.part_univ]
  exact g.part_nonneg _ _ _ _ _

theorem axis_mono (f : C → ℝ) (hk : k ≤ t) (ht : t ≤ s) :
    axis P f n t s ≤ axis P f n k (s+(t-k)) :=
  (gram n _ (bond_dual D)).time_mono _ hk ht

theorem axis_one (f : C → ℝ) (ht : t ≤ s) :
    axis P f n t s ≤ moment P f n (t+s) 1 := by
  rw [moment_eq,blockSum]
  have he : sample 1 f = (fun x : Fin n → C => f (x 0)) := by
    funext x
    simp [sample,intervalMean,Fin.ofNat_eq_cast]
  rw [he]
  exact (gram n _ (bond_dual D)).time_block _ (by omega) ht

local notation "X" => (Fin n → C)

theorem axis_expansion {S : RowSpectrum C n} (h : S.Orthonormal) (f : C → ℝ) (t s : ℕ) :
    axis P f n t s = ∑ i, ∑ j, S.base P i^s * S.base P j^t * ‖S.spin f i j‖^2 :=
  h.positive_expansion D _ t s

theorem point_axis [NeZero m] (f : C → ℝ) (i : Fin m) (p : Fin n) :
    |point (scale P) (bond l) f i p| ≤ axis P f n i.val (m-i.val) := by
  obtain ⟨S,hS,_⟩ := exists_orthonormal C n (Equiv.refl C)
  change |spinWord (transfer C n (scale P) (bond l)) (fun x => f (x 0))
    (fun x => f (x p)) i.val (m-i.val)| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real,hS.expansion D,axis_expansion D hS]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_))
  rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg (pow_nonneg (S.base_nonneg P _) _)
    (pow_nonneg (S.base_nonneg P _) _)), norm_mul,norm_star,S.spin_site f a b p,
    norm_mul,norm_pow,S.ratio_norm,one_pow,one_mul,sq]
  exact le_rfl

theorem axis_loss {S : RowSpectrum C n} (h : S.Orthonormal) (f : C → ℝ)
    (hd : 0 < d) (hn : d ≤ n) (hk : 0 < k) (hkd : phaseScale * k ≤ d) (t s : ℕ) :
    axis P f n (t+d) (s+d) ≤
      spinWord (transfer C n (scale P) (bond l)) (sample k f) (sample k f) (t+d) (s+d) +
        1/8 * axis P f n t s := by
  rw [axis_expansion D h,axis_expansion D h,h.positive_expansion D,
    Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have he := mul_le_mul_of_nonneg_left (S.damped_entry D f i j hd hn hk hkd)
    (mul_nonneg (pow_nonneg (S.base_nonneg P i) s) (pow_nonneg (S.base_nonneg P j) t))
  rw [pow_add,pow_add]
  convert he using 1 <;> ring

theorem axis_step (f : C → ℝ)
    (hd : 0 < d) (hn : d ≤ n) (hk : 0 < k) (hkd : phaseScale * k ≤ d)
    (hkt : k ≤ t+d+1) (ht : t ≤ s) :
    axis P f n (t+d) (s+d) ≤
      moment P f n ((t+d)+(s+d)) k + 1/8 * axis P f n t s := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨S,hS,_⟩ := exists_orthonormal C n (Equiv.refl C)
  refine (axis_loss D hS f hd hn hk hkd t s).trans (add_le_add ?_ le_rfl)
  rw [moment_eq,blockSum]
  exact (gram n _ (bond_dual D)).time_block _ hkt (by omega)

end Quench.Potts.SpinTorus
