import Kpz.ThermalCurrent.BlockPhase
import Kpz.ThermalTransport.Physical

/-!
# From a stationary marked interval to the Fourier series of the cut

Conditionally on a marked interval, the rest of the response starts
at its right endpoint. The sums below keep that integer shift until
after taking the Fourier transform. No independence between the
position of the endpoint and the functional on the register is needed.
-/

noncomputable section

open Kpz.Setting

namespace Kpz.ThermalCurrent

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {ι : Type*}

theorem ph_nat (k : ℝ) (n : ℕ) : ph k n = ph k 1 ^ n := by
  induction n with
  | zero => simp [ph_zero]
  | succ n ih => rw [Nat.cast_succ, ph_add, ih, pow_succ]

/-- Extension by zero to all sites strictly before the endpoint r. -/
def delayed {V : Type*} [Zero V] (r : ℤ) (f : ℕ → V) (n : ℤ) :=
  if r ≤ n then f (n-r).toNat else 0

theorem delay_sum {V : Type*} [NormedAddCommGroup V] {v : V} (r : ℤ)
    {f : ℕ → V} (hf : HasSum f v) : HasSum (delayed r f) v := by
  have hi : Function.Injective (fun n : ℕ => r + n) := by
    intro i j h
    dsimp only at h
    omega
  refine (hi.hasSum_iff ?_).mp (hf.congr_fun ?_)
  · intro i hi
    have hl : ¬ r ≤ i := fun h => hi ⟨(i-r).toNat, by dsimp only; omega⟩
    simp [delayed,hl]
  · intro n
    simp [delayed]

theorem delayed_tsum_norm (r : ℤ) {Y : ℕ → H} (hy : Summable (fun n => ‖Y n‖))
    (L : H →L[ℂ] ℂ) :
    Summable (fun i => ‖delayed r (fun n => L (Y n)) i‖) ∧
    ∑' i, ‖delayed r (fun n => L (Y n)) i‖ ≤ ‖L‖ * ∑' n, ‖Y n‖ := by
  have h₁ (j) : ‖L (Y j)‖ ≤ ‖L‖ * ‖Y j‖ := L.le_opNorm _
  have h₂ := Summable.of_nonneg_of_le (fun j => norm_nonneg _) h₁ (hy.mul_left ‖L‖)
  have h₃ : HasSum (fun i => ‖delayed r (fun n => L (Y n)) i‖) (∑' n, ‖L (Y n)‖) := by
    refine (delay_sum r h₂.hasSum).congr_fun ?_
    intro i
    simp [delayed,apply_ite norm]
  refine ⟨h₃.summable,?_⟩
  rw [h₃.tsum_eq, ← tsum_mul_left]
  exact h₂.tsum_le_tsum h₁ (hy.mul_left _)

theorem delay_fourier [CompleteSpace H] (r : ℤ) {Y : ℕ → H}
    (hy : Summable (fun n => ‖Y n‖)) (L : H →L[ℂ] ℂ) (k : ℝ) :
    HasSum (fun i => ph k i * delayed r (fun n => L (Y n)) i)
      (ph k r * L (∑' j, ph k 1 ^ j • Y j)) := by
  have hz := (summable_phase (norm_ph k 1).le hy).1.of_norm
  refine (delay_sum r ((hz.hasSum.mapL L).mul_left (ph k r))).congr_fun ?_
  intro i
  by_cases h : r ≤ i
  · simp only [delayed, ite_eq_left h, map_smul, smul_eq_mul,← ph_nat,← mul_assoc,
      ← ph_add, show r + ((i-r).toNat:ℤ) = i from by omega]
  · simp [delayed,h]

/-- Each functional includes the probability of its own marked
interval. The endpoint may be negative for a shifted insertion. -/
structure Marked (ι : Type*) (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  right : ι → ℤ
  L : ι → H →L[ℂ] ℂ
  absolute : Summable fun i => ‖L i‖

namespace Marked

variable (M : Marked ι H) {Y : ℕ → H}

def entry (Y : ℕ → H) (i : ι) (n : ℤ) :=
  delayed (M.right i) (fun j => M.L i (Y j)) n

def signal (Y : ℕ → H) (n : ℤ) := ∑' i, M.entry Y i n

def fourier (k : ℝ) := ∑' i, ph k (M.right i) • M.L i

theorem pairs (hy : Summable (fun n => ‖Y n‖)) :
    Summable (Function.uncurry (fun i n => ‖M.entry Y i n‖)) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  exact ⟨fun i => (delayed_tsum_norm (M.right i) hy (M.L i)).1,
    Summable.of_nonneg_of_le (fun i => tsum_nonneg fun n => norm_nonneg _)
      (fun i => (delayed_tsum_norm (M.right i) hy (M.L i)).2) (M.absolute.mul_right _)⟩

theorem absolute_signal (hy : Summable (fun n => ‖Y n‖)) :
    Summable (fun n => ‖M.signal Y n‖) ∧
      ∑' n, ‖M.signal Y n‖ ≤ (∑' i, ‖M.L i‖) * ∑' n, ‖Y n‖ := by
  have h := M.pairs hy
  have h₁ (n : ℤ) : ‖M.signal Y n‖ ≤ ∑' i, ‖M.entry Y i n‖ :=
    norm_tsum_le_tsum_norm (h.prod_symm.prod_factor n)
  have h₂ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) h₁ h.prod_symm.prod
  refine ⟨h₂,(h₂.tsum_le_tsum h₁ h.prod_symm.prod).trans ?_⟩
  rw [h.tsum_comm,← tsum_mul_right]
  exact h.prod.tsum_le_tsum (fun i => (delayed_tsum_norm (M.right i) hy (M.L i)).2)
    (M.absolute.mul_right _)

theorem fourier_series (k : ℝ) :
    HasSum (fun i => ph k (M.right i) • M.L i) (M.fourier k) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_smul, norm_ph, one_mul] using M.absolute

theorem fourier_eval (k : ℝ) (Z : H) :
    HasSum (fun i => ph k (M.right i) * M.L i Z) (M.fourier k Z) :=
  (M.fourier_series k).mapL (ContinuousLinearMap.apply ℂ ℂ Z)

theorem transform [CompleteSpace H] (hy : Summable (fun n => ‖Y n‖)) (k : ℝ) :
    HasSum (fun n => ph k n * M.signal Y n)
      (M.fourier k (∑' j, ph k 1 ^ j • Y j)) := by
  let f (p : ι × ℤ) := ph k p.2 * M.entry Y p.1 p.2
  have hf : Summable f := by
    apply Summable.of_norm
    simp only [f,norm_mul,norm_ph,one_mul]
    exact M.pairs hy
  have hh : HasSum f (M.fourier k (∑' j, ph k 1 ^ j • Y j)) := by
    convert hf.hasSum using 1
    rw [hf.tsum_prod,← (M.fourier_eval k _).tsum_eq]
    exact tsum_congr fun i => (delay_fourier (M.right i) hy (M.L i) k).tsum_eq.symm
  apply (Equiv.prodComm ℤ ι).hasSum_iff.mpr hh |>.prod_fiberwise
  intro n
  rw [signal, ← tsum_mul_left]
  exact (hf.prod_symm.prod_factor n).hasSum

end Marked

end Kpz.ThermalCurrent
