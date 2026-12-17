import Kpz.ModeExclusion.PulseOriented

/-!
# Uniform averages over cuts

Averaging the spin cut commutes with all row actions. The estimates
below also hold in the space of observations against bounded tests.
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A finite average with scalars in the field used by the trace pairing. -/
def cutMean (m : ℕ) (f : ℕ → E) : E := (m:ℂ)⁻¹ • ∑ i ∈ range m, f i

lemma map_cutMean {P : Type*} [FunLike P E F] [LinearMapClass P ℂ E F]
    (g : P) (m : ℕ) (f : ℕ → E) :
    g (cutMean m f) = cutMean m (fun i => g (f i)) := by
  rw [cutMean,cutMean,map_smul,map_sum]

lemma cutMean_norm (m : ℕ) (f : ℕ → E) :
    ‖cutMean m f‖ = (m:ℝ)⁻¹ * ‖∑ i ∈ range m, f i‖ := by
  rw [cutMean,norm_smul,norm_inv,Complex.norm_natCast]

lemma cutMean_bound {m : ℕ} {f : ℕ → E} {D : ℝ}
    (hD : 0 ≤ D) (hf : ∀ i < m, ‖f i‖ ≤ D) : ‖cutMean m f‖ ≤ D := by
  rw [cutMean_norm]
  have h := (norm_sum_le (range m) f).trans (sum_le_sum fun i hi => hf i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  rcases Nat.eq_zero_or_pos m with hm|hm
  · simpa [hm] using hD
  · exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hm)).mpr h

lemma cutMean_sub (m : ℕ) (f g : ℕ → E) :
    cutMean m (fun i => f i - g i) = cutMean m f - cutMean m g := by
  rw [cutMean,cutMean,cutMean,sum_sub_distrib,smul_sub]

lemma cutMean_add (m : ℕ) (f g : ℕ → E) :
    cutMean m (fun i => f i + g i) = cutMean m f + cutMean m g := by
  rw [cutMean,cutMean,cutMean,sum_add_distrib,smul_add]

lemma cutMean_smul (m : ℕ) (c : ℂ) (f : ℕ → E) :
    cutMean m (fun i => c • f i) = c • cutMean m f := by
  rw [cutMean,cutMean,←smul_sum,smul_comm]

lemma cutMean_comm (m k : ℕ) (f : ℕ → ℕ → E) :
    cutMean m (fun i => cutMean k (f i)) =
      cutMean k (fun j => cutMean m (fun i => f i j)) := by
  simp only [cutMean,←smul_sum]
  rw [sum_comm,smul_comm]

lemma cutMean_const {m : ℕ} (hm : 1 ≤ m) (x : E) : cutMean m (fun _ => x) = x := by
  rw [cutMean,sum_const,card_range,←Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr (by omega)

lemma cutMean_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ℕ → ι → E) :
    cutMean m (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, cutMean m (fun i => f i j) := by
  simp only [cutMean,←smul_sum]
  rw [sum_comm]

lemma cutMean_neg (m : ℕ) (f : ℕ → E) :
    cutMean m (fun i => -f i) = -cutMean m f := by
  rw [cutMean,cutMean,sum_neg_distrib,smul_neg]

def spread (m : ℕ) (x : Hs d) := cutMean m (fun i => Sh i x)

lemma spread_zero (m : ℕ) : spread m (0 : Hs d) = 0 := by simp [spread,cutMean]

lemma spread_norm (m : ℕ) (x : Hs d) : ‖spread m x‖ ≤ ‖x‖ :=
  cutMean_bound (norm_nonneg _) fun _ _ => (LinearIsometryEquiv.norm_map _ _).le

lemma spread_equivariant (h : ShComm T) (m : ℕ) (x : Hs d) :
    T (spread m x) = spread m (T x) := by
  rw [spread,spread,map_cutMean]
  exact congrArg (cutMean m) (funext fun i => h i x)

lemma spread_sub (m : ℕ) (x y : Hs d) :
    spread m (x-y) = spread m x - spread m y := by
  simp_rw [spread,map_sub,cutMean_sub]

lemma spread_add (m : ℕ) (x y : Hs d) :
    spread m (x+y) = spread m x + spread m y := by
  simp_rw [spread,map_add,cutMean_add]

lemma spread_shift (m : ℕ) (x : Hs d) (k : ℤ) :
    spread m (Sh k x) = Sh k (spread m x) := by
  simp_rw [spread,map_cutMean,Sh_add,add_comm k]

end Kpz.ModeExclusion.Quantum
