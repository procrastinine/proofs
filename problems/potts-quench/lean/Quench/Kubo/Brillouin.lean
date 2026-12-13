module

public import Quench.Kubo.SiteSignal
public import Quench.Potts.Columns.Centred

/-!
# A centred set of representatives for the momentum lattice
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Real
open scoped Classical

variable {n : ℕ} {p : ℝ} {k : ℤ}

def signedIndex (j : Fin n) : ℤ := if 2*j.val < n then j.val else (j.val:ℤ) - n

theorem signedIndex_injective (n : ℕ) : Function.Injective (signedIndex (n := n)) := by
  intro i j h
  apply Fin.ext
  unfold signedIndex at h
  split_ifs at h <;> omega

theorem signedIndex_included (j : Fin n) : Spatial.included n (signedIndex j) := by
  unfold Spatial.included signedIndex
  split_ifs <;> omega

theorem signedIndex_mem (h : Spatial.included n k) : k ∈ univ.image (signedIndex (n := n)) := by
  unfold Spatial.included at h
  let j : Fin n := ⟨(if k < 0 then k+n else k).toNat,by split_ifs <;> omega⟩
  refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
  simp only [signedIndex,j]
  split_ifs <;> omega

theorem sum_signedIndex {F : ℤ → ℝ} (hF : ∀ k, ¬ Spatial.included n k → F k = 0) :
    ∑' k, F k = ∑ j : Fin n, F (signedIndex j) := by
  rw [tsum_eq_sum (s := univ.image (signedIndex (n := n))),sum_image (signedIndex_injective n).injOn]
  exact fun k hk => hF k fun h => hk (signedIndex_mem h)

def waveNumber (n : ℕ) (k : ℤ) : ℝ := 2*π*k/n

variable [NeZero n]

theorem waveNumber_allowed (n : ℕ) [NeZero n] (k : ℤ) :
    ∃ l : ℤ, waveNumber n k * n = 2*π*l :=
  ⟨k,div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne n)⟩

theorem waveNumber_bound (h : Spatial.included n k) : |waveNumber n k| ≤ π := by
  have hn := NeZero.pos n
  rw [waveNumber,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
    abs_of_pos (by positivity : 0 < (n:ℝ)),div_le_iff₀ (by positivity)]
  have hh : 2*|(k:ℝ)| ≤ n := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast Spatial.included_abs h
  nlinarith [pi_pos]

theorem waveNumber_cos (j : Fin n) (d : ℕ) :
    cos (waveNumber n (signedIndex j)*d) = cos (wave j*d) := by
  have hn := NeZero.pos n
  rw [signedIndex,waveNumber,wave]
  split
  · rw [Int.cast_natCast]
  · rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
        show 2*π*((j.val:ℝ)-n)/n*d = 2*π*j.val/n*d - d*(2*π) by field_simp,
        cos_sub_nat_mul_two_pi]

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {β : ℝ} {f : C → ℝ}

def mode (β t : ℝ) (f : C → ℝ) (n : ℕ) (p : ℝ) :=
  deriv (release β p (β*t/(2*π)) f n) 0

theorem mode_bound (hβ : 0 ≤ β) (hf : ∑ i, f i = 0) (k : ℤ) (t : ℝ) :
    |mode β t f n (waveNumber n k)| ≤ mode β 0 f n (waveNumber n k) := by
  have hp := waveNumber_allowed n k
  rw [mode,mode,(derivative _ hf hp t).deriv,(derivative _ hf hp 0).deriv,
    Thermal.cosine_zero,abs_mul,abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left (Thermal.cosine_bound _ _) hβ

theorem mode_inverse (β t : ℝ) (f : C → ℝ) (d : Fin n) :
    ∑ j : Fin n, cos (waveNumber n (signedIndex j)*d.val) * mode β t f n (waveNumber n (signedIndex j)) =
      n * deriv (localized β (β*t/(2*π)) f f n d.val) 0 := by
  rw [← site_inverse]
  refine sum_congr rfl fun j _ => ?_
  simp only [mode,response_sum,waveNumber_cos]

theorem mode_static (hβ : 0 ≤ β) (hf : ∑ i, f i = 0) (d : Fin n) :
    ∑ j : Fin n, mode β 0 f n (waveNumber n (signedIndex j)) *
        (1 - cos (waveNumber n (signedIndex j)*d.val)) =
      n * (β * ((Spatial.timeMode (bulkEnergy C) β f 0 0 n).re -
                 (Spatial.timeMode (bulkEnergy C) β f 0 d.val n).re)) := by
  have hz := mode_inverse β 0 f (0 : Fin n)
  simp only [Fin.val_zero,Nat.cast_zero,mul_zero,cos_zero,one_mul,zero_div] at hz
  simp only [mul_sub,mul_one,mul_comm (mode _ _ _ _ _) (cos _),sum_sub_distrib]
  rw [hz,mode_inverse,mul_zero,zero_div,site_static hβ hf d]
  have hs := site_static hβ hf (0 : Fin n)
  rw [Fin.val_zero] at hs
  rw [hs]

end Quench.Potts.Kubo
end
