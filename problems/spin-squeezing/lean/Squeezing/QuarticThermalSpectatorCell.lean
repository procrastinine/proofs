module

public import Squeezing.QuarticThermalAdjustedMatch

@[expose] public section

/-!
# An explicit family of active spins and spectators

Each group of 256 spins has one free spectator and one active dimer of
strength $-5$. The other active spins contribute to the collective
ferromagnetic coupling. The additional exchange coefficients cancel
exactly the isotropic interactions involving the spectator block.
-/

noncomputable section
namespace Squeezing.QuarticThermal.Spectator.Cell

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture
open Axial GuardHilbert

abbrev sites (n : ℕ) := 255*n+n
abbrev Links (n : ℕ) := Edges (255*n) n (Fin n)

def start (n : ℕ) (i : Fin n) : Fin (255*n) := ⟨i.val,by omega⟩
def finish (n : ℕ) (i : Fin n) : Fin (255*n) := ⟨n+i.val,by omega⟩
def bond (n : ℕ) (_ : Fin n) : ℝ := -5

def l (n : ℕ) : Links n → Fin (sites n) := left n (start n)
def r (n : ℕ) : Links n → Fin (sites n) := right n (finish n)
def w (n : ℕ) : Links n → ℝ := weight (255*n) n (bond n)

theorem count (n : ℕ) : (sites n:ℝ) = 256*(n:ℝ) := by
  unfold sites
  push_cast
  ring

theorem count_le {n : ℕ} (hn : 0 < n) : 256 ≤ sites n := by unfold sites; omega

theorem sign (n : ℕ) : ∀ e, w n e ≤ 0 := by
  rintro (e|e|e)
  · norm_num [w,weight,bond]
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

theorem mass {n : ℕ} (hn : 0 < n) : Polarized.negativeMass (w n) ≤ (sites n:ℝ)/32 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h (e : Links n) : max (-w n e) 0 = -w n e :=
    max_eq_left (neg_nonneg.mpr (sign n e))
  unfold Polarized.negativeMass
  simp_rw [h]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,count]
  simp only [w,weight,bond,neg_neg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  linarith

theorem absolute {n : ℕ} (hn : 0 < n) : (∑ e, |w n e|) ≤ (1/32:ℝ)*(sites n:ℝ) := by
  have he (e : Links n) : |w n e| = max (-w n e) 0 :=
    (abs_of_nonpos (sign n e)).trans (max_eq_left (neg_nonneg.mpr (sign n e))).symm
  simp_rw [he]
  exact (mass hn).trans_eq (by ring)

theorem favorable (n : ℕ) : Polarized.favorable (l n) (r n) (w n) := by
  refine ⟨n,by unfold sites; omega,?_⟩
  let f (e : Links n) := if HybridMatch.spins (sites n) n (l n e) ≠
    HybridMatch.spins (sites n) n (r n e) then w n e else 0
  have ht (i : Fin n) : f (.inl i) = -5 := by
    have hl : HybridMatch.spins (sites n) n (l n (.inl i)) = false := by
      simp [HybridMatch.spins,ThermalMatch.prefixSigns,l,left,start]
    have hr : HybridMatch.spins (sites n) n (r n (.inl i)) = true := by
      simp [HybridMatch.spins,ThermalMatch.prefixSigns,r,right,finish]
    simp [f,hl,hr,w,weight,bond]
  have hg (e : Links n) : f e ≤ 0 := by
    unfold f
    split_ifs
    · exact sign n e
    · exact le_refl _
  have hs : (∑ e, f e) ≤ (n:ℝ)*(-5) := by
    rw [Fintype.sum_sum_type]
    apply le_trans (add_le_of_nonpos_right (Finset.sum_nonpos (fun _ _ => hg _)))
    simp [ht]
  change (∑ e, f e) + (n:ℝ) ≤ -(sites n:ℝ)/64
  rw [count]
  linarith

def Hamiltonian (n k : ℕ) : Op (sites n) :=
  adjusted (base (l n) (r n) (w n)) (signal (255*n) n k)

def reference (n : ℕ) : Op (sites n) := magnet (l n) (r n) (w n) 1

theorem admissible {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Modulation (base (l n) (r n) (w n)) (signal (255*n) n k) :=
  modulation hn (start n) (finish n) (bond n) k

end Squeezing.QuarticThermal.Spectator.Cell
