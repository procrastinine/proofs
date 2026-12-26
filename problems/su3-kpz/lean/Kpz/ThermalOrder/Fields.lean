import Kpz.ThermalOrder.Sums
import Kpz.ThermalCorrected.PlaneView
import Kpz.ThermalCorrected.PhysicalPowers

/-!
# Spins and currents at integer positions

An operator is placed at every integer position and is zero if it does not fit into the open chain. With this convention the continuity equation has no boundary terms.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow Kpz.CurrentBound Kpz.Rows
open Kpz.Yangian (One Two)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator

variable {d w : ℕ} [NeZero d]

/-- A one-site matrix at the position `x` of the open chain with `n+1` sites. -/
def spinAt (q : One d) (n : ℕ) (x : ℤ) : Obs d (n+1) := if h : 0 ≤ x ∧ x ≤ n then loc ⟨x.toNat,by omega⟩ q else 0

/-- An operator on `w` sites that begins at the position `x`. -/
def placeAt (X : Obs d w) (n : ℕ) (x : ℤ) : Obs d (n+1) := if 0 ≤ x ∧ x+w ≤ n+1 then padL d 0 (n+1) x.toNat w X else 0

theorem spinAt_near (q : One d) (n l : ℕ) (x : ℤ) : Near l x (spinAt q n x) := by
  unfold spinAt
  split
  · rename_i h
    intro i hi
    refine comm_loc_of_ne (fun e => ?_) q
    rw [← e] at hi
    simp only at hi
    have : ((x.toNat:ℕ):ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg h.1
    rw [this,sub_self,abs_zero] at hi
    exact absurd hi (not_lt.mpr (Nat.cast_nonneg l))
  · exact Avoid.zero

theorem placeAt_near (X : Obs d w) (n : ℕ) (x : ℤ) : Near w x (placeAt X n x) := by
  unfold placeAt
  split
  · rename_i h
    have hx : ((x.toNat:ℕ):ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg h.1
    intro i hi
    rcases lt_abs.mp hi with h' | h'
    · refine pad_before (o:=x.toNat) X i ?_
      have h₂ : ((x.toNat+w:ℕ):ℝ) < i.val := by push_cast; rw [hx]; linarith
      exact (by exact_mod_cast h₂ : x.toNat+w < i.val).le
    · refine pad_after (o:=x.toNat) X i ?_
      have h₂ : (i.val:ℝ) < (x.toNat:ℕ) := by rw [hx]; linarith [show (0:ℝ) ≤ w from Nat.cast_nonneg w]
      exact_mod_cast h₂
  · exact Avoid.zero

theorem spinAt_norm (q : One d) (n : ℕ) (x : ℤ) : ‖spinAt q n x‖ ≤ ‖q‖ := by
  unfold spinAt
  split
  · exact Kpz.Experiment.norm_loc_op_le _ q
  · rw [norm_zero]
    exact norm_nonneg q

theorem placeAt_norm (X : Obs d w) (n : ℕ) (x : ℤ) : ‖placeAt X n x‖ ≤ ‖X‖ := by
  unfold placeAt
  split
  · rename_i h
    exact Kpz.Experiment.norm_padL_le (by omega) 0 X
  · rw [norm_zero]
    exact norm_nonneg X

theorem spinAt_outside (q : One d) {n : ℕ} {x : ℤ} (h : ¬(0 ≤ x ∧ x ≤ n)) : spinAt q n x = 0 := dite_eq_right h

theorem placeAt_outside (X : Obs d w) {n : ℕ} {x : ℤ} (h : ¬(0 ≤ x ∧ x+w ≤ n+1)) : placeAt X n x = 0 := ite_eq_right h

theorem spinAt_loc (q : One d) {n : ℕ} (i : Fin (n+1)) : spinAt q n i.val = loc i q := by
  have h : 0 ≤ (i.val:ℤ) ∧ (i.val:ℤ) ≤ n := ⟨by omega,by omega⟩
  rw [spinAt,dite_eq_left h]
  congr 1

/-- The range of positions in a sum over an open chain, with one empty position on each side. -/
def box (n : ℕ) : Finset ℤ := Icc (-1) (n+1)

theorem sum_shift {M : Type*} [AddCommMonoid M] {n : ℕ} (u : ℤ → M) (hu : ∀ x, u x ≠ 0 → 0 ≤ x ∧ x ≤ n) : ∑ x ∈ box n, u (x-1) = ∑ x ∈ box n, u x := by
  refine sum_bij_ne_zero (fun x _ _ => x-1) (fun x _ hx => ?_) (fun a _ _ b _ _ h => by omega) (fun x _ hx => ?_) (fun _ _ _ => rfl)
  · have := hu _ hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · have := hu _ hx
    exact ⟨x+1,mem_Icc.mpr ⟨by omega,by omega⟩,by simpa using hx,by omega⟩

variable {η : Bond d} {q : One d} {β : ℝ}

/-- The time derivative as a linear map. -/
def dot (H : Obs d w) : Obs d w →ₗ[ℂ] Obs d w := Complex.I•(LinearMap.mulLeft ℂ H-LinearMap.mulRight ℂ H)

theorem dot_apply (H X : Obs d w) : dot H X = spinDeriv H X := rfl

theorem dot_mul (H X Y : Obs d w) : dot H (X*Y) = dot H X*Y+X*dot H Y := spinDeriv_mul H X Y

theorem dot_one (H : Obs d w) : dot H 1 = 0 := by
  rw [dot_apply,spinDeriv,mul_one,one_mul,sub_self,smul_zero]

theorem prefix_flow (hc : η.Conserves q) (n k : ℕ) (hk : k ≤ n+1) :
    dot (η.HZ 0 (n+1)) (∑ i : Fin (n+1) with i.val < k, loc i q) = -placeAt (η.jcur2 q) n (k-1) := by
  rcases Nat.eq_zero_or_pos k with rfl | h₀
  · rw [filter_false_of_mem fun i _ => Nat.not_lt_zero _,sum_empty,map_zero,placeAt_outside _ (by omega),neg_zero]
  rcases hk.lt_or_eq with h₁ | rfl
  · have h := left_derivative (n:=n) hc (density_eq η q) ⟨k-1,by omega⟩
    rw [leftWave_eq,Kpz.Yangian.place_apply,density_eq] at h
    have he : (∑ i : Fin (n+1) with i.val < k, loc i q) = Kpz.Yangian.left (⟨k-1,by omega⟩ : Fin n).succ q := by
      refine sum_congr (ext fun i => ?_) fun _ _ => rfl
      simp only [mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def,Fin.val_succ]
      omega
    rw [dot_apply,he,h,placeAt,ite_eq_left (by omega)]
    rw [show ((k:ℤ)-1).toNat = k-1 by omega]
  · rw [filter_true_of_mem fun i _ => i.isLt,placeAt_outside _ (by omega),neg_zero,dot_apply,spinDeriv,(η.HZ_comm_total hc 0 (n+1)).eq,sub_self,smul_zero]

/-- The time derivative of a spin is the difference of the currents on the two adjacent bonds. -/
theorem spin_flow (hc : η.Conserves q) (n : ℕ) (x : ℤ) :
    dot (η.HZ 0 (n+1)) (spinAt q n x) = placeAt (η.jcur2 q) n (x-1)-placeAt (η.jcur2 q) n x := by
  by_cases h : 0 ≤ x ∧ x ≤ n
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    have hk : k < n+1 := by omega
    have he : spinAt q n k = (∑ i : Fin (n+1) with i.val < k+1, loc i q)-∑ i : Fin (n+1) with i.val < k, loc i q := by
      have hs : (univ.filter fun i : Fin (n+1) => i.val < k+1) = insert ⟨k,hk⟩ (univ.filter fun i : Fin (n+1) => i.val < k) := by
        ext i
        simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
        omega
      rw [hs,sum_insert (by simp),add_sub_cancel_right]
      exact spinAt_loc q ⟨k,hk⟩
    rw [he,map_sub,prefix_flow hc n _ (by omega),prefix_flow hc n _ (by omega)]
    push_cast
    rw [add_sub_cancel_right]
    abel
  · rw [spinAt_outside q h,placeAt_outside _ (by omega),placeAt_outside _ (by omega),map_zero,sub_zero]

/-- The current on a bond is uncorrelated with the total charge. -/
theorem current_total {ψ : One d} (hψ : Admissible η ψ) (hc : η.Conserves q) {p : One d} (hp : η.Conserves p) (n : ℕ) (x : ℤ) :
    gibbs (fieldEnergy η β ψ n) 1 (placeAt (η.jcur2 q) n x*sumSpin p (n+1)) = 0 ∧ gibbs (fieldEnergy η β ψ n) 1 (sumSpin p (n+1)*placeAt (η.jcur2 q) n x) = 0 := by
  by_cases h : 0 ≤ x ∧ x+2 ≤ n+1
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    have hk := prefix_flow (η:=η) hc n (k+1) (by omega)
    push_cast at hk
    rw [add_sub_cancel_right] at hk
    have ht : dot (η.HZ 0 (n+1)) (sumSpin p (n+1)) = 0 := by
      rw [dot_apply,spinDeriv,sumSpin,(η.HZ_comm_total hp 0 (n+1)).eq,sub_self,smul_zero]
    let A := ∑ i : Fin (n+1) with i.val < k+1, loc i q
    have h₁ : placeAt (η.jcur2 q) n k*sumSpin p (n+1) = -dot (η.HZ 0 (n+1)) (A*sumSpin p (n+1)) := by
      rw [dot_mul,ht,mul_zero,add_zero,hk,Matrix.neg_mul,neg_neg]
    have h₂ : sumSpin p (n+1)*placeAt (η.jcur2 q) n k = -dot (η.HZ 0 (n+1)) (sumSpin p (n+1)*A) := by
      rw [dot_mul,ht,zero_mul,zero_add,hk,Matrix.mul_neg,neg_neg]
    exact ⟨by rw [h₁,gibbs_neg,dot_apply,gibbs_spinDeriv _ _ _ _ (hψ.stationary β n).commute,neg_zero],by rw [h₂,gibbs_neg,dot_apply,gibbs_spinDeriv _ _ _ _ (hψ.stationary β n).commute,neg_zero]⟩
  · rw [placeAt_outside _ h,zero_mul,mul_zero]
    simp [gibbs]

theorem current_mean {ψ : One d} (hψ : Admissible η ψ) (hc : η.Conserves q) (n : ℕ) (x : ℤ) : gibbs (fieldEnergy η β ψ n) 1 (placeAt (η.jcur2 q) n x) = 0 := by
  by_cases h : 0 ≤ x ∧ x+2 ≤ n+1
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    have hk := prefix_flow (η:=η) hc n (k+1) (by omega)
    push_cast at hk
    rw [add_sub_cancel_right] at hk
    rw [← neg_neg (placeAt _ n _),← hk,gibbs_neg,dot_apply,gibbs_spinDeriv _ _ _ _ (hψ.stationary β n).commute,neg_zero]
  · rw [placeAt_outside _ h]
    simp [gibbs]

theorem spinAt_total (q : One d) (n : ℕ) : ∑ x ∈ box n, spinAt q n x = sumSpin q (n+1) := by
  rw [sumSpin]
  symm
  refine sum_bij_ne_zero (fun i _ _ => (i.val:ℤ)) (fun i _ _ => mem_Icc.mpr ⟨by omega,by omega⟩) (fun a _ _ b _ _ h => Fin.ext (by exact_mod_cast h)) (fun x _ hx => ?_)
    (fun i _ _ => (spinAt_loc q i).symm)
  by_cases h : 0 ≤ x ∧ x ≤ n
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    exact ⟨⟨k,by omega⟩,mem_univ _,by rw [← spinAt_loc]; exact hx,rfl⟩
  · exact (hx (spinAt_outside q h)).elim

end Kpz.ThermalOrder
