module

public import Quench.Potts.Marks.BoxDamping
public import Quench.Potts.Torus.SpinIteration

/-!
# From block bounds to pointwise correlations

The argument uses the same phase estimate at every scale. Each
step removes equally many powers on the two sides, so an estimate
on a range of periods suffices.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus.BoxMark

open Matrix Heat
variable {C : Type*} {j n m t a b : ℕ} {r c d l : ℝ} {P : Bulk l}
variable [Fintype C] [DecidableEq C] {k h : ℕ} (Y : BoxMark C j)
local notation "w₀" => weight (scale P) (bond l)
local notation "Z" => unmarked C (scale P) (bond l)
variable [NeZero n] [NeZero m]

open RowSpectrum
variable [Nonempty C] (D : Calibrated C P) {u U : ℝ} {N L : ℕ}

include D

theorem axis_control (hj : 0 < j) (hL : 0 < L) (hp : phaseScale ≤ L)
    (hu : 0 ≤ u) (hu' : u ≤ 2) (hU : 0 ≤ U) (hn : t ≤ n) (ht : 2*t ≤ m)
    (hb : ∀ (q : ℕ) [NeZero q], m-2*t ≤ q → q ≤ m →
      (∀ i : Fin q, ∀ p : Fin n, 0 ≤ Y.pair P i p) ∧
      Y.pair P (0:Fin q) (0:Fin n) ≤ U * ((N:ℝ)/j)^u ∧
      ∀ k : ℕ, 64*j ≤ k → k ≤ t → Y.block P n q k ≤ U * ((N:ℝ)/k)^u) :
    Y.pair P (Fin.ofNat m t) (0:Fin n) ≤
      4 * ((256*(L:ℝ))^u * U * ((N:ℝ)/(t+1:ℕ))^u) := by
  induction t using Nat.strong_induction_on generalizing m with
  | ind t ih =>
    have bound {k : ℕ} (hk : 0 < k) (h : t+1 ≤ 256*L*k) :
        U * ((N:ℝ)/k)^u ≤ (256*(L:ℝ))^u * U * ((N:ℝ)/(t+1:ℕ))^u := by
      have h' : (↑(t+1:ℕ):ℝ) ≤ 256*L*k := by exact_mod_cast h
      exact (mul_le_mul_of_nonneg_left (size_change N hk (by positivity) h' hu) hU).trans_eq
        (by ring)
    obtain ⟨h₀,h₁,h₂⟩ := hb m (by omega) le_rfl
    rcases lt_or_ge t (2*L*(64*j)) with hs|hs
    · refine (Y.pair_bound D _ _).trans (h₁.trans ((bound hj ?_).trans ?_))
      · linarith [Nat.zero_le (L*j)]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    have hle : 2*L ≤ t := (Nat.le_mul_of_pos_right _ (by omega : 0 < 64*j)).trans hs
    obtain ⟨hk,hkt,hkd,htk⟩ := scale_size hL hle
    have hk' : 64*j ≤ t/(2*L) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm];exact hs)
    have htk' : t+1 ≤ 256*L*(t/(2*L)) :=
      htk.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    let d := t-t/2
    let q := m-2*d
    let _ : NeZero q := ⟨by unfold q d;omega⟩
    have hd : phaseScale * (t/(2*L):ℕ) ≤ d :=
      (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)).trans (by exact_mod_cast hkd)
    have hid : j+d < t := by
      have h := hk'.trans hkt
      unfold d
      omega
    obtain ⟨S,ho,_⟩ := exists_orthonormal C n (Equiv.refl C)
    have hstep := ho.box_step D Y (u := q) h₀ (by omega) hkt ht (by unfold d;omega)
      (by unfold d;omega) hd hid rfl
    rw [show t-d=t/2 by unfold d;omega] at hstep
    have hrec := @ih (t/2) (by omega) q inferInstance (by omega) (by unfold q d;omega) (by
      intro w hw hwa hwb
      obtain ⟨hw₁,hw₂,hw₃⟩ := hb w (by unfold q d at hwa;omega) (by unfold q d at hwb;omega)
      exact ⟨hw₁,hw₂,fun k hk hk' => hw₃ k hk (by omega)⟩)
    have h₃ := (h₂ _ hk' hkt).trans (bound hk htk')
    have h₄ := mul_le_mul_of_nonneg_left (half_size N hu hu' t)
      (show 0 ≤ (256*(L:ℝ))^u * U by positivity)
    linarith

end Quench.Potts.SpinTorus.BoxMark
