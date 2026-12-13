module

public import Mbl.Localization.Ends
public import Mbl.Memory.AlmostCommuting

/-!
# Exact Hamiltonian split for a transmitting segment

Keep a one-particle mode on the left if it has amplitude above the
threshold anywhere on the left contact. Edit the resulting spectral
filter only at the contacts. The two second-quantized pieces add to the
physical spin Hamiltonian exactly. Each avoids the opposite contact,
and their commutator is small. In particular the cost of attaching
external systems will not involve their norms.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem
open scoped Matrix.Norms.L2Operator

namespace Bridge

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {L R : Finset I}
    {H : Matrix I I ℝ} {M δ : ℝ}

/-- Norm allowance for the segment energy attributed to either side. -/
def capacity (n : ℕ) (M δ : ℝ) : ℝ := 2 * n * M + (n : ℝ) ^ 3 * M * δ

/-- Upper bound on the commutator of the two pieces. -/
def transmission (n : ℕ) (M δ : ℝ) : ℝ := 2 * (n : ℝ) ^ 4 * M ^ 2 * δ

/-- A split of the physical Hamiltonian. Each piece has exact support
away from the opposite contact. -/
structure Pieces (L R : Finset I) (G K B : Spin.Operator I) (C ε : ℝ) : Prop where
  sum : G = K + B
  leftHermitian : K.IsHermitian
  rightHermitian : B.IsHermitian
  awayRight : OnSites (Finset.univ \ R) (K : Op (fun _ : I => Bool))
  awayLeft : OnSites (Finset.univ \ L) (B : Op (fun _ : I => Bool))
  leftNorm : ‖K‖ ≤ C
  rightNorm : ‖B‖ ≤ C
  commutator : ‖K * B - B * K‖ ≤ ε

/-- Existence of a split with prescribed allowances. -/
def HasSplit (L R : Finset I) (G : Spin.Operator I) (C ε : ℝ) : Prop :=
  ∃ K B, Pieces L R G K B C ε

theorem split_norms {D : Type*} [CStarAlgebra D] {U : Modes H}
    (F : CAR I D) (hh : H.IsHermitian) (hc : U.Cross L R δ)
    (hm : 0 ≤ M) (he : ∀ a, |U.energy a| ≤ M) (hδ : 0 ≤ δ) :
    let Q := trim H (U.filtered (U.select L δ)) L R
    let C := capacity (Fintype.card I) M δ
    ‖F.lift Q‖ ≤ C ∧ ‖F.lift (H - Q)‖ ≤ C ∧
    ‖F.lift Q * F.lift (H - Q) - F.lift (H - Q) * F.lift Q‖ ≤
      transmission (Fintype.card I) M δ := by
  let P := U.filtered (U.select L δ)
  let Q := trim H P L R
  let n : ℝ := Fintype.card I
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hh' : ‖F.lift H‖ ≤ n * M := F.lift_norm_levels U he
  have hp : ‖F.lift P‖ ≤ n * M :=
    F.lift_norm_levels (U.refilter (U.select L δ)) (U.select_le hm he L δ)
  have hdist : ‖F.lift Q - F.lift P‖ ≤ n ^ 3 * M * δ := by
    rw [← F.lift_sub]
    exact (F.lift_norm_entries (A := Q - P) (trim_error hh hc he hδ)).trans_eq
      (by unfold n; ring)
  have hq : ‖F.lift Q‖ ≤ n * M + n ^ 3 * M * δ := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (F.lift Q) (F.lift P) 0
    rw [sub_zero, sub_zero] at ht
    linarith
  change ‖F.lift Q‖ ≤ 2 * n * M + n ^ 3 * M * δ ∧
    ‖F.lift (H - Q)‖ ≤ 2 * n * M + n ^ 3 * M * δ ∧ _
  refine ⟨by linarith [mul_nonneg hn hm], ?_, ?_⟩
  · rw [F.lift_sub]
    exact (norm_sub_le _ _).trans ((add_le_add hh' hq).trans_eq (by ring))
  · have hcom : Commute (F.lift P) (F.lift H) := F.filtered_commute U _
    have hid : F.lift Q * F.lift (H - Q) - F.lift (H - Q) * F.lift Q =
        (F.lift Q - F.lift P) * F.lift H - F.lift H * (F.lift Q - F.lift P) := by
      rw [F.lift_sub, mul_sub, sub_mul, sub_mul, mul_sub, hcom.eq]
      abel
    change ‖F.lift Q * F.lift (H - Q) - F.lift (H - Q) * F.lift Q‖ ≤ _
    rw [hid]
    refine (commutator_le _ _).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 2))
      hh' (norm_nonneg _) (by positivity)).trans_eq (by unfold transmission n; ring)

/-- A small endpoint correlator produces an exact split of the spin
Hamiltonian with dimension-free control relative to the external systems. -/
theorem split_of_cross (hp : Function.Injective p) (hLR : Ends p L R)
    (ha : PathMatrix p H) (hh : H.IsHermitian) {U : Modes H} (hc : U.Cross L R δ)
    (hm : 0 ≤ M) (he : ∀ a, |U.energy a| ≤ M) (hδ : 0 ≤ δ) :
    HasSplit L R (Spin.exchange H) (capacity (Fintype.card I) M δ)
      (transmission (Fintype.card I) M δ) := by
  let F := Spin.fermions hp
  let P := U.filtered (U.select L δ)
  let Q := trim H P L R
  have hq : Q.IsHermitian := trim_hermitian hh (U.filtered_hermitian _) _ _
  have hl : EndRegion p L := Or.inl hLR.lo
  have hr : EndRegion p R := Or.inr hLR.hi
  have hnorm := split_norms F hh hc hm he hδ
  refine ⟨F.lift Q, F.lift (H - Q), ?_, F.lift_selfAdjoint (spectral hq),
    F.lift_selfAdjoint (spectral (hh.sub hq)), ?_, ?_, hnorm.1, hnorm.2.1, hnorm.2.2⟩
  · rw [Spin.exchange_eq hp ha, F.lift_sub]
    change F.lift H = _
    abel
  · exact hr.lift_onSites hp (fun _ _ ht => left_zero (hLR.cross_zero ha) P ht)
  · exact hl.lift_onSites hp (fun _ _ ht => right_zero H P R ht)

end Bridge

end Mbl.Localization
