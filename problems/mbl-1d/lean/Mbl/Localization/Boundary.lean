module

public import Mbl.Localization.Comparison
public import Mbl.Localization.QuasiLocal

/-!
# Changing a remote background

When two one-particle Hamiltonians agree on an interval, their modes
assigned to its center are close up to sign, except at a resonance with
the spectrum obtained by removing the center. The bound below is uniform
in both exterior Hamiltonians once the correlator estimates hold.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {i : I}
    {H A B : Matrix I I ℝ} {d q g : ℝ} {x : I → ℝ}

theorem small_decay (hq : 0 < q) (hq' : q ≤ 1 / 64) (hd : d ≤ q ^ 2) :
    d ≤ 1 / 4096 := by nlinarith

theorem LocalizedAt.small_leakage {U : Modes H} (h : LocalizedAt p i U d)
    (hp : Function.Injective p) (hd : 0 ≤ d) (hd' : d ≤ 1 / 4096) :
    U.leakage i ≤ 1 / 8 := by
  refine (h.leakage_bound hp hd (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The absolute tail is quadratic in the scale used for the deleted
spectrum test. -/
theorem LocalizedAt.small_tail {U : Modes H} (h : LocalizedAt p i U d)
    (hp : Function.Injective p) (hd : 0 ≤ d)
    (hq : 0 < q) (hq' : q ≤ 1 / 64) (hdq : d ≤ q ^ 2) (R : ℕ) :
    (∑ k ∈ Finset.univ \ window (distance p i) (2 * R), |U.entry (U.assignment i) k|) ≤
      64 * (q ^ (R + 1)) ^ 2 := by
  have hd' := small_decay hq hq' hdq
  have hl := h.small_leakage hp hd hd'
  refine (h.absolute_tail hp hd (by linarith) (by linarith) R).trans ?_
  rw [div_le_iff₀ (by linarith), pow_right_comm]
  have he := pow_le_pow_left₀ hd hdq (R + 1)
  nlinarith [mul_nonneg (show 0 ≤ (q ^ 2) ^ (R + 1) by positivity)
    (show 0 ≤ 1 / 2 - d by linarith)]

namespace Spin

/-- Change in a conserved sign after perturbing only beyond distance 2R. -/
def boundaryError (q : ℝ) (R : ℕ) : ℝ :=
  256 * (34 * (4 * (R : ℝ) + 1) + 2) * q ^ (R + 1)

/-- The modes need not be chosen by a consistent eigenvalue ordering.
Only the matrices on the common interval and the absolute correlator
bounds matter. -/
theorem boundary_stability (hp : Function.Injective p)
    {U : Modes (A + diagonal x)} {V : Modes (B + diagonal x)}
    (hu : LocalizedAt p i U d) (hv : LocalizedAt p i V d)
    (ha : A.IsHermitian) (hA : Hopping A g) (hB : Hopping B g) (hg : g ≤ 1)
    (hd : 0 ≤ d) (hq : 0 < q) (hq' : q ≤ 1 / 64) (hdq : d ≤ q ^ 2)
    (R : ℕ) (he : SameOn (window (distance p i) (2 * R)) A B)
    (hn : ¬ NearMinor A (window (distance p i) (2 * R)) i (2 * q ^ (R + 1)) x) :
    ‖dressedSpin hp U i - dressedSpin hp V i‖ ≤ boundaryError q R := by
  let S := window (distance p i) (2 * R)
  let δ := q ^ (R + 1)
  let η := 64 * δ ^ 2
  let u := U.entry (U.assignment i)
  let v := V.entry (V.assignment i)
  have hd' := small_decay hq hq' hdq
  have hi : i ∈ S := by simp [S]
  have hδ : 0 < δ := pow_pos hq _
  have hδ' : δ ≤ 1 / 64 := (pow_le_of_le_one hq.le (by linarith) (Nat.succ_ne_zero R)).trans hq'
  have hη : 0 ≤ η := by unfold η; positivity
  have hη' : η ≤ δ := by unfold η; nlinarith
  have htu := hu.small_tail hp hd hq hq' hdq R
  have htv := hv.small_tail hp hd hq hq' hdq R
  have hcu := U.concentrated (hu.small_leakage hp hd hd')
  have hcv := V.concentrated (hv.small_leakage hp hd hd')
  have hsame : SameOn S B A := fun j hj k hk => (he j hj k hk).symm
  have hru := hA.restrict hg (U.eigen (U.assignment i)) htu
  have hrv := (hB.restrict hg (V.eigen (V.assignment i)) htv).transfer hsame
  have hb := difference_bound hcu hcv hi ha hη hη' (by linarith) hru hrv htu htv hn
  have he' : (∑ k, |difference i u v k|) ≤ (34 * (S.card : ℝ) + 2) * 64 * δ := by
    apply le_of_mul_le_mul_left _ hδ
    refine hb.trans_eq ?_
    unfold η
    ring
  have hc : (S.card : ℝ) ≤ 4 * (R : ℝ) + 1 := by
    have hh : S.card ≤ 4 * R + 1 := (window_card hp i _).trans (by omega)
    exact_mod_cast hh
  refine ((fermions hp).compare_charges hcu hcv).trans ?_
  have ht := mul_le_mul_of_nonneg_left he' (by norm_num : (0 : ℝ) ≤ 4)
  refine ht.trans ?_
  change 4 * ((34 * (S.card : ℝ) + 2) * 64 * δ) ≤
    256 * (34 * (4 * (R : ℝ) + 1) + 2) * δ
  linarith [mul_le_mul_of_nonneg_right hc hδ.le]

end Spin

end Mbl.Localization
