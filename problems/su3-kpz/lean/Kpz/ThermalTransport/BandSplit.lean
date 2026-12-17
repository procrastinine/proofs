import Kpz.ThermalTransport.Band

/-!
# Splitting the current before estimating the pairing

Only the band containing the test is estimated as a single wave.
All exterior lags are estimated absolutely.
-/

noncomputable section
open Matrix Finset Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound
open Kpz.ThermalState Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport
open Auxiliary

variable {d n L H : ℕ} [NeZero d] {η : Bond d} {β B D : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}

omit [Nonempty α] in
theorem band_expansion (H c : ℕ) (Z : Obs d 2) (x : ℝ) (X : Obs d n) :
    gibbs (η.HZ 0 n) β (Xᴴ * R.TcU (bandAt Z x H c n)) =
      ∑ i ∈ lagInterval H, ph x i *
        gibbs (η.HZ 0 n) β (Xᴴ * R.TcU (padL d 0 n ((c:ℤ)+i).toNat 2 Z)) := by
  change gibbs _ _ (_ * R.TcUL _) = _
  rw [bandAt,map_sum,Finset.mul_sum,gibbs_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,Matrix.mul_smul,gibbs_smul]
  rfl

omit [Nonempty α] in
theorem band_split (hL : L ≤ H) {c : ℕ} {Z : Obs d 2} {x : ℝ} {X : Obs d n}
    (hB : 0 ≤ B)
    (hnear : ‖gibbs (η.HZ 0 n) β (Xᴴ * R.TcU (bandAt Z x L c n))‖ ≤ freeNorm η β X * D)
    (hfar : ∀ i ∈ lagInterval H, i ∉ lagInterval L →
      ‖gibbs (η.HZ 0 n) β (Xᴴ * R.TcU (padL d 0 n ((c:ℤ)+i).toNat 2 Z))‖ ≤ freeNorm η β X * B) :
    ‖gibbs (η.HZ 0 n) β (Xᴴ * R.TcU (bandAt Z x H c n))‖ ≤
      freeNorm η β X * (D + (2*(H:ℝ)+1)*B) := by
  have hl : lagInterval L ⊆ lagInterval H := by
    intro i hi
    simp only [lagInterval,mem_Icc] at *
    omega
  have hc : (↑(lagInterval H \ lagInterval L).card:ℝ) ≤ 2*(H:ℝ)+1 := by
    have h := card_le_card (sdiff_subset (s := lagInterval H) (t := lagInterval L))
    rw [lag_card] at h
    exact_mod_cast h
  have hx := freeNorm_nonneg η β X
  rw [band_expansion,← sum_sdiff hl,add_comm]
  rw [band_expansion] at hnear
  rw [mul_add]
  refine (norm_add_le ..).trans (add_le_add hnear ((norm_sum_le ..).trans ?_))
  calc
    _ ≤ ∑ _ ∈ lagInterval H \ lagInterval L, freeNorm η β X * B := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
      rw [norm_mul,norm_ph,one_mul]
      exact hfar i ha hb
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_left_comm (freeNorm _ _ _)]
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg hx hB)

end Kpz.ThermalTransport
