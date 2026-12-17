import Kpz.YangianEnergy.SeamDecay
import Kpz.YangianEnergy.ChangeBasis
import Kpz.ThermalCells.Rotation
import Kpz.ThermalState.Window

/-!
# A uniform thermodynamic limit for bond means on rings

Translate a bond to the centre of the interval and open the ring at
the opposite end. The seam comparison and convergence of the open
Gibbs states then give an exponentially accurate approximation to the
infinite-volume expectation, uniform on bounded sets of interactions.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.Setting

variable {d L n : ℕ} [NeZero L]

theorem link_mean (hL : 4 ≤ L) (h W : Two d) (i j : Fin L) (β : ℝ) :
    gibbs (hamiltonian hL h) β (link hL W i) =
      gibbs (hamiltonian hL h) β (link hL W j) := by
  rw [← gibbs_change (rotate d (j-i)), rotate_hamiltonian, rotate_link, add_sub_cancel]

theorem sum_mean (hL : 4 ≤ L) (h W : Two d) (i : Fin L) (β : ℝ) :
    gibbs (hamiltonian hL h) β (hamiltonian hL W) =
      L * gibbs (hamiltonian hL h) β (link hL W i) := by
  change gibbs (hamiltonian hL h) β (∑ j, link hL W j) = _
  rw [gibbs_sum, sum_congr rfl (fun j _ => link_mean hL h W j i β), sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma ring_norm (hL : 4 ≤ L) (h : Two d) :
    ‖hamiltonian hL h‖ ≤ (L:ℝ) * ‖h‖ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖h‖
    (fun i _ => link_norm hL h i)).trans ?_)
  simp

private lemma half_rate {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1)
    {r : ℕ} (hn : n ≤ 2*r + 4) :
    ρ^r ≤ (ρ^2)⁻¹ * (Real.sqrt ρ)^n := by
  have h := pow_le_pow_of_le_one (Real.sqrt_nonneg ρ)
    (show Real.sqrt ρ < 1 from (Real.sqrt_lt' one_pos).mpr (by simpa using hr)).le hn
  rw [show 2*r+4 = 2*(r+2) by ring, pow_mul, Real.sq_sqrt hp.le, pow_add, mul_comm] at h
  exact (le_inv_mul_iff₀ (by positivity)).mpr h

lemma link_bulk_bound [NeZero d] {K M : ℝ} {h : Two d} (hh : hᴴ = h) (hk : ‖h‖ ≤ K)
    (B : Buffer M) (hM : Seam.factor K 1 ≤ M)
    (W : Two d) (hL : 4 ≤ n+1) (hn : 12 ≤ n+1)
    (i : Fin n) (hi : i.val = (n-1)/2) :
    ‖gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) 1 (link hL W i.castSucc) -
      bulkValue (openBond hh) 1 (toCfg W)‖ ≤
      (B.q * (2 * B.change) * B.rho^(n+1)) * ‖W‖ := by
  have hu := B.change_pos
  have hv := B.qpos
  have hw := B.rho_pos
  have he := window_error (openBond hh) 1 (m := 1) (toCfg W) B ((factor_mono hh hk _).trans hM)
    (l := i.val) (r := n - i.val - 1) (t := (n+1)/64) (by omega) (by omega)
  rw [window_eq _ _ _ (show i.val + 1 + (n-i.val-1) = n by omega), HZ_all] at he
  rw [link_open, place_apply]
  refine (B.unweight (n := n+1) (by positivity) he).trans ?_
  rw [mul_right_comm, mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_left (toCfg_norm W)
    (show 0 ≤ B.q * (2 * B.change) * B.rho^(n+1) by positivity)]

theorem uniform_mean (d : ℕ) [NeZero d] (K : ℝ) (hk : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {h : Two d} (hh : hᴴ = h), ‖h‖ ≤ K → ∀ (W : Two d)
      {L : ℕ} [NeZero L] (hL : 4 ≤ L), 12 ≤ L → ∀ i : Fin L,
        ‖gibbs (hamiltonian hL h) 1 (link hL W i) - bulkValue (openBond hh) 1 (toCfg W)‖ ≤
          C * ρ^L * ‖W‖ := by
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := seam_uniform d K 1 hk
  obtain ⟨B⟩ := buffer_exists (factor_one K 1 hk)
  let σ := max (Real.sqrt ρ) B.rho
  have hb := B.rho_pos
  have hs : 0 < σ := lt_of_lt_of_le hb (le_max_right _ _)
  have hs' : σ < 1 := max_lt (show Real.sqrt ρ < 1 from (Real.sqrt_lt' one_pos).mpr (by simpa using hr)) B.rho_lt
  have hq := B.qpos
  have hu := B.change_pos
  refine ⟨C * (ρ^2)⁻¹ + B.q * (2 * B.change), σ, by positivity, hs, hs', ?_⟩
  intro h hh hK W L hL' hL hn i
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  let r := (n-1)/2
  let j : Fin n := ⟨r,by unfold r; omega⟩
  have hj : j.val = (n-1)/2 := rfl
  have ht := internal_support hL W j.castSucc (Fin.castSucc_ne_last j)
  have hv := he hh hK (β := 1) (by norm_num) (r := r) hL
    (ht.1.weaken (by rw [Fin.val_castSucc]; unfold r; omega)) ht.2
  have hf := link_bulk_bound hh hK B le_rfl W hL hn j hj
  rw [link_mean hL h W i j.castSucc, add_mul, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hv.trans ?_) (hf.trans ?_))
  · rw [mul_assoc C ((ρ^2)⁻¹) (σ^(n+1))]
    have hi : ρ^r ≤ (ρ^2)⁻¹ * σ^(n+1) :=
      (half_rate hp hr (n := n+1) (r := r) (by unfold r; omega)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg ρ) (le_max_left _ _) _)
          (by positivity))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hi hc.le) (link_norm hL _ _)
      (norm_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb.le (le_max_right _ _) _) (by positivity)) (norm_nonneg _)

end Kpz.Yangian.Periodic
