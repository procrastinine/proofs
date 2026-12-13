module

public import Quench.Network.Rate
public import Quench.Network.EndMean
public import Quench.FK.Magnetization

/-!
# A neutral end correlation pays an extra factor in every slab
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Slab

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} {n L K m r : ℕ} {d : ℝ}

variable {P : Network J E} [Fintype J] [Fintype E] [Fintype C] [AddCommGroup C]
    [DecidableEq C] [DecidableEq J] {σ : C → ℝ} {A D : ℝ}
    {f g : (J → C) → ℝ}

theorem discrete (hc : P.Connected) (hq : 2 ≤ q C) (hd : 0 < d) (hk : 0 < K) (hm : 0 < m)
    (hσ : ∑ a, σ a = 0) (hi : ∀ a b, f (fun i => a i + b) = f a)
    (ha : 0 ≤ A) (hb : 0 ≤ D) (hf : ∀ a, |f a| ≤ A) (hg : ∀ a, |g a| ≤ D) :
    spinVariance σ * |cov (P.kernel C d ^ (m*K)) f g| ≤
      (2 + 2 * (Fintype.card J : ℝ) * Fintype.card J) * A * D * (1-mass P C d K)^m *
        mean (P.kernel C d ^ (m*K)) (magnetization σ) (magnetization σ) := by
  let n := m*K
  let Q := model P C hd n
  have hn := Nat.mul_pos hm hk
  have hl (i) (h : i ∈ range m) : i*K+K ≤ m*K := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right K (mem_range.mp h)
  have h := Slices.strict_block (T := univ) (end_across (m := m) P C hd hk) rfl hq hi ha hb hf hg
    (fun i => slab n (i*K) K) (fun i => good P n (i*K) K) (range m)
    (fun i _ => subset_univ _) (fun _ _ _ _ => slabs_disjoint) (fun _ _ => good_le _ _ _ _)
    (fun i h ω hw hn => ⟨_,mem_image_of_mem _ h,wires hc hn hw C hd⟩)
    (δ := mass P C d K) (fun i h => (slab_mass P C hd (hl i h)).ge)
  rw [card_range,covariance P hd hn] at h
  have he := Q.magnetization_pair ⊥ univ (left n) (right n) rfl hσ
  rw [show Q = model P C hd (m*K) from rfl,spin P hd hn] at he
  rw [he,mul_left_comm _ (spinVariance σ)]
  exact mul_le_mul_of_nonneg_left h
    (div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _))

end Quench.FK.Network.Slab
end
