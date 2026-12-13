module

public import Quench.Three.Moments.Variance

/-!
# A contraction on thermal squares with one marked site
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Real SpinTorus Spectral Modular FK Spatial.Field
open scoped Classical

variable {f : Colour → ℝ} {n j K : ℕ} {β U r B D t : ℝ}
local notation "A" => meanSpin normalization

namespace Point

def radius (f : Colour → ℝ) (n : ℕ) := (n:ℝ) * √(A f n)
def scale (f : Colour → ℝ) (n : ℕ) := (√(A f n))⁻¹

theorem contracting (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, K ≤ n →
      ∃ j : ℕ, 0 < j ∧ j < n ∧ n ≤ K*j ∧ radius f j ≤ radius f n / 2 := by
  obtain ⟨B,hB,h⟩ := all_scales hf hv (show (29:ℝ)/30 < 1 by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (4*B))
  obtain ⟨hk,h₀⟩ := max_lt_iff.mp hk
  have hk' : 1 < k := by exact_mod_cast hk
  have h₁ : 0 < k := by omega
  refine ⟨2*k,by omega,fun n hn => ?_⟩
  let j := n/k
  have hj : 0 < j := Nat.div_pos (by omega) h₁
  have h₃ : j < n := Nat.div_lt_self (by omega) hk'
  refine ⟨j,hj,h₃,?_,?_⟩
  · rw [mul_comm 2,mul_assoc]
    exact (Nat.lt_mul_div_succ n h₁).le.trans (Nat.mul_le_mul_left k (by unfold j at *;omega))
  have ha := full_positive hf hv j hj
  have hb := full_positive hf hv n (by omega)
  have h₂ : (k:ℝ)*j ≤ n := by exact_mod_cast Nat.mul_div_le n k
  have h₄ : 4*B*j ≤ (n:ℝ) :=
    (mul_le_mul_of_nonneg_right h₀.le (by positivity)).trans h₂
  have h₅ := h j n hj h₃.le
  rw [Real.rpow_one] at h₅
  unfold radius
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,sq_sqrt ha.le,div_pow,mul_pow,
    sq_sqrt hb.le]
  refine (mul_le_mul_of_nonneg_left h₅ (sq_nonneg _)).trans ?_
  calc
    _ = 4*B*j * (n:ℝ) * A f n / 4 := by field_simp
    _ ≤ _ := by rw [sq (n:ℝ)];norm_num; gcongr

def Match (τ : ℝ) (n : ℕ) :=
  0 < τ ∧ (n:ℝ)/2 ≤ velocity ell*(n*τ) ∧ velocity ell*(n*τ) ≤ 2*n ∧
    |velocity ell*(n*τ)-n| ≤ 1

theorem Match.down {τ : ℝ} (h : Match τ n) (hj : 0 < j) (hjn : j ≤ n) :
    Match τ j := by
  have hn := hj.trans_le hjn
  rcases h with ⟨hp,ha,hb,hc⟩
  have hn' : 0 < (n:ℝ) := by positivity
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hjn
  refine ⟨hp,?_,?_,abs_le.mpr ⟨?_,?_⟩⟩ <;> apply le_of_mul_le_mul_left _ hn' <;>
    rcases abs_le.mp hc with ⟨h₀,h₁⟩ <;>
    linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) j)]

def square (f : Colour → ℝ) (τ : ℝ) (n : ℕ) [NeZero n] := Spatial.Field.P (n*τ) (scale f n) n f

def Uniform (U : ℝ) (K : ℕ) := ∀ n j : ℕ, 0 < j → j ≤ n → n ≤ K*j →
    ∀ β, (j:ℝ)/2 ≤ velocity ell*β → velocity ell*β ≤ 2*j → Z₀ Colour β n ≤ U

theorem Uniform.diagonal {τ : ℝ} (h : Uniform U K) (hk : 0 < K)
    (hn : 0 < n) (ht : Match τ n) : Z₀ Colour (n*τ) n ≤ U :=
  h n n hn le_rfl (Nat.le_mul_of_pos_left _ hk) _ ht.2.1 ht.2.2.1

end Point

end Quench.Potts.Three.Magnetic
end
