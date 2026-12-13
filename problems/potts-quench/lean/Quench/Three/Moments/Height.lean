module

public import Quench.Three.Moments.Step

/-!
# Transferring the marked trace bound between two lengths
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

variable {τ : ℝ}

def height (U : ℝ) := (U+1)*U*U

theorem height_ge (hu : 1 ≤ U) : U+1 ≤ height U :=
  let h : 0 < U+1 := by linarith
  (le_mul_of_one_le_right h.le hu).trans (le_mul_of_one_le_right
    (mul_nonneg h.le (zero_le_one.trans hu)) hu)

theorem universal [NeZero j] (h : 0 < β)
    (hU : 0 ≤ U) (hu : Z₀ Colour β j ≤ U) (s : ℝ)
    (hZ : Z β s (0:Fin j) f ≤ U+1)
    (hj : j ≤ n) (i : Fin n) :
    Z β s i f ≤ (U+1)*U*Z₀ Colour β n := by
  have hn := NeZero.pos j
  have ha := Z_nonneg h.le s (0:Fin j) f
  have hz := marked_floor (show 0 < 2*j by omega) h.le
  refine ((le_mul_of_one_le_right (Z_nonneg h.le s i f) hz).trans
    (shorten h.le s i (0:Fin j) f hj)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul hZ hu (Kubo.partition_pos _ _ _).le
    (by positivity)) (Kubo.partition_pos _ _ _).le

theorem step [NeZero j] [NeZero n] (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hu : 1 ≤ U) (hk : 0 < K) (hz : Uniform U K) (ht : Match τ n) (s : ℝ)
    (hjn : j < n) (hb : n ≤ K*j) (hc : radius f j ≤ radius f n / 2) :
    ∃ t : ℝ, |t| ≤ |s|/2 ∧
      (square f τ j t ≤ U+1 → square f τ n s ≤ height U ^ (K+1)) := by
  have hj := NeZero.pos j
  have hn := NeZero.pos n
  have ha := full_positive hf hv j hj
  have hx := full_positive hf hv n hn
  have hτ := ht.down hj hjn.le
  have hr : 0 < radius f n := by unfold radius;positivity
  have hr' : 0 < radius f j := by unfold radius;positivity
  let t := s*radius f j/radius f n
  refine ⟨t,?_,?_⟩
  · unfold t
    rw [abs_div,abs_mul,
      abs_of_pos hr,abs_of_pos hr',div_le_iff₀ hr]
    linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg s)]
  intro hZ
  let b := s/radius f n
  have h₀ : 0 < τ := ht.1
  have he : t*scale f j = j*b := by unfold t b scale radius;field_simp
  have he' : s*scale f n = n*b := by unfold b scale radius; field_simp
  rw [square,Spatial.Field.P,he] at hZ
  rw [square,Spatial.Field.P,he']
  have hU : 0 ≤ U := zero_le_one.trans hu
  apply Spatial.Field.extend (show 1 ≤ height U from (by linarith : 1 ≤ U+1).trans
    (height_ge hu)) (0:Fin n) f _ hjn.le hb
  exact (universal (by positivity) hU (hz.diagonal hk hj hτ) _ hZ hjn.le (0:Fin n)).trans
    (mul_le_mul_of_nonneg_left (hz n j hj hjn.le hb _ hτ.2.1 hτ.2.2.1) (by positivity))

end Point

end Quench.Potts.Three.Magnetic
end
