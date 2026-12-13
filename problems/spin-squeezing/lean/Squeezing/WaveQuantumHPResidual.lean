module

public import Squeezing.WaveQuantumHPClosure

@[expose] public section

/-!
# Removing local occupation cutoffs on the input vectors
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

variable {J U : ℝ}

open Filter
open scoped Topology

def window (n : ℕ) := (n:ℝ)+4

theorem window_ge (n : ℕ) : 4 ≤ window n := by unfold window; simp

theorem window_pos (n : ℕ) : 0 < window n := by unfold window; positivity

theorem tail_vanish (M : ℕ) (L : ℝ) (hk : 0 < k) :
    Tendsto (fun n => pairTail M (window n) L k) atTop (𝓝 0) := by
  have hw : Tendsto window atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4)) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => 2*L^2/window n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hw
  have hh := ((((ht.pow k).mul_const (L^2)).const_mul 2).const_mul ((M:ℝ)+3))
  simpa only [pairTail,tailNorm,zero_pow hk.ne',zero_mul,mul_zero] using hh

variable {S : Spins ι (E →L[ℂ] E)} {x y q p : E}

def Moment (e : HilbertBasis (Config ι) ℂ E) (L : ℝ) (m : ℕ) (x : E) :=
  ∀ i, Limited ((create i^m) (coeff e x)) (L^m)

theorem Relative.tendsto (h : Relative M i j c A)
    {D : ℕ → E →L[ℂ] E} (hD : ∀ n, Realizes e (restricted i j (window n) 0 A) (D n))
    (hk : 0 < k) (hx : Moment e L (2*k+2) x) (hq : coeff e q = A (coeff e x)) :
    Tendsto (fun n => D n x) atTop (𝓝 q) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun n => 2*c*pairTail M (window n) L k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tail_vanish M L hk).const_mul (2*c)
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro n
  rw [norm_sub_rev]
  have hn := h.pos
  have hq' := pairTail_nonneg M (window_pos n) L k
  apply norm_of_limited (e:=e) (by positivity)
  have he : coeff e (q-D n x) = coeff e q - coeff e (D n x) := funext fun _ => inner_sub_right _ _ _
  rw [he,hq,hD n]
  exact h.rare (window_ge n) 0 (hx i) (hx j)

variable [CompleteSpace E] [DecidableEq ι]

theorem Relative.onInputs (h : Relative M i j c A) (hd : Dual A A) (ha : Away i j A)
    (hs : Representation M e S) (hk : 0 < k)
    (hx : Moment e L (2*k+2) x) (hy : Moment e L (2*k+2) y)
    (hq : coeff e q = A (coeff e x)) (hp : coeff e p = A (coeff e y)) :
    OnInputs S {i,j} x y q p := by
  choose D hD hDs hDl using fun n => h.truncation hd ha hs (window_pos n) 0
  exact ⟨D,hDs,hDl,h.tendsto hD hk hx hq,h.tendsto hD hk hy hp⟩

theorem raw_onInputs (hs : Representation M e S) (hm : 0 < M) (hR : 0 < R)
    (hk : 0 < k) (hx : Moment e L (2*k+2) x) (hy : Moment e L (2*k+2) y)
    (hq : coeff e q = residual i j R r (raw M i j J U) (coeff e x))
    (hp : coeff e p = residual i j R r (raw M i j J U) (coeff e y)) :
    OnInputs S {i,j} x y q p :=
  ((raw_bound hm i j J U).residual hR r).onInputs
    ((raw_dual hm i j J U).residual i j R r) ((raw_away hm i j J U).residual R r)
    hs hk hx hy hq hp

end HP
end Spin
end Squeezing.WaveQuantum
