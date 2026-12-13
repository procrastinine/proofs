module

public import Quench.Potts.Columns.ArcPatch

/-!
# The thermodynamic limit of local imaginary-time observations
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Arcs

open Heat Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n m p l k : ℕ} {a b c β : ℝ}
local notation "X" => (Fin n → C)

variable [Nonempty C] {s : ℝ}

def blockMean (a b c s : ℝ) (u g : Fin n → C → ℝ) :=
  traceBlock a b c s u g / ring C 2 (a+(b+c)) n

def localMean (a b c s : ℝ) (u g : Fin p → C → ℝ) (v h : Fin k → C → ℝ)
    (l : ℕ) := blockMean a b c s (pad (fun _ => 1) u v l) (pad (fun _ => 0) g h l)

theorem pair_limit (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (s : ℝ)
    (u g : Fin p → C → ℝ) (v h : Fin k → C → ℝ) (hl : 0 < l) :
    Tendsto (fun i : ℕ => wordPair (bridge (i+1) a b c)
      (readings (i+1) s (Fin.append v u) (Fin.append h g)) l)
      atTop (𝓝 (localMean a b c s u g v h l)) := by
  let : NeZero (p + (l+k)) := ⟨by omega⟩
  have he := (block_limit ha hb hc s (pad (fun _ => 1) u v l)
    (pad (fun _ => 0) g h l)).div (bridge_limit ha hb hc (show 0 < p+(l+k) by omega))
    (ring_pos C _ _ _).ne'
  refine he.congr fun i => ?_
  simp only [Pi.div_apply]
  rw [reading_shift,wordPair,show p+(l+k) = k+p+l by omega]

theorem ratio_converges (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hl : 0 < l) :
    Tendsto (fun i : ℕ => traceRatio (bridge (C := C) (i+1) a b c) l)
      atTop (𝓝 (ratio C 2 (a+(b+c)) l)) :=
  (((bridge_limit ha hb hc hl).pow 2).div (bridge_limit ha hb hc (by omega : 0 < 2*l))
    (ring_pos C _ _ _).ne').sub_const 1

theorem comparison (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (s : ℝ)
    (u g : Fin p → C → ℝ) (v h : Fin k → C → ℝ) :
    ∃ D : ℝ, ∀ l m : ℕ, 0 < l → 0 < m →
      |localMean a b c s u g v h l - localMean a b c s u g v h m| ≤
        2 * ratio C 2 (a+(b+c)) l * D + 2 * ratio C 2 (a+(b+c)) m * D := by
  obtain ⟨F,hF,h₁⟩ := reading_bound (Fin.append h g) (Fin.append v u) s
  refine ⟨F^(k+p),fun l m hl hm => ?_⟩
  have h₂ := pair_limit ha hb hc s u g v h hl
  have h₃ := pair_limit ha hb hc s u g v h hm
  have h₄ := ratio_converges C ha hb hc hl
  have h₅ := ratio_converges C ha hb hc hm
  refine le_of_tendsto_of_tendsto' (h₂.sub h₃).abs
    (((h₄.const_mul _).mul_const _).add ((h₅.const_mul _).mul_const _)) (fun i => ?_)
  obtain ⟨P⟩ := peak (C := C) (weights_nonneg (i+1) ha hb hc)
  refine (abs_sub_le _ (P.wordMain _) _).trans (add_le_add (P.word_error l hF (h₁ _)) ?_)
  rw [abs_sub_comm]
  exact P.word_error m hF (h₁ _)

theorem local_cauchy (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (s : ℝ)
    (u g : Fin p → C → ℝ) (v h : Fin k → C → ℝ) :
    CauchySeq (localMean a b c s u g v h) := by
  obtain ⟨D,hD⟩ := comparison ha hb hc s u g v h
  have he := (((ratio_tendsto C (add_nonneg ha (add_nonneg hb hc)) 2).const_mul 2).mul_const D)
  rw [mul_zero,zero_mul] at he
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (he.eventually_lt_const (half_pos hε)))
  refine ⟨N, fun l hl m hm => ?_⟩
  rw [Real.dist_eq]
  exact (hD l m (hN l hl).1 (hN m hm).1).trans_lt
    ((add_lt_add (hN l hl).2 (hN m hm).2).trans_eq (add_halves ε))

end Quench.Potts.Spatial.Arcs
end
