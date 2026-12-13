import Kpz.Profile.WaveAbel
import Kpz.Profile.WaveProduct

/-!
# The exact product in a momentum fibre

When the rows act measurably on vectors of the chain, their products
also act measurably there. Abel summation gives joint measurability of
the scalar products in momentum and in the entire sample of rows.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


variable {X : Type*} [MeasurableSpace X] {T : X → Hs d →L[ℂ] Hs d}
  {b : X → ℕ} {C N : ℝ}

def prefixOp (T : X → Hs d →L[ℂ] Hs d) : ℕ → (ℕ → X) → Hs d →L[ℂ] Hs d
  | 0, _ => 1
  | j+1, v => T (v j) * prefixOp T j v

theorem prefix_measurable (hm : ∀ Y : Hs d, StronglyMeasurable fun x => T x Y)
    (Y : Hs d) : StronglyMeasurable (fun s : Sample X => prefixOp T s.1 s.2 Y) := by
  change StronglyMeasurable (Function.uncurry (fun j v => prefixOp T j v Y))
  apply stronglyMeasurable_uncurry_of_countable
  intro j
  induction j with
  | zero => exact stronglyMeasurable_const
  | succ j ih => exact measurable_action (A := T) (g := fun v : ℕ → X => v j) hm (measurable_pi_apply j) ih

omit [MeasurableSpace X] in
theorem prefix_fibred (hf : ∀ x k, Fibred k (T x))
    (k : ℝ) (j : ℕ) (v : ℕ → X) : Fibred k (prefixOp T j v) := by
  induction j with
  | zero => exact Fibred.one k
  | succ j ih => exact (hf (v j) k).mul ih

omit [MeasurableSpace X] in
theorem prefix_eq (q : Matrix (Fin d) (Fin d) ℂ)
    (hf : ∀ x k, Fibred k (T x)) (k : ℝ) (j : ℕ) (v : ℕ → X) :
    fibrePrefix q T k j v = fibOp (prefixOp T j v) k (fibK k (ev q)) := by
  induction j with
  | zero => rw [fibrePrefix,prefixOp,fibOp_one]; rfl
  | succ j ih =>
    rw [fibrePrefix,prefixOp,ih,fibOp_mul (hf _ k) (prefix_fibred hf k j v)]
    rfl

def chargeFibre (q : Matrix (Fin d) (Fin d) ℂ) (htr : trace q = 0) : Kf d :=
  ⟨ev q,ev_mem_Kf htr⟩

theorem chargeFibre_eq (htr : trace q = 0) (k : ℝ) :
    fibK k (ev q) = chargeFibre q htr := by
  apply Subtype.ext
  rw [coe_fibK,fib_of_Kf k (ev_mem_Kf htr)]
  rfl

def productAmplitude (q : Matrix (Fin d) (Fin d) ℂ)
    (T : X → Hs d →L[ℂ] Hs d) (k : ℝ) (s : Sample X) : ℝ :=
  (⟪fibK k (ev q),fibrePrefix q T k s.1 s.2⟫_ℂ).re

theorem productAmplitude_measurable (htr : trace q = 0)
    (hm : ∀ Y : Hs d, StronglyMeasurable fun x => T x Y)
    (hf : ∀ x k, Fibred k (T x)) :
    Measurable (Function.uncurry (productAmplitude q T)) := by
  let a := chargeFibre q htr
  have h := fibre_measurable (Y := ℝ × Sample X)
    (B := fun z => prefixOp T z.2.1 z.2.2) a a
    (fun Y => (prefix_measurable hm Y).comp_measurable measurable_snd) measurable_fst
    (fun z => prefix_fibred hf z.1 z.2.1 z.2.2)
  convert h.re using 1
  funext z
  rw [Function.uncurry,productAmplitude,prefix_eq q hf,chargeFibre_eq htr]
  rfl

omit [MeasurableSpace X] in
theorem productAmplitude_bound (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hc : ∀ x, ‖T x‖ ≤ 1)
    (k : ℝ) (s : Sample X) : |productAmplitude q T k s| ≤ 1 := by
  have he : ‖fibK k (ev q)‖ = 1 := by
    rw [← Submodule.norm_coe,coe_fibK,fib_of_Kf k (ev_mem_Kf htr),norm_ev hH h0]
  unfold productAmplitude
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm (𝕜 := ℂ) (fibK k (ev q)) (fibrePrefix q T k s.1 s.2)).trans
  rw [he,one_mul]
  obtain ⟨j,v⟩ := s
  change ‖fibrePrefix q T k j v‖ ≤ 1
  induction j with
  | zero => exact he.le
  | succ j ih =>
    rw [fibrePrefix]
    exact ((fibOp (T (v j)) k).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ((norm_fibOp_le _ _).trans (hc _))).trans ih)

end Kpz.Profile.Cut
