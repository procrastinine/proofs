module

public import Monitored.PauliBounds
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A sharp threshold for the sum of the fourth powers of the norm increments

Both bounds are uniform over pure inputs. The result tests the moment
condition used in the diffusion argument, without constructing a diffusion.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology

namespace Monitored.Pauli


def envelope (x : ℝ) := x * Real.exp (7*x)

/-- The three inequalities use x = number of steps / dimension and
b = dimension times the mixing strength. -/
structure Estimates (d x b J : ℝ) : Prop where
  large : 4 ≤ d
  pos : 0 ≤ b
  left : -(envelope x / d) ≤ (1-(d⁻¹)^2)*J
  right : (1-(d⁻¹)^2)*J ≤ (1+17*envelope x)/(1+b)
  residual : x*(x-d⁻¹) ≤ (1+2*b*x)*((1-(d⁻¹)^2)*J + envelope x / d)

theorem Evolution.estimates {d γ : ℝ} {a m : ℕ → ℝ} (H : Evolution d γ a m) (n : ℕ) :
    Estimates d (n/d) (d*γ)
      (∑ j ∈ range n, jump d (a j) (rotate d γ (a j) (m j))) := by
  let S := (∑ j ∈ range n, a j) / d
  let U := (∑ j ∈ range n, rotate d γ (a j) (m j)) / d
  have hd := H.d_pos
  have hg := H.pos
  have h : 0 < d^2-1 := by nlinarith [H.large]
  have hs : 0 ≤ S := div_nonneg
    (sum_nonneg fun j _ => by linarith [(H.bounds j).1]) hd.le
  have hu : 0 ≤ U := div_nonneg (sum_nonneg fun j _ => (H.rot j).1) hd.le
  have ha : S ≤ envelope (n/d) := by
    rw [envelope, ← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (H.norm_sum n) hd.le
  have hr : U ≤ S := div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => (H.rot j).2.1) hd.le
  have he : (1-(d⁻¹)^2)*(∑ j ∈ range n, jump d (a j) (rotate d γ (a j) (m j))) =
      U - S/d := by
    simp only [jump, ← Finset.sum_div, sum_sub_distrib, ← Finset.mul_sum, S, U]
    field_simp
  have hl := div_le_div_of_nonneg_right ha hd.le
  have hsu := div_nonneg hs hd.le
  refine ⟨H.large, mul_nonneg hd.le hg, ?_, ?_, ?_⟩ <;> rw [he]
  · linarith
  · have hpay : d*γ*U ≤ 1 + 16*envelope (n/d) := by
      rw [envelope, ← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc 16]
      convert H.upper n using 1
      all_goals field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_nonneg (mul_nonneg hd.le hg) hsu]
  · have hh : (n/d)*((n:ℝ)/d-d⁻¹) ≤ (1+2*(d*γ)*(n/d))*U := by
      convert div_le_div_of_nonneg_right (H.lower n) hd.le using 1
      · field_simp
      · unfold U
        field_simp
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    [AddCommGroup P] (A : Frame I P) [Nonempty I]

theorem Frame.evolution (hd : 4 ≤ dim I) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (u : Angle) (v : Ket I) (hv : weight v = 1) :
    Evolution (dim I) (z*u.mix) (A.a z u v) (A.m z u v) where
  large := hd
  pos := mul_nonneg hz.1 u.mix_bound.1
  small := by nlinarith [hz.2, u.mix_bound.1, u.mix_bound.2]
  start := by simp [a, run, power, hv]
  initial := A.stat_bound v
  norm := A.run_a (by linarith) z u v
  stat := A.run_m (by linarith) z u v

theorem Frame.estimates (hd : 4 ≤ dim I) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (u : Angle) (v : Ket I) (hv : weight v = 1) (n : ℕ) :
    Estimates (dim I) (n/dim I) (dim I*(z*u.mix)) (A.jumps z u v n) := by
  rw [A.jumps_sum (by linarith)]
  exact (A.evolution hd hz u v hv).estimates n

theorem threshold {d x b J : ℕ → ℝ} {T : ℝ} (hT : 0 < T)
    (hd : Tendsto d atTop atTop) (hx : Tendsto x atTop (𝓝 T))
    (h : ∀ᶠ i in atTop, Estimates (d i) (x i) (b i) (J i)) :
    Tendsto J atTop (𝓝 0) ↔ Tendsto b atTop atTop := by
  have he : Tendsto (fun i => envelope (x i)) atTop (𝓝 (envelope T)) :=
    hx.mul (hx.const_mul 7).rexp
  have herr := he.div_atTop hd
  have hinv := hd.inv_tendsto_atTop
  have hw : Tendsto (fun i => 1-((d i)⁻¹)^2) atTop (𝓝 1) := by
    simpa using (hinv.pow 2).const_sub 1
  constructor
  · intro hj
    refine tendsto_atTop.mpr fun M => ?_
    have hleft := hx.mul (hx.sub hinv)
    have hright := ((hx.const_mul (2*M)).const_add 1).mul ((hw.mul hj).add herr)
    filter_upwards [h, hx.eventually (lt_mem_nhds hT), hright.eventually_lt hleft
      (by simpa using mul_pos hT hT)] with i hi hxi hlt
    by_contra! hm
    simp only [Pi.inv_apply] at hlt
    exact not_lt_of_ge (hi.residual.trans (mul_le_mul_of_nonneg_right
      (by nlinarith : 1+2*b i*x i ≤ 1+2*M*x i)
      (by linarith [hi.left]))) hlt
  · intro hb
    have hu := ((he.const_mul 17).const_add 1).div_atTop
      (tendsto_atTop_mono (g := fun i => 1+b i) (fun i => by linarith) hb)
    have hs : Tendsto (fun i => (1-((d i)⁻¹)^2)*J i) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using herr.neg) hu
        (h.mono fun _ hi => hi.left) (h.mono fun _ hi => hi.right)
    have ht := hs.div hw (by norm_num)
    rw [zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [hw.eventually_ne one_ne_zero] with i hi
    exact mul_div_cancel_left₀ _ hi

/-- The input vector, angle and insertion probability can all vary with dimension. -/
theorem System.jumps_iff (S : ℕ → System) (z : ℕ → ℝ) (u : ℕ → Angle)
    (v : ∀ i, Ket (S i).H) (n : ℕ → ℕ) {T : ℝ} (hT : 0 < T)
    (hd : Tendsto (fun i => dim (S i).H) atTop atTop)
    (hx : Tendsto (fun i => (n i : ℝ) / dim (S i).H) atTop (𝓝 T))
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i, weight (v i) = 1) :
    Tendsto (fun i => (S i).operators.jumps (z i) (u i) (v i) (n i)) atTop (𝓝 0) ↔
    Tendsto (fun i => dim (S i).H * (z i * (u i).mix)) atTop atTop := by
  apply threshold hT hd hx
  filter_upwards [hd.eventually (eventually_ge_atTop 4)] with i hi
  have : Nonempty (S i).H := Fintype.card_pos_iff.mp
    (by exact_mod_cast (show (0:ℝ) < (Fintype.card (S i).H : ℝ) by linarith))
  exact (S i).operators.estimates hi (hz i) (u i) (v i) (hv i) (n i)

def halfAngle (θ : ℝ) : Angle where
  a := Real.cos (θ/2)
  b := Real.sin (θ/2)
  unit := by rw [add_comm, Real.sin_sq_add_cos_sq]

theorem halfAngle_mix (θ : ℝ) :
    (halfAngle θ).mix = Real.sin (2*θ)^2 / 4 := by
  have hc := Real.cos_two_mul' (θ/2)
  have hs := Real.sin_two_mul (θ/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc hs
  rw [Real.sin_two_mul, hc, hs]
  simp only [Angle.mix, Angle.c, Angle.t, halfAngle]
  ring

/-- At index i the circuit has i + 1 qubits and measures a fresh
nonidentity Pauli at each step. -/
theorem qubit_threshold (p θ : ℕ → ℝ) (n : ℕ → ℕ)
    (v : ∀ i, Ket (qubits i).H) {T : ℝ} (hT : 0 < T)
    (hx : Tendsto (fun i => (n i : ℝ) / 2^(i+1)) atTop (𝓝 T))
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i, weight (v i) = 1) :
    Tendsto (fun i => (qubits i).operators.jumps (p i) (halfAngle (θ i)) (v i) (n i))
      atTop (𝓝 0) ↔
    Tendsto (fun i => 2^(i+1) * p i * Real.sin (2*θ i)^2) atTop atTop := by
  have hd : Tendsto (fun i => dim (qubits i).H) atTop atTop := by
    simp only [dim, qubits_dimension, Nat.cast_pow, Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  rw [System.jumps_iff qubits p (fun i => halfAngle (θ i)) v n hT hd
    (by simpa only [dim, qubits_dimension, Nat.cast_pow, Nat.cast_ofNat] using hx) hp hv]
  simp only [dim, qubits_dimension, Nat.cast_pow, Nat.cast_ofNat, halfAngle_mix]
  constructor
  · intro h
    refine (h.atTop_mul_const (by norm_num : (0:ℝ) < 4)).congr' ?_
    exact Eventually.of_forall fun i => by ring
  · intro h
    refine (h.atTop_div_const (by norm_num : (0:ℝ) < 4)).congr' ?_
    exact Eventually.of_forall fun i => by ring

end Monitored.Pauli
