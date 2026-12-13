module

public import Squeezing.OATOrder

@[expose] public section


/-! # Matching a finite-temperature Kac XY energy with a pure product input

Write Q = Jx²+Jy², q = ⟨Q⟩/N². For H = -χ Q/N the energy per site equals -χq.
Each bit specifies a pure ±x spin. Rounding its number of positive signs changes
q by at most 1/N. No mixture over input states is used. -/

noncomputable section

namespace Squeezing.ThermalMatch

open Squeezing.OATOrder

private theorem row_le (N : ℕ) {r : ℕ} (hr : r ∈ rows N) : r ≤ N := by
  induction N generalizing r with
  | zero => simpa [rows] using! hr
  | succ n ih =>
    rw [rows, List.mem_flatMap] at hr
    obtain ⟨parent, hp, hchild⟩ := hr
    have h := ih hp
    cases parent with
    | zero => simp [children] at hchild; omega
    | succ p => simp [children] at hchild; omega

private theorem level_upper (N : ℕ) {rk : ℕ × ℕ} (hr : rk ∈ levels N) :
    moment rk ≤ (N:ℝ)^2/4 + N/2 := by
  obtain ⟨r, hrow, hmap⟩ := List.mem_flatMap.mp hr
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmap
  have h : (r:ℝ) ≤ N := by exact_mod_cast row_le N hrow
  have hs : (r:ℝ)^2 ≤ (N:ℝ)^2 := sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) r]) h
  unfold moment
  dsimp only
  nlinarith only [hs, h, sq_nonneg ((k:ℝ)-r/2)]

/-- The spectral upper bound applies at every finite temperature. -/
theorem order_upper (N : ℕ) (hN : 0 < N) (a : ℝ) :
    xyOrder N a ≤ 1/4 + 1/(2*N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hlen : 0 < (levels N).length := by rw [levels_length]; positivity
  let : Nonempty (Fin (levels N).length) := ⟨⟨0, hlen⟩⟩
  let q (i : Fin (levels N).length) : ℝ := moment ((levels N)[i]) / (N:ℝ)^2
  let top : ℝ := 1/4+1/(2*N)
  have hp (i : Fin (levels N).length) : q i ≤ top := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(N:ℝ)^2)).2
    calc
      _ ≤ (N:ℝ)^2/4 + N/2 := level_upper N (List.getElem_mem _)
      _ = top*(N:ℝ)^2 := by unfold top; field_simp
  let w (i : Fin (levels N).length) : ℝ := Real.exp ((a*N)*q i)
  have hw (i) : 0 < w i := Real.exp_pos _
  change (∑ i, w i*q i)/(∑ i, w i) ≤ top
  apply (div_le_iff₀ (Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty)).2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by rw [mul_comm top]; gcongr; exact hp i)

def prefixSigns (N k : ℕ) (i : Fin N) : Bool := decide (i.val < k)

theorem prefix_sign_sum {N k : ℕ} (h : k ≤ N) :
    (∑ i : Fin N, if prefixSigns N k i then (1:ℝ) else -1) = 2*(k:ℝ)-N := by
  let f (i : ℕ) : ℝ := if i < k then 1 else -1
  change (∑ i : Fin N, if decide (i.val<k) = true then (1:ℝ) else -1) = _
  simp only [decide_eq_true_eq]
  change (∑ i : Fin N, f i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  have hn : N = k+(N-k) := by omega
  conv_lhs => rw [hn, Finset.sum_range_add]
  have hfirst : (∑ i ∈ Finset.range k, f i) = (k:ℝ) := by
    calc
      _ = ∑ _i ∈ Finset.range k, (1:ℝ) :=
        Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi))
      _ = _ := by simp
  have hlast : (∑ i ∈ Finset.range (N-k), f (k+i)) = -((N-k:ℕ):ℝ) := by
    simp [f]
  rw [hfirst, hlast, Nat.cast_sub h]
  ring

/-- The ordered pair sum of product-state Pauli correlations. The X pair is
the product of signs; Y pairs contribute one only on the diagonal. -/
def productOrder {N : ℕ} (bit : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N,
    ((if bit i then (1:ℝ) else -1)*(if bit j then (1:ℝ) else -1) +
    (if i=j then 1 else 0))) / (4*(N:ℝ)^2)

theorem product_order_eq {N : ℕ} (hN : 0 < N) (bit : Fin N → Bool) (p : ℝ)
    (hs : (∑ i, if bit i then (1:ℝ) else -1) = p*N) :
    productOrder bit = (p^2+1/N)/4 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  unfold productOrder
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_mul, hs]
  field_simp

/-- For every N≥4, choose actual signs with polarization at least one half
whose order statistic matches a target q in the ordered Gibbs range to 1/N. -/
theorem match_target (N : ℕ) (hN : 4 ≤ N) (q : ℝ)
    (hlo : 1/8 ≤ q) (hhi : q ≤ 1/4+1/(2*N)) :
    ∃ (bit : Fin N → Bool) (p : ℝ), 1/2 ≤ p ∧ p ≤ 1 ∧
      (∑ i, if bit i then (1:ℝ) else -1) = p*N ∧ |productOrder bit - q| ≤ 1/N := by
  have hn4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have hi : 1/(N:ℝ) ≤ 1/4 := (div_le_iff₀ hn).2 (by linarith)
  let cap : ℝ := (1+1/N)/4
  let q0 : ℝ := min q cap
  have hlow : 1/8 ≤ q0 := le_min hlo (by
    dsimp [cap]
    linarith [show 0 ≤ 1/(N:ℝ) by positivity])
  have hcap : q0 ≤ cap := min_le_right _ _
  have hq0 : q0 ≤ q := min_le_left _ _
  have hdiff : q ≤ q0 + 1/N := by
    dsimp [q0]
    rcases le_total q cap with h|h
    · rw [min_eq_left h]; linarith [show 0 ≤ 1/(N:ℝ) by positivity]
    · rw [min_eq_right h]
      have hx : (1:ℝ)/(2*N) = (1/N)/2 := by ring
      unfold cap
      linarith [show 0 ≤ 1/(N:ℝ) by positivity]
  let target : ℝ := Real.sqrt (4*q0-1/N)
  have hrad : 0 ≤ 4*q0-1/N := by linarith
  have hsq : target^2 = 4*q0-1/N := Real.sq_sqrt hrad
  have htlo : 1/2 ≤ target := (Real.le_sqrt (by norm_num) hrad).2 (by linarith)
  have hthi : target ≤ 1 := Real.sqrt_le_one.mpr (by dsimp [cap] at hcap; linarith)
  let x : ℝ := N*(1+target)/2
  let k := ⌈x⌉₊
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hk : k ≤ N := Nat.ceil_le.mpr (by
    dsimp [x]; nlinarith only [mul_le_mul_of_nonneg_left hthi hn.le])
  have hkp : x ≤ (k:ℝ) := Nat.le_ceil x
  have hkm : (k:ℝ) < x+1 := Nat.ceil_lt_add_one hx
  let p : ℝ := (2*k-N)/N
  have hp_eq : p*N = 2*(k:ℝ)-N := div_mul_cancel₀ _ hn.ne'
  have hp1 : p ≤ 1 := by
    apply (div_le_iff₀ hn).2
    have h : (k:ℝ) ≤ N := by exact_mod_cast hk
    linarith
  have hpt : target ≤ p := by
    apply (le_div_iff₀ hn).2
    dsimp [x] at hkp
    nlinarith only [hkp]
  have hpt2 : p-target ≤ 2/N := by
    apply (le_div_iff₀ hn).2
    dsimp [x] at hkm
    nlinarith only [hp_eq, hkm]
  let bit := prefixSigns N k
  have hsign : (∑ i, if bit i then (1:ℝ) else -1) = p*N := (prefix_sign_sum hk).trans hp_eq.symm
  refine ⟨bit, p, htlo.trans hpt, hp1, hsign, ?_⟩
  rw [product_order_eq (by omega) bit p hsign, abs_le]
  have hlo2 : target^2 ≤ p^2 := sq_le_sq' (by linarith) hpt
  have hhi2 : (p-target)*(p+target) ≤ (2/(N:ℝ))*2 :=
    mul_le_mul hpt2 (by linarith) (by linarith) (by positivity)
  have hupper : p^2-target^2 ≤ 4*(1/(N:ℝ)) := by
    calc
      p^2-target^2 = (p-target)*(p+target) := by ring
      _ ≤ (2/(N:ℝ))*2 := hhi2
      _ = 4*(1/(N:ℝ)) := by ring
  constructor <;> linarith only [hsq, hq0, hdiff, hlo2, hupper]

/-- Finite-temperature specialization for H=-χQ/N and a=βχ. -/
theorem thermal_product (N : ℕ) (hN : 4 ≤ N) (a : ℝ) (ha : 8*Real.log 2 ≤ a) :
    ∃ (bit : Fin N → Bool) (p : ℝ), 1/2 ≤ p ∧ p ≤ 1 ∧
      (∑ i, if bit i then (1:ℝ) else -1) = p*N ∧
      |productOrder bit - xyOrder N a| ≤ 1/N :=
  match_target N hN _ (ordered N (by omega) a ha) (order_upper N (by omega) a)

end Squeezing.ThermalMatch
