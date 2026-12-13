module

public import Mbl.Counting.QuasimodeRound

/-!
# Constructing a basis of quasimodes by rounding

Keep the entries of the measured charge projections between energy
levels in the same bin with the same total charge. If most of the
squared matrix entries survive this restriction, blockwise rounding
gives a basis of quasimodes in which most of the charge probability
is in one bin per vector.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Probability.Packet
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I J B : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H Q U V : Matrix K K ℂ} {E F c : K → ℝ}
    {η r : ℝ}

private lemma rotated_measurement (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) : Measurement (fun j => coords U (P j)) := by
  refine Measurement.of_finite (fun j => (hp.positive j).conjTranspose_mul_mul_same U) ?_
  simp only [coords, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_projections hp,
    mul_one, (Unitary.mem_iff.mp hU).1]

omit [DecidableEq K] in
private lemma change_basis (U V A : Matrix K K ℂ) :
    coords (U * V) A = coords V (coords U A) := by
  simp only [coords, star_mul, mul_assoc]

/-- Mixing levels inside common energy and total-charge bins preserves
definite charge and gives the spectral residual bound relative to the
chosen center F of each bin. -/
theorem basis_of_blocks {k : K → J} (hU : U ∈ unitary (Matrix K K ℂ))
    (he : coords U H = realDiag E) (hc : coords U Q = realDiag c)
    (hV : V ∈ unitary (Matrix K K ℂ)) (hp : Preserves k V)
    (hη : 0 ≤ η) (hd : ∀ i j, k i = k j → |E i-F j| ≤ η)
    (hq : ∀ i j, k i = k j → c i = c j) :
    QuasimodeBasis H Q (U * V) η := by
  refine ⟨(unitary _).mul_mem hU hV, ⟨c,?_⟩, ⟨F,fun i => ?_⟩⟩
  · have h : realDiag c * V = V * realDiag c := by
      ext i j
      rw [realDiag, diagonal_mul, mul_diagonal]
      by_cases hij : k i = k j
      · rw [hq i j hij, mul_comm]
      · rw [hp i j hij, mul_zero, zero_mul]
    rw [change_basis, hc, coords, mul_assoc, h, ← mul_assoc,
      (Unitary.mem_iff.mp hV).1, one_mul]
  · have hh : H * U = U * realDiag E := by
      rw [← he, coords, ← mul_assoc U, ← mul_assoc U, (Unitary.mem_iff.mp hU).2, one_mul]
    let y := V.col i
    have hy : (U * V).col i = U *ᵥ y := rfl
    have h1 : H *ᵥ (U * V).col i - (F i : ℂ) • (U * V).col i =
        U *ᵥ (realDiag E *ᵥ y - (F i : ℂ) • y) := by
      rw [hy, mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hh]
    have hn : size ((η : ℂ) • y) = η := by
      rw [size_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη,
        show size y = 1 from size_unit (col_unit hV i), mul_one]
    rw [h1, size_unitary hU]
    refine le_trans ?_ hn.le
    apply size_mono
    intro j
    rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, realDiag, mulVec_diagonal, smul_eq_mul,
      smul_eq_mul, ← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hη]
    by_cases hij : k j = k i
    · exact mul_le_mul_of_nonneg_right (hd j i hij) (norm_nonneg _)
    · rw [show y j = 0 from hp _ _ hij, norm_zero, mul_zero, mul_zero]

variable [DecidableEq B]

/-- Each bin lies inside some closed interval of the same width. -/
theorem grouped_le_intervalPeak (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (q : I → B)
    (hd : ∀ i j, q i = q j → |m i - m j| ≤ r) (i : K) (b : B) :
    sectorProb (grouped P q) U i b ≤ intervalPeak P m U i r := by
  rw [grouped_prob]
  let S := univ.filter fun j => q j = b
  by_cases hs : S.Nonempty
  · obtain ⟨j,hj,hl⟩ := exists_min_image S m hs
    refine le_trans ?_ (intervalProb_le_peak hp hU m i r (m j))
    refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) (fun _ _ _ =>
      sectorProb_nonneg hp U i _)
    have hh := hd a j ((mem_filter.mp ha).2.trans (mem_filter.mp hj).2.symm)
    exact mem_filter.mpr ⟨mem_univ _, hl a ha, by linarith [(abs_le.mp hh).2]⟩
  · rw [show univ.filter (fun j => q j = b) = ∅ from not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact (sum_nonneg fun _ _ => sectorProb_nonneg hp U i _).trans
      (intervalProb_le_peak hp hU m i r 0)

variable [Fintype B] [Fintype J] [DecidableEq J] [Nonempty K]

/-- Squaring the retained weight after averaging over all blocks gives
a lower bound for the optimal basis, even far from unit retention. -/
theorem quasimode_selection_sq (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ))
    (he : coords U H = realDiag E) (hc : coords U Q = realDiag c)
    (hη : 0 ≤ η) (q : I → B) (k : K → J)
    (hd : ∀ i j, q i = q j → |m i - m j| ≤ r)
    (hk : ∀ i j, k i = k j → |E i-F j| ≤ η)
    (hq : ∀ i j, k i = k j → c i = c j) :
    keptMass (fun b => coords U (grouped P q b)) k ^ 2 ≤ bestInterval P m H Q η r := by
  let A (b : B) := coords U (grouped P q b)
  obtain ⟨V,f,hV,hy,hl⟩ := round_blocks_sqrt (rotated_measurement (grouped_projective hp q) hU) k
  have hv := basis_of_blocks hU he hc hV hy hη hk hq
  have hcol (i : K) : (coords V (A (f i)) i i).re ≤ intervalPeak P m (U * V) i r := by
    simpa only [sectorProb, Mbl.LateTime.expectation, change_basis] using
      grouped_le_intervalPeak hp m hv.1 q hd i (f i)
  let x (i : K) := Real.sqrt (coords V (A (f i)) i i).re
  have hx (i : K) : x i ^ 2 ≤ intervalPeak P m (U * V) i r := by
    have hn : 0 ≤ (coords V (A (f i)) i i).re :=
      sectorProb_nonneg (grouped_projective hp q) (U * V) i (f i) |>.trans_eq
        (congrArg Complex.re (congrArg (fun X => X i i) (change_basis U V (grouped P q (f i)))))
    exact (Real.sq_sqrt hn).trans_le (hcol i)
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1:ℝ)) x
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  have hn : 0 ≤ ∑ i, kept A k i := by
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have hb := (pow_le_pow_left₀ hn hl 2).trans (hs.trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hx i) (by positivity)))
  refine le_trans ?_ (mean_le_best hp hv m r)
  rw [keptMass, meanInterval, div_pow, sq (Fintype.card K : ℝ),
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (Fintype.card K : ℝ))).trans_eq
    (by ring)

/-- In particular the loss is at most twice the missing weight. -/
theorem quasimode_selection (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ))
    (he : coords U H = realDiag E) (hc : coords U Q = realDiag c)
    (hη : 0 ≤ η) (q : I → B) (k : K → J)
    (hd : ∀ i j, q i = q j → |m i - m j| ≤ r)
    (hk : ∀ i j, k i = k j → |E i-F j| ≤ η)
    (hq : ∀ i j, k i = k j → c i = c j) :
    1 - bestInterval P m H Q η r ≤
      2 * (1 - keptMass (fun b => coords U (grouped P q b)) k) := by
  have h := quasimode_selection_sq hp m hU he hc hη q k hd hk hq
  linarith [sq_nonneg (1 - keptMass (fun b => coords U (grouped P q b)) k)]

end Mbl.Counting
