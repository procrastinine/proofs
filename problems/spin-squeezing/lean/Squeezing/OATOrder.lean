module

public import Squeezing.OAT
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-!
# Static transverse order in the fully connected XY magnet

Use the coupled-spin basis of N spin-1/2 sites. Each addition of a spin
branches j into j+1/2 and j−1/2, omitting the latter at j=0. A multiplet
of twice-spin r has magnetic labels k=0,...,r and m=k−r/2.
Thus Q=J_x²+J_y² has eigenvalues j(j+1)−m². The identification of the
coupled-spin basis with the microscopic tensor product is the standard
Clebsch–Gordan decomposition. This file works directly in that basis.
-/

noncomputable section

namespace Squeezing.OATOrder

def children : ℕ → List ℕ
  | 0 => [1]
  | r+1 => [r+2, r]

def rows : ℕ → List ℕ
  | 0 => [0]
  | n+1 => (rows n).flatMap children

private theorem dim_children (r : ℕ) :
    ((children r).map (·+1)).sum = 2*(r+1) := by
  cases r <;> simp [children]; omega

private theorem dim_step (rs : List ℕ) :
    ((rs.flatMap children).map (·+1)).sum = 2*(rs.map (·+1)).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, dim_children, ih]
    omega

theorem dim_rows (N : ℕ) : ((rows N).map (·+1)).sum = 2^N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [rows, dim_step, ih, pow_succ, Nat.mul_comm]

theorem top_row (N : ℕ) : N ∈ rows N := by
  induction N with
  | zero => simp [rows]
  | succ N ih =>
    rw [rows, List.mem_flatMap]
    refine ⟨N, ih, ?_⟩
    cases N <;> simp [children]

/-- Enumerate the magnetic substates with multiplicity, as (2j,k). -/
def levels (N : ℕ) : List (ℕ × ℕ) :=
  (rows N).flatMap (fun r => (List.range (r+1)).map (fun k => (r,k)))

theorem levels_length (N : ℕ) : (levels N).length = 2^N := by
  unfold levels
  rw [← dim_rows]
  induction rows N with
  | nil => rfl
  | cons r rs ih => simp [ih]

def moment (rk : ℕ × ℕ) : ℝ :=
  (rk.1:ℝ)/2*((rk.1:ℝ)/2+1) - ((rk.2:ℝ)-(rk.1:ℝ)/2)^2

theorem large_level (N : ℕ) :
    ∃ rk ∈ levels N, (N:ℝ)^2/4 ≤ moment rk := by
  let k := N/2
  refine ⟨(N,k), ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨N, top_row N, List.mem_map.mpr ⟨k, ?_, rfl⟩⟩
    apply List.mem_range.mpr
    dsimp [k]
    omega
  · have h0 : 2*k ≤ N := by dsimp [k]; omega
    have h1 : N ≤ 2*k+1 := by dsimp [k]; omega
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst N
      norm_num [k, moment]
    · have ha : 0 ≤ (N:ℝ)-2*(k:ℝ) := by
        have : 2*(k:ℝ) ≤ (N:ℝ) := by exact_mod_cast h0
        linarith
      have hb : (N:ℝ) ≤ 2*(k:ℝ)+1 := by exact_mod_cast h1
      have hc : 1 ≤ (N:ℝ) := by exact_mod_cast hN
      dsimp only [moment, Prod.fst, Prod.snd]
      nlinarith [mul_nonneg ha (show 0 ≤ 1-((N:ℝ)-2*(k:ℝ)) by linarith)]

/-- Gibbs mean of a dimensionless statistic q for weights exp(b q). -/
def gibbsMean {ι : Type*} [Fintype ι] (b : ℝ) (q : ι → ℝ) : ℝ :=
  (∑ i, Real.exp (b*q i)*q i) / (∑ i, Real.exp (b*q i))

/-- Finite-spectrum energy-entropy inequality via the tangent to exp. -/
theorem entropy_bound {ι : Type*} [Fintype ι] (b : ℝ) (q : ι → ℝ) (j : ι) :
    b*q j ≤ Real.log (Fintype.card ι) + b*gibbsMean b q := by
  let Z := ∑ i, Real.exp (b*q i)
  let E := gibbsMean b q
  have hj : Real.exp (b*q j) ≤ Z :=
    Finset.single_le_sum (fun i _ => (Real.exp_pos (b*q i)).le) (Finset.mem_univ j)
  have hZ : 0 < Z := (Real.exp_pos _).trans_le hj
  have hmean : Z*E = ∑ i, Real.exp (b*q i)*q i := by
    change Z * ((∑ i, Real.exp (b*q i)*q i)/Z) = _
    field_simp
  have tangent (i : ι) :
      Real.exp (b*q i) * (1+b*(E-q i)) ≤ Real.exp (b*E) := by
    have hh := Real.add_one_le_exp (b*(E-q i))
    have h := mul_le_mul_of_nonneg_left hh (Real.exp_pos (b*q i)).le
    rw [← Real.exp_add, show b*q i + b*(E-q i) = b*E by ring] at h
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => tangent i)
  have hx : (∑ i, Real.exp (b*q i)*(1+b*(E-q i))) = Z := by
    have rewriteTerm (i : ι) : Real.exp (b*q i)*(1+b*(E-q i)) =
        Real.exp (b*q i) + (b*E)*Real.exp (b*q i) - b*(Real.exp (b*q i)*q i) := by ring
    simp_rw [rewriteTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change Z+b*E*Z-b*_ = Z
    rw [← hmean]
    ring
  rw [hx] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨j⟩)
  have hh := Real.log_le_log (Real.exp_pos _) (hj.trans hsum)
  rwa [Real.log_exp, Real.log_mul (ne_of_gt hcard) (Real.exp_ne_zero _), Real.log_exp] at hh

/-- Scaled transverse order parameter whose Gibbs tilt is βχN. -/
def xyOrder (N : ℕ) (a : ℝ) : ℝ :=
  gibbsMean (a*N) (fun i : Fin (levels N).length => moment ((levels N)[i]) / (N:ℝ)^2)

/-- Every N≥1 and βχ≥8 log 2 exhibits squared transverse order ≥1/8. -/
theorem ordered (N : ℕ) (hN : 0 < N) (a : ℝ) (ha : 8*Real.log 2 ≤ a) :
    1/8 ≤ xyOrder N a := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha0 : 0 < a := by linarith
  obtain ⟨rk, hmem, hmoment⟩ := large_level N
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  let j : Fin (levels N).length := ⟨i, hi⟩
  let q := fun i : Fin (levels N).length => moment ((levels N)[i]) / (N:ℝ)^2
  have hj : 1/4 ≤ q j := by
    dsimp [q, j]
    rw [hget]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hh := entropy_bound (a*(N:ℝ)) q j
  have hdim : Real.log (Fintype.card (Fin (levels N).length) : ℝ) =
      (N:ℝ)*Real.log 2 := by
    rw [Fintype.card_fin, levels_length]
    push_cast
    rw [Real.log_pow]
  rw [hdim] at hh
  change a*(N:ℝ)*q j ≤ (N:ℝ)*Real.log 2 + a*(N:ℝ)*xyOrder N a at hh
  have hbest := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ a*(N:ℝ))
  by_contra! h
  have hbad := mul_lt_mul_of_pos_left h (mul_pos ha0 hn)
  nlinarith [mul_le_mul_of_nonneg_left ha hn.le]

theorem row_bound {N r : ℕ} (h : r ∈ rows N) : r ≤ N := by
  induction N generalizing r with
  | zero => simpa [rows] using! h
  | succ n ih =>
    obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp h
    have hk' := ih hk
    cases k with
    | zero => simp [children] at hr; omega
    | succ k => simp [children] at hr; omega

theorem expectation_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w q : ι → ℝ) (M : ℝ) (hw : ∀ i, 0 < w i) (hq : ∀ i, q i ≤ M) :
    (∑ i, w i*q i) / (∑ i, w i) ≤ M := by
  classical
  have hZ : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  apply (div_le_iff₀ hZ).2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa [mul_comm] using! mul_le_mul_of_nonneg_left (hq i) (hw i).le

theorem order_upper (N : ℕ) (hN : 0 < N) (a : ℝ) :
    xyOrder N a ≤ ((N:ℝ)+2)/(4*N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : 0 < (levels N).length := by rw [levels_length]; positivity
  let : Nonempty (Fin (levels N).length) := ⟨⟨0,hn'⟩⟩
  apply expectation_le _ _ _ (fun _ => Real.exp_pos _)
  intro i
  have hmem := List.getElem_mem (l := levels N) i.isLt
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp hmem
  obtain ⟨k, _, hk⟩ := List.mem_map.mp h
  have hrN : (r:ℝ) ≤ (N:ℝ) := by exact_mod_cast row_bound hr
  change moment ((levels N)[i])/(N:ℝ)^2 ≤ _
  change (r,k) = (levels N)[i] at hk
  rw [← hk]
  dsimp only [moment, Prod.fst, Prod.snd]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hmono : (r:ℝ)/2*((r:ℝ)/2+1) ≤ (N:ℝ)/2*((N:ℝ)/2+1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hsq := sq_nonneg ((k:ℝ)-(r:ℝ)/2)
  nlinarith [mul_le_mul_of_nonneg_right hmono hn.le, mul_nonneg hn.le hsq]

def magSq (r : ℕ) (k : Fin (r+1)) : ℝ := ((k.val:ℝ)-(r:ℝ)/2)^2

def rowAxial (r : ℕ) (b : ℝ) : ℝ := -gibbsMean b (fun k => -magSq r k)

/-- The conditional Gibbs law of the axial moment in multiplet j=r/2
    is proportional to exp(−b m²). -/
theorem row_axial_bound (r : ℕ) (b : ℝ) (hb : 0 < b) :
    b*rowAxial r b ≤ Real.log ((r:ℝ)+1)+b/4 := by
  let k : Fin (r+1) := ⟨r/2, by omega⟩
  have h0 : 2*k.val ≤ r := by dsimp [k]; omega
  have h1 : r ≤ 2*k.val+1 := by dsimp [k]; omega
  have ha : 2*(k.val:ℝ) ≤ (r:ℝ) := by exact_mod_cast h0
  have hb' : (r:ℝ) ≤ 2*(k.val:ℝ)+1 := by exact_mod_cast h1
  have hm : magSq r k ≤ 1/4 := by
    dsimp [magSq]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1-((r:ℝ)-2*(k.val:ℝ)) by linarith)]
  have h := entropy_bound b (fun k => -magSq r k) k
  rw [Fintype.card_fin, Nat.cast_add_one] at h
  dsimp [rowAxial]
  linarith [mul_le_mul_of_nonneg_left hm hb.le]

/-- Partition weight of a coupled-spin multiplet, including the j(j+1)
    energy shift. Multiplicity is counted by the row index. -/
def rowWeight (r : ℕ) (b : ℝ) : ℝ :=
  ∑ k : Fin (r+1), Real.exp (b*((r:ℝ)/2*((r:ℝ)/2+1)-magSq r k))

def axialOrder (N : ℕ) (a : ℝ) : ℝ :=
  let b := a/N
  let r := fun i : Fin (rows N).length => (rows N)[i]
  ((∑ i, rowWeight (r i) b * rowAxial (r i) b) / (∑ i, rowWeight (r i) b))/(N:ℝ)^2

/-- At every positive inverse temperature, the axial squared order parameter
    is at most O(log N / N), while transverse squared order can stay positive. -/
theorem axial_bound (N : ℕ) (hN : 0 < N) (a : ℝ) (ha : 0 < a) :
    axialOrder N a ≤ Real.log ((N:ℝ)+1)/(a*N) + 1/(4*(N:ℝ)^2) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let b := a / N
  have hb : 0 < b := div_pos ha hn
  obtain ⟨j, hj, _⟩ := List.mem_iff_getElem.mp (top_row N)
  let : Nonempty (Fin (rows N).length) := ⟨⟨j,hj⟩⟩
  let r := fun i : Fin (rows N).length => (rows N)[i]
  have hw (i : Fin (rows N).length) : 0 < rowWeight (r i) b :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hm (i : Fin (rows N).length) : rowAxial (r i) b ≤ (Real.log ((N:ℝ)+1)+b/4)/b := by
    apply (le_div_iff₀ hb).2
    have h1 := row_axial_bound (r i) b hb
    have hle : (r i : ℝ) ≤ (N:ℝ) := by
      exact_mod_cast row_bound (List.getElem_mem (l := rows N) i.isLt)
    have hlog := Real.log_le_log (by positivity : 0 < (r i:ℝ)+1)
      (show (r i:ℝ)+1 ≤ (N:ℝ)+1 by linarith)
    linarith
  have hmean := expectation_le (fun i => rowWeight (r i) b) (fun i => rowAxial (r i) b) _ hw hm
  dsimp only [axialOrder]
  apply (div_le_div_of_nonneg_right hmean (sq_nonneg (N:ℝ))).trans
  dsimp [b]
  apply le_of_eq
  field_simp

/-! ## Collective-observable equivalence on arbitrary states

The row index includes the multiplicity label from spin addition. Collective
angular momentum acts inside each row, even if the initial state has support
on many rows or has coherences between them.
-/

abbrev StateIndex (N : ℕ) :=
  Σ i : Fin (rows N).length, Fin ((rows N)[i]+1)

def spinLabel {N : ℕ} (i : StateIndex N) : ℕ := (rows N)[i.1]

def blockPreserving {N : ℕ} (A : Matrix (StateIndex N) (StateIndex N) ℂ) : Prop :=
  ∀ i j, i.1 ≠ j.1 → A i j = 0

/-- u J₊ + d J₋ + z J_z written with the standard ladder coefficients. -/
def collective {N : ℕ} (u d z : ℂ) : Matrix (StateIndex N) (StateIndex N) ℂ :=
  fun i j =>
    if i.1=j.1 then
      (if i.2.val=j.2.val+1 then u*(Real.sqrt ((spinLabel j-j.2.val : ℝ)*(j.2.val+1))) else 0) +
      (if j.2.val=i.2.val+1 then d*(Real.sqrt ((j.2.val:ℝ)*(spinLabel j-j.2.val+1))) else 0) +
      (if i.2.val=j.2.val then z*((j.2.val:ℝ)-(spinLabel j:ℝ)/2) else 0)
    else 0

theorem collective_preserves (N : ℕ) (u d z : ℂ) :
    blockPreserving (N := N) (collective u d z) := by
  intro i j hij
  simp [collective, hij]

theorem mul_preserves {N : ℕ} {A B : Matrix (StateIndex N) (StateIndex N) ℂ}
    (hA : blockPreserving A) (hB : blockPreserving B) : blockPreserving (A*B) := by
  intro i j hij
  apply Finset.sum_eq_zero
  intro k _
  change A i k * B k j = 0
  by_cases h : i.1 = k.1
  · rw [hB k j (fun h' => hij (h.trans h')), mul_zero]
  · rw [hA i k h, zero_mul]

def oatEvolution {N : ℕ} (μ : ℝ) (i : StateIndex N) : ℂ :=
  Squeezing.OAT.ketPhase μ (2*(i.2.val:ℝ)-spinLabel i)

def rowPhase {N : ℕ} (μ : ℝ) (i : StateIndex N) : ℂ :=
  Complex.exp (((μ*((spinLabel i:ℝ)/2)*((spinLabel i:ℝ)/2+1):ℝ):ℂ)*Complex.I)

def xyEvolution {N : ℕ} (μ : ℝ) (i : StateIndex N) : ℂ :=
  Complex.exp (((μ*moment (spinLabel i,i.2.val):ℝ):ℂ)*Complex.I)

theorem xy_factor {N : ℕ} (μ : ℝ) (i : StateIndex N) :
    xyEvolution μ i = rowPhase μ i * oatEvolution μ i := by
  dsimp only [xyEvolution, rowPhase, oatEvolution, moment, Prod.fst, Prod.snd]
  convert Squeezing.OAT.xy_phase_factor μ (spinLabel i) i.2.val using 1
  push_cast
  congr 1
  ring

private theorem rowPhase_unit {N : ℕ} (μ : ℝ) (i : StateIndex N) :
    (starRingEnd ℂ) (rowPhase μ i) * rowPhase μ i = 1 := by
  simp only [rowPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

/-- Expectation after a diagonal quench in coupled-spin coordinates. -/
def evolvedMean {N : ℕ} (U ψ : StateIndex N → ℂ)
    (A : Matrix (StateIndex N) (StateIndex N) ℂ) : ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (U i * ψ i) * A i j * (U j * ψ j)

/-- Every row-preserving collective observable has exactly the same expectation
    under the collective XY quench and OAT for every state and every time. -/
theorem xy_eq_oat_mean {N : ℕ} (μ : ℝ) (ψ : StateIndex N → ℂ)
    (A : Matrix (StateIndex N) (StateIndex N) ℂ) (hA : blockPreserving A) :
    evolvedMean (xyEvolution μ) ψ A = evolvedMean (oatEvolution μ) ψ A := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i.1=j.1
  · have hrow : rowPhase μ i = rowPhase μ j := by
      have hs : spinLabel i = spinLabel j :=
        congrArg (fun p : Fin (rows N).length => (rows N)[p]) hij
      dsimp only [rowPhase]
      rw [hs]
    rw [xy_factor, xy_factor, hrow, map_mul, map_mul, map_mul]
    linear_combination ((starRingEnd ℂ) (oatEvolution μ i) * (starRingEnd ℂ) (ψ i) *
      A i j * oatEvolution μ j * ψ j) * rowPhase_unit μ j
  · simp [hA i j hij]

end Squeezing.OATOrder
