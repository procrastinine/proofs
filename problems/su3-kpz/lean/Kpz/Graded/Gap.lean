import Kpz.Graded.Channel
import Kpz.ZeroMomentum.Channel

/-!
# The gap of the channel of the graded row

Let `n` be the number of even colours. The matrices `A` on the register which commute with the number of odd particles
and satisfy `Σ_{a,b even} [e_{ab}, [e_{ba}, A]] = 2n A` form a space (`adj`) which the channel `E` preserves. It
contains the charge `Q` of every traceless matrix on the even colours. If `E(A) = ν A` for a nonzero `A` in this
space, then

  `1 - ν = Tr|[Z, A]|²/(2dW Tr|A|²) ≥ n/(dW)`  and  `ν ≥ (u² - (s+1)²/4)/W`

(`channel_gap`, `channel_bottom`). It follows that the rows satisfy `ChannelRow` (`rows`).
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Rows Kpz.CurrentBound Kpz.Setting Kpz.Lax Kpz.ZeroMomentum
open scoped ComplexConjugate

namespace Kpz.Graded

variable {d : ℕ} {odd : Fin d → Prop} [DecidablePred odd] (s : ℕ)

/-! ### The Casimir operator of the even colours -/

/-- The commutator. -/
def br (X A : Matrix (Sec odd s) (Sec odd s) ℂ) : Matrix (Sec odd s) (Sec odd s) ℂ := X * A - A * X

/-- `Σ_{a,b even} [e_{ab}, [e_{ba}, A]]`. -/
def casimir (A : Matrix (Sec odd s) (Sec odd s) ℂ) : Matrix (Sec odd s) (Sec odd s) ℂ :=
  ∑ a with ¬odd a, ∑ b with ¬odd b, br s ((reg odd s).e a b) (br s ((reg odd s).e b a) A)

lemma br_add (X A B : Matrix (Sec odd s) (Sec odd s) ℂ) : br s X (A + B) = br s X A + br s X B := by
  unfold br; noncomm_ring

lemma br_smul (X : Matrix (Sec odd s) (Sec odd s) ℂ) (c : ℂ) (A : Matrix (Sec odd s) (Sec odd s) ℂ) :
    br s X (c • A) = c • br s X A := by
  unfold br; rw [mul_smul_comm, smul_mul_assoc, smul_sub]

/-- The number of even colours. -/
def numEven (odd : Fin d → Prop) [DecidablePred odd] : ℕ := (univ.filter fun a => ¬odd a).card

/-- The matrices commuting with the number of odd particles on which the Casimir operator is `2n`. -/
def adj (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ) : Submodule ℂ (Matrix (Sec odd s) (Sec odd s) ℂ) where
  carrier := {A | Commute (total odd s (oddP odd)) A ∧ casimir s A = (2 * numEven odd : ℂ) • A}
  add_mem' {A B} hA hB := ⟨hA.1.add_right hB.1, by
    rw [smul_add, ← hA.2, ← hB.2]
    simp only [casimir, br_add, sum_add_distrib]⟩
  zero_mem' := ⟨Commute.zero_right _, by simp [casimir, br]⟩
  smul_mem' c A hA := ⟨hA.1.smul_right c, by
    rw [smul_comm, ← hA.2]
    simp only [casimir, br_smul, smul_sum]⟩

lemma mem_adj {A : Matrix (Sec odd s) (Sec odd s) ℂ} :
    A ∈ adj odd s ↔ Commute (total odd s (oddP odd)) A ∧ casimir s A = (2 * numEven odd : ℂ) • A := Iff.rfl

lemma e_eq_total (a b : Fin d) : (reg odd s).e a b = total odd s (Matrix.single a b 1) := by
  unfold total
  rw [sum_eq_single a (fun p _ hp => sum_eq_zero fun r _ => by rw [single_apply_of_row_ne (Ne.symm hp), zero_smul]) (by simp),
    sum_eq_single b (fun r _ hr => by rw [single_apply_of_col_ne _ _ (Ne.symm hr), zero_smul]) (by simp), single_apply_same,
    one_smul]

lemma block_single {a b : Fin d} (h : odd a ↔ odd b) : Block odd (Matrix.single a b 1) := fun x y hxy => by
  by_contra h1
  refine hxy ?_
  rw [single_apply, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact h1 h

lemma total_sum {ι : Type*} (I : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    total odd s (∑ i ∈ I, f i) = ∑ i ∈ I, total odd s (f i) := by
  unfold total
  simp only [Matrix.sum_apply, sum_smul]
  rw [sum_comm' (s := I) (t := fun _ => univ) (t' := univ) (s' := fun _ => I) (by simp)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

lemma total_smul (c : ℂ) (x : Matrix (Fin d) (Fin d) ℂ) : total odd s (c • x) = c • total odd s x := by
  unfold total
  simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sum]

/-- A matrix which only acts on the even colours. -/
def OnEven (odd : Fin d → Prop) (q : Matrix (Fin d) (Fin d) ℂ) : Prop := ∀ a b, q a b ≠ 0 → ¬odd a ∧ ¬odd b

lemma OnEven.block {q : Matrix (Fin d) (Fin d) ℂ} (hq : OnEven odd q) : Block odd q := fun a b h => by
  have := hq a b h; tauto

/-- The Casimir operator on the matrices of the even colours. -/
lemma casimir_matrix {q : Matrix (Fin d) (Fin d) ℂ} (hq : OnEven odd q) (h0 : trace q = 0) :
    ∑ a with ¬odd a, ∑ b with ¬odd b, (single a b (1 : ℂ) * (single b a 1 * q - q * single b a 1) -
      (single b a 1 * q - q * single b a 1) * single a b 1) = (2 * numEven odd : ℂ) • q := by
  have h1 : ∀ a b, single a b (1 : ℂ) * (single b a 1 * q - q * single b a 1) -
      (single b a 1 * q - q * single b a 1) * single a b 1 =
      single a a 1 * q + q * single b b 1 - q b b • single a a (1 : ℂ) - q a a • single b b (1 : ℂ) := fun a b => by
    rw [mul_sub, sub_mul, ← mul_assoc, single_mul_single_same, ← mul_assoc, single_mul_mul_single, single_mul_mul_single,
      mul_assoc q, single_mul_single_same, smul_single, smul_single]
    simp only [mul_one, one_mul, smul_eq_mul]
    abel
  have h2 : (∑ a with ¬odd a, single a a (1 : ℂ)) * q = q := by
    ext x y
    rw [sum_mul, Matrix.sum_apply]
    by_cases h : q x y = 0
    · rw [h]
      refine sum_eq_zero fun a _ => ?_
      by_cases hax : a = x
      · subst hax; rw [single_mul_apply_same, h, mul_zero]
      · rw [single_mul_apply_of_ne _ _ _ _ _ (Ne.symm hax)]
    · rw [sum_eq_single x (fun a _ ha => by rw [single_mul_apply_of_ne _ _ _ _ _ (Ne.symm ha)])
        (fun h' => absurd (mem_filter.2 ⟨mem_univ x, (hq x y h).1⟩) h'), single_mul_apply_same, one_mul]
  have h3 : q * (∑ a with ¬odd a, single a a (1 : ℂ)) = q := by
    ext x y
    rw [mul_sum, Matrix.sum_apply]
    by_cases h : q x y = 0
    · rw [h]
      refine sum_eq_zero fun a _ => ?_
      by_cases hax : a = y
      · subst hax; rw [mul_single_apply_same, h, zero_mul]
      · rw [mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hax)]
    · rw [sum_eq_single y (fun a _ ha => by rw [mul_single_apply_of_ne _ _ _ _ _ (Ne.symm ha)])
        (fun h' => absurd (mem_filter.2 ⟨mem_univ y, (hq x y h).2⟩) h'), mul_single_apply_same, mul_one]
  have h4 : ∑ b with ¬odd b, q b b = 0 := by
    rw [← h0, Matrix.trace, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    rw [diag_apply]
    split_ifs with h
    · by_contra h'
      exact (hq b b (Ne.symm h')).1 h
    · rfl
  simp only [h1, sum_sub_distrib, sum_add_distrib, sum_const, ← sum_smul, ← smul_sum, h4, zero_smul, smul_zero, sub_zero,
    ← sum_mul, ← mul_sum, sum_const_zero]
  rw [h3, h2]
  change numEven odd • q + numEven odd • q = _
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  module

/-- The charge of a traceless matrix on the even colours. -/
lemma total_mem {q : Matrix (Fin d) (Fin d) ℂ} (hq : OnEven odd q) (h0 : trace q = 0) : total odd s q ∈ adj odd s := by
  refine ⟨total_oddP_comm s hq.block, ?_⟩
  rw [← total_smul, ← casimir_matrix hq h0, total_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [total_sum]
  refine sum_congr rfl fun b hb => ?_
  have ha' := (mem_filter.1 ha).2
  have hb' := (mem_filter.1 hb).2
  have h1 : br s ((reg odd s).e b a) (total odd s q) = total odd s (single b a 1 * q - q * single b a 1) := by
    rw [e_eq_total]; exact total_comm s hq.block
  have h2 : Block odd (single b a (1 : ℂ) * q - q * single b a 1) := fun x y h => by
    by_contra h'
    refine h ?_
    rw [Matrix.sub_apply]
    have e1 : (single b a (1 : ℂ) * q) x y = 0 := by
      by_contra h1
      by_cases hx : x = b
      · subst hx
        rw [single_mul_apply_same, one_mul] at h1
        have := hq a y h1; tauto
      · exact h1 (single_mul_apply_of_ne _ _ _ _ _ hx _)
    have e2 : (q * single b a (1 : ℂ)) x y = 0 := by
      by_contra h1
      by_cases hy : y = a
      · subst hy
        rw [mul_single_apply_same, mul_one] at h1
        have := hq x b h1; tauto
      · exact h1 (mul_single_apply_of_ne _ _ _ _ _ hy _)
    rw [e1, e2, sub_zero]
  rw [h1, e_eq_total]
  exact total_comm s h2

variable [NeZero d]

/-- The channel commutes with the commutators with the charges. -/
lemma channel_br {x : Matrix (Fin d) (Fin d) ℂ} (hx : Block odd x) (u : ℝ) (A : Matrix (Sec odd s) (Sec odd s) ℂ) :
    (gate odd s u).channel (br s (total odd s x) A) = br s (total odd s x) ((gate odd s u).channel A) :=
  channel_bracket _ (gate_comm s hx u) A

lemma channel_sum (u : ℝ) {ι : Type*} (I : Finset ι) (f : ι → Matrix (Sec odd s) (Sec odd s) ℂ) :
    (gate odd s u).channel (∑ i ∈ I, f i) = ∑ i ∈ I, (gate odd s u).channel (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty, ← zero_smul ℂ (0 : Matrix (Sec odd s) (Sec odd s) ℂ), Gate.channel_smul, zero_smul, zero_smul]
  | insert i I hi ih => rw [sum_insert hi, sum_insert hi, ← ih]; exact Gate.Phi_add _ _ _ _ _

/-- The channel as a linear map. -/
def channelL (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ) (u : ℝ) :
    Matrix (Sec odd s) (Sec odd s) ℂ →ₗ[ℂ] Matrix (Sec odd s) (Sec odd s) ℂ where
  toFun := (gate odd s u).channel
  map_add' A B := Gate.Phi_add _ _ _ _ _
  map_smul' c A := Gate.channel_smul _ _ _

lemma channel_mem (u : ℝ) {A : Matrix (Sec odd s) (Sec odd s) ℂ} (hA : A ∈ adj odd s) :
    (gate odd s u).channel A ∈ adj odd s := by
  refine ⟨?_, ?_⟩
  · show _ * _ = _ * _
    have h := channel_br s (block_oddP (odd := odd)) u A
    have h1 : br s (total odd s (oddP odd)) A = 0 := sub_eq_zero.2 hA.1.eq
    rw [h1] at h
    have h2 : (gate odd s u).channel 0 = 0 := (channelL odd s u).map_zero
    rw [h2] at h
    exact sub_eq_zero.1 h.symm
  · rw [← Gate.channel_smul, ← hA.2]
    unfold casimir
    rw [channel_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [channel_sum]
    refine sum_congr rfl fun b hb => ?_
    have ha' := (mem_filter.1 ha).2
    have hb' := (mem_filter.1 hb).2
    rw [e_eq_total, e_eq_total, channel_br s (block_single (by tauto)), channel_br s (block_single (by tauto))]

/-! ### Self-adjointness -/

/-- `Tr(B^* τ_V(Z A Z)) = d^{-1} Tr((B^* ⊗ 1) Z (A ⊗ 1) Z)`. -/
lemma trace_sandwich (A B : Matrix (Sec odd s) (Sec odd s) ℂ) :
    trace (B * ptrS (centred odd s * auxHom (Sec odd s) (Fin d) A * centred odd s)) = (d : ℂ)⁻¹ *
      trace (auxHom (Sec odd s) (Fin d) B * (centred odd s * auxHom (Sec odd s) (Fin d) A * centred odd s)) := by
  rw [trace_aux_mul, Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d)), one_mul]

lemma sandwich_symm (A B : Matrix (Sec odd s) (Sec odd s) ℂ) :
    trace (ptrS (centred odd s * auxHom (Sec odd s) (Fin d) A * centred odd s) * B) =
      trace (A * ptrS (centred odd s * auxHom (Sec odd s) (Fin d) B * centred odd s)) := by
  rw [trace_mul_comm, trace_sandwich, trace_sandwich]
  refine congrArg ((d : ℂ)⁻¹ * ·) ?_
  generalize auxHom (Sec odd s) (Fin d) A = a, auxHom (Sec odd s) (Fin d) B = b, centred odd s = z
  rw [show b * (z * a * z) = (b * z) * (a * z) by simp only [mul_assoc], trace_mul_comm]
  simp only [mul_assoc]

/-- The channel is self-adjoint for the trace inner product. -/
lemma channel_symm (u : ℝ) {A B : Matrix (Sec odd s) (Sec odd s) ℂ} (hA : A ∈ adj odd s) (hB : B ∈ adj odd s) :
    trace (((gate odd s u).channel A)ᴴ * B) = trace (Aᴴ * (gate odd s u).channel B) := by
  have h1 : (ptrS (centred odd s * auxHom (Sec odd s) (Fin d) A * centred odd s))ᴴ =
      ptrS (centred odd s * auxHom (Sec odd s) (Fin d) Aᴴ * centred odd s) := by
    rw [ptrS_star, conjTranspose_mul, conjTranspose_mul, centred_star, conjTranspose_auxHom, mul_assoc]
  have h2 : star ((u : ℂ) ^ 2) = (u : ℂ) ^ 2 := by
    rw [star_pow, show star (u : ℂ) = u from Complex.conj_ofReal u]
  have h3 : star (((wt s u)⁻¹ : ℝ) : ℂ) = (((wt s u)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  have h4 := sandwich_symm s Aᴴ B
  rw [← h1] at h4
  rw [channel_eq s hA.1, channel_eq s hB.1]
  exact trace_affine h3 h2 h4

lemma channel_trace (u : ℝ) {A B : Matrix (Sec odd s) (Sec odd s) ℂ} (hA : A ∈ adj odd s) (hB : B ∈ adj odd s) :
    trace ((gate odd s u).channel A * B) = trace (A * (gate odd s u).channel B) := by
  rw [channel_eq s hA.1, channel_eq s hB.1]
  exact trace_affine' _ _ (sandwich_symm s A B)

/-! ### The gap -/

/-- The Casimir operator bounds the commutator with `B` from below. -/
lemma casimir_le {A : Matrix (Sec odd s) (Sec odd s) ℂ} (hA : A ∈ adj odd s) :
    2 * numEven odd * hs A ≤ hs (exchM odd s * auxHom (Sec odd s) (Fin d) A - auxHom (Sec odd s) (Fin d) A * exchM odd s) := by
  have h1 : ∀ a b, hs (ent (exchM odd s * auxHom (Sec odd s) (Fin d) A - auxHom (Sec odd s) (Fin d) A * exchM odd s) b a) =
      hs (br s ((reg odd s).e a b) A) := fun a b => by
    have h : ent (exchM odd s * auxHom (Sec odd s) (Fin d) A - auxHom (Sec odd s) (Fin d) A * exchM odd s) b a =
        sg odd a b • br s ((reg odd s).e a b) A := by
      rw [ent_sub, ent_mul_aux, ent_aux_mul, ent_exchM, br, smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [h, hs_smul]
    have h' : ‖sg odd a b‖ = 1 := by unfold sg; split_ifs <;> simp
    rw [h', one_pow, one_mul]
  have h2 : ∀ a b, (hs (br s ((reg odd s).e b a) A) : ℂ) =
      trace (Aᴴ * br s ((reg odd s).e a b) (br s ((reg odd s).e b a) A)) := fun a b => by
    rw [← trace_star_self]
    exact (trace_bracket _ _ _).trans (by rw [reg_star]; rfl)
  have h3 : ((∑ a with ¬odd a, ∑ b with ¬odd b, hs (br s ((reg odd s).e b a) A) : ℝ) : ℂ) =
      ((2 * numEven odd * hs A : ℝ) : ℂ) := by
    push_cast
    simp only [h2]
    simp only [← trace_sum, ← mul_sum]
    rw [show ∑ a with ¬odd a, ∑ b with ¬odd b, br s ((reg odd s).e a b) (br s ((reg odd s).e b a) A) = casimir s A from rfl,
      hA.2, mul_smul_comm, trace_smul, trace_star_self, smul_eq_mul]
  rw [← Complex.ofReal_inj.1 h3, hs_entries]
  simp only [h1]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => sum_nonneg fun b _ => hs_nonneg _).trans ?_
  exact sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => hs_nonneg _

lemma hs_aux (A : Matrix (Sec odd s) (Sec odd s) ℂ) : hs (auxHom (Sec odd s) (Fin d) A) = d * hs A := by
  have h : ((hs (auxHom (Sec odd s) (Fin d) A) : ℝ) : ℂ) = ((d * hs A : ℝ) : ℂ) := by
    rw [← trace_star_self, conjTranspose_auxHom, ← mul_one (auxHom (Sec odd s) (Fin d) A), ← mul_assoc, ← map_mul,
      trace_aux_mul, Fintype.card_fin]
    push_cast
    rw [← trace_star_self, ← map_one (auxHom (Sec odd s) (Fin d)), ptrS_auxHom, mul_one]
  exact Complex.ofReal_inj.1 h

/-- `(1 - ν) Tr|A|² = Tr|[B, A]|²/(2dW)` for an eigenvector `A`. -/
lemma eigen_eq {u ν : ℝ} {A : Matrix (Sec odd s) (Sec odd s) ℂ} (hA : A ∈ adj odd s)
    (hE : (gate odd s u).channel A = (ν : ℂ) • A) :
    (1 - ν) * hs A = (2 * d * wt s u)⁻¹ *
      hs (exchM odd s * auxHom (Sec odd s) (Fin d) A - auxHom (Sec odd s) (Fin d) A * exchM odd s) ∧
    (ν - (u ^ 2 - ((s : ℝ) + 1) ^ 2 / 4) / wt s u) * hs A = (2 * d * wt s u)⁻¹ *
      hs (centred odd s * auxHom (Sec odd s) (Fin d) A + auxHom (Sec odd s) (Fin d) A * centred odd s) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hW := (wt_pos s u).ne'
  have h2 : centred odd s * centred odd s = (((((s : ℝ) + 1) ^ 2 / 4 : ℝ)) : ℂ) • 1 := by
    rw [centred_sq]; push_cast; rfl
  have h3 := hs_bracket (centred_star odd s) h2 (auxHom (Sec odd s) (Fin d) A)
  have h4 := hs_anti (centred_star odd s) h2 (auxHom (Sec odd s) (Fin d) A)
  have h5 : centred odd s * auxHom (Sec odd s) (Fin d) A - auxHom (Sec odd s) (Fin d) A * centred odd s =
      exchM odd s * auxHom (Sec odd s) (Fin d) A - auxHom (Sec odd s) (Fin d) A * exchM odd s := by
    rw [centred, sub_mul, mul_sub, smul_one_mul, mul_smul_one]; abel
  obtain ⟨T, hT⟩ : ∃ T, T = trace ((auxHom (Sec odd s) (Fin d) A)ᴴ * centred odd s * auxHom (Sec odd s) (Fin d) A *
    centred odd s) := ⟨_, rfl⟩
  have h6 : (ν : ℂ) * hs A = (((wt s u)⁻¹ : ℝ) : ℂ) * ((u : ℂ) ^ 2 * hs A + (d : ℂ)⁻¹ * T) := by
    have h : trace (Aᴴ * (gate odd s u).channel A) = (ν : ℂ) * hs A := by
      rw [hE, mul_smul_comm, trace_smul, trace_star_self, smul_eq_mul]
    rw [← h, channel_eq s hA.1, mul_smul_comm, trace_smul, mul_add, trace_add, mul_smul_comm, trace_smul, trace_star_self,
      trace_sandwich, hT, conjTranspose_auxHom, smul_eq_mul, smul_eq_mul]
    simp only [mul_assoc]
  rw [h5, ← hT, hs_aux] at h3
  rw [← hT, hs_aux] at h4
  have hwt : ((wt s u : ℝ) : ℂ) = (u : ℂ) ^ 2 + ((s : ℂ) + 1) ^ 2 / 4 := by unfold wt; push_cast; ring
  have hW' : ((wt s u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  constructor
  · apply Complex.ofReal_injective
    push_cast at h3 h6 ⊢
    rw [h3, sub_mul, h6]
    field_simp
    rw [hwt]
    ring
  · apply Complex.ofReal_injective
    push_cast at h4 h6 ⊢
    rw [h4, sub_mul, h6]
    field_simp
    ring

/-- **The gap of the channel.** -/
theorem channel_gap {u ν : ℝ} {A : Matrix (Sec odd s) (Sec odd s) ℂ} (hA : A ∈ adj odd s) (h0 : A ≠ 0)
    (hE : (gate odd s u).channel A = (ν : ℂ) • A) : numEven odd / (d * wt s u) ≤ 1 - ν := by
  have h1 := (eigen_eq s hA hE).1
  have h2 := casimir_le s hA
  have h3 := hs_pos h0
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hW := wt_pos s u
  refine le_of_mul_le_mul_right ?_ h3
  rw [h1]
  calc _ = (2 * d * wt s u)⁻¹ * (2 * numEven odd * hs A) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem channel_bottom {u ν : ℝ} {A : Matrix (Sec odd s) (Sec odd s) ℂ} (hA : A ∈ adj odd s) (h0 : A ≠ 0)
    (hE : (gate odd s u).channel A = (ν : ℂ) • A) : (u ^ 2 - ((s : ℝ) + 1) ^ 2 / 4) / wt s u ≤ ν := by
  have h1 := (eigen_eq s hA hE).2
  have h3 := hs_pos h0
  have hW := wt_pos s u
  have h4 : 0 ≤ (ν - (u ^ 2 - ((s : ℝ) + 1) ^ 2 / 4) / wt s u) * hs A := by
    rw [h1]; exact mul_nonneg (by positivity) (hs_nonneg _)
  linarith [nonneg_of_mul_nonneg_left h4 h3]

end Kpz.Graded
