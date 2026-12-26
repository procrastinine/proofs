import Kpz.Graded.Gap

/-!
# The size of the charge of the register

Let `n ≥ 2` be the number of even colours and `M` the number of even particles. Cyclicity of the trace and the
commutation relations determine the traces of products of two operators `e_{ab}` with even colours:

  `Tr(e_{ab} e_{ce}) = D δ_{bc} δ_{ae} + β δ_{ab} δ_{ce}`,  `n(n+1) D = Tr(M² + nM)`.

For a Hermitian traceless `q` on the even colours it follows that `Tr(Q²) = D Tr(q²)` (`total_size`). At most `d`
particles are odd, so `D` lies between `(s-d)²/(n(n+1))` and `(s² + ns)/(n(n+1))` times the dimension of the register.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Rows Kpz.CurrentBound Kpz.Setting

namespace Kpz.Graded

variable {d : ℕ} {odd : Fin d → Prop} [DecidablePred odd] (s : ℕ)

lemma sg_even {a : Fin d} (ha : ¬odd a) (b : Fin d) : sg odd a b = 1 := by unfold sg; simp [ha]

lemma e_comm_even {a b x y : Fin d} (ha : ¬odd a) (hb : ¬odd b) :
    (reg odd s).e a b * (reg odd s).e x y = (reg odd s).e x y * (reg odd s).e a b -
      (if y = a then (reg odd s).e x b else 0) + if b = x then (reg odd s).e a y else 0 := by
  rw [(reg odd s).e_comm, sg_even ha, sg_even ha, sg_even hb, sg_even hb]
  norm_num

/-- `e_{ab} e_{ba} = N_a + N_a N_b` for different even colours. -/
lemma e_mul_flip {a b : Fin d} (ha : ¬odd a) (hb : ¬odd b) (hab : a ≠ b) :
    (reg odd s).e a b * (reg odd s).e b a = (reg odd s).e a a + (reg odd s).e a a * (reg odd s).e b b := by
  have h : (osc odd).e a b * (osc odd).e b a = (osc odd).e a a + (osc odd).e a a * (osc odd).e b b := by
    rw [(osc odd).e_mul a b b a, (osc odd).e_mul a a b b, ite_eq_left rfl, ite_eq_right hab, sg_even hb, sg_even ha, zero_add,
      (osc odd).c_c b a, sg_even hb]
    simp only [one_smul]
  have h1 := congrArg (mat odd s) h
  rwa [mat_mul _ (shift_e odd b a s), mat_add, mat_mul _ (shift_e odd b b s)] at h1

/-- `Tr(N_a N_b)`. -/
def pairTr (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ) (a b : Fin d) : ℂ :=
  trace ((reg odd s).e a a * (reg odd s).e b b)

lemma pairTr_comm (a b : Fin d) : pairTr odd s a b = pairTr odd s b a := trace_mul_comm _ _

/-- The traces of the occupation numbers agree. -/
lemma trace_num {a b : Fin d} (ha : ¬odd a) (hb : ¬odd b) :
    trace ((reg odd s).e a a) = trace ((reg odd s).e b b) := by
  have h := congrArg trace (e_comm_even s (x := b) (y := a) ha hb)
  rw [ite_eq_left rfl, ite_eq_left rfl, trace_add, trace_sub, trace_mul_comm] at h
  linear_combination -h

/-- `Tr(N_a N_b) = Tr(N_a N_c)` for `b, c ≠ a`. -/
lemma pairTr_eq {a b c : Fin d} (ha : ¬odd a) (hb : ¬odd b) (hc : ¬odd c) (hab : a ≠ b) (hac : a ≠ c) :
    pairTr odd s a b = pairTr odd s a c := by
  have h1 := congrArg (fun X => trace ((reg odd s).e a a * X)) (e_comm_even s (x := c) (y := b) hb hc)
  simp only [ite_true] at h1
  have h2 : (reg odd s).e a a * (reg odd s).e c b = (reg odd s).e c b * (reg odd s).e a a := by
    rw [e_comm_even s ha ha, ite_eq_right (Ne.symm hab), ite_eq_right hac, sub_zero, add_zero]
  have h3 : trace ((reg odd s).e a a * ((reg odd s).e c b * (reg odd s).e b c)) =
      trace ((reg odd s).e a a * ((reg odd s).e b c * (reg odd s).e c b)) := by
    rw [← mul_assoc, h2, mul_assoc, trace_mul_comm, mul_assoc]
  rw [mul_add, mul_sub, trace_add, trace_sub, h3] at h1
  unfold pairTr
  linear_combination -h1

/-- `Tr N_a² = Tr N_a + 2 Tr(N_a N_b)`. -/
lemma pairTr_self {a b : Fin d} (ha : ¬odd a) (hb : ¬odd b) (hab : a ≠ b) :
    pairTr odd s a a = trace ((reg odd s).e a a) + 2 * pairTr odd s a b := by
  have h1 := congrArg (fun X => trace ((reg odd s).e a a * X)) (e_comm_even s (x := b) (y := a) ha hb)
  simp only [ite_true] at h1
  have h2 : (reg odd s).e a a * (reg odd s).e a b = (reg odd s).e a b * (reg odd s).e a a + (reg odd s).e a b := by
    rw [e_comm_even s ha ha, ite_eq_right (Ne.symm hab), ite_eq_left rfl, sub_zero]
  have h3 : trace ((reg odd s).e a a * ((reg odd s).e a b * (reg odd s).e b a)) =
      trace ((reg odd s).e a a * ((reg odd s).e b a * (reg odd s).e a b)) +
        (trace ((reg odd s).e a a) + pairTr odd s a b) := by
    rw [← mul_assoc, h2, add_mul, trace_add, e_mul_flip s ha hb hab, trace_add, mul_assoc, trace_mul_comm, mul_assoc]
    rfl
  rw [mul_add, mul_sub, trace_add, trace_sub, h3] at h1
  unfold pairTr at h1 ⊢
  linear_combination -h1

/-- The trace of a product vanishes unless the numbers of all colours are conserved. -/
lemma trace_pair_zero {a b c e : Fin d} (ha : ¬odd a) (hb : ¬odd b) (hc : ¬odd c) (he : ¬odd e)
    (h1 : ¬(b = c ∧ a = e)) (h2 : ¬(a = b ∧ c = e)) : trace ((reg odd s).e a b * (reg odd s).e c e) = 0 := by
  have h : ∀ x, ¬odd x → ((if x = a then (1 : ℂ) else 0) - (if x = b then 1 else 0) + (if x = c then 1 else 0) -
      (if x = e then 1 else 0)) * trace ((reg odd s).e a b * (reg odd s).e c e) = 0 := fun x hx => by
    have e1 : ∀ p r, (reg odd s).e x x * (reg odd s).e p r = (reg odd s).e p r * (reg odd s).e x x +
        ((if x = p then (1 : ℂ) else 0) - (if x = r then 1 else 0)) • (reg odd s).e p r := fun p r => by
      rw [e_comm_even s hx hx]
      by_cases g1 : x = p <;> by_cases g2 : x = r
      · subst g1; subst g2; simp
      · subst g1; simp [g2, Ne.symm g2]
      · subst g2; simp [g1, sub_eq_add_neg]
      · simp [g1, g2, Ne.symm g2]
    have e2 : trace ((reg odd s).e x x * ((reg odd s).e a b * (reg odd s).e c e)) =
        trace ((reg odd s).e a b * (reg odd s).e c e * (reg odd s).e x x) := trace_mul_comm _ _
    rw [← mul_assoc, e1, add_mul, mul_assoc, e1, mul_add, trace_add, trace_add, ← mul_assoc, smul_mul_assoc, mul_smul_comm,
      trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at e2
    linear_combination e2
  by_contra h0
  have g : ∀ x, ¬odd x → ((if x = a then (1 : ℂ) else 0) - (if x = b then 1 else 0) + (if x = c then 1 else 0) -
      (if x = e then 1 else 0)) = 0 := fun x hx => (mul_eq_zero.1 (h x hx)).resolve_right h0
  by_cases hab : a = b
  · subst hab
    have g1 := g c hc
    by_cases hce : c = e
    · exact h2 ⟨rfl, hce⟩
    · simp [hce] at g1
  · have g1 := g a ha
    have g2 := g b hb
    rw [ite_eq_right hab, ite_eq_left rfl] at g1
    rw [ite_eq_right (Ne.symm hab), ite_eq_left rfl] at g2
    by_cases hae : a = e
    · by_cases hbc : b = c
      · exact h1 ⟨hbc, hae⟩
      · rw [ite_eq_right hbc] at g2
        split_ifs at g2 <;> norm_num at g2
    · rw [ite_eq_right hae] at g1
      split_ifs at g1 <;> norm_num at g1

/-- **The trace of a product of two operators with even colours.** -/
theorem trace_pair {a₀ b₀ : Fin d} (ha₀ : ¬odd a₀) (hb₀ : ¬odd b₀) (h₀ : a₀ ≠ b₀) {a b c e : Fin d} (ha : ¬odd a)
    (hb : ¬odd b) (hc : ¬odd c) (he : ¬odd e) : trace ((reg odd s).e a b * (reg odd s).e c e) =
      (trace ((reg odd s).e a₀ a₀) + pairTr odd s a₀ b₀) * (if b = c ∧ a = e then 1 else 0) +
        pairTr odd s a₀ b₀ * if a = b ∧ c = e then 1 else 0 := by
  have hβ : ∀ x y, ¬odd x → ¬odd y → x ≠ y → pairTr odd s x y = pairTr odd s a₀ b₀ := fun x y hx hy hxy => by
    by_cases h : x = a₀
    · subst h; exact pairTr_eq s hx hy hb₀ hxy h₀
    · rw [pairTr_eq s hx hy ha₀ hxy h, pairTr_comm]
      exact pairTr_eq s ha₀ hx hb₀ (Ne.symm h) h₀
  have hself : ∀ x, ¬odd x → pairTr odd s x x = trace ((reg odd s).e a₀ a₀) + 2 * pairTr odd s a₀ b₀ := fun x hx => by
    obtain ⟨y, hy, hxy⟩ : ∃ y, ¬odd y ∧ x ≠ y := by
      by_cases h : x = a₀
      · exact ⟨b₀, hb₀, h ▸ h₀⟩
      · exact ⟨a₀, ha₀, h⟩
    rw [pairTr_self s hx hy hxy, hβ x y hx hy hxy, trace_num s hx ha₀]
  by_cases h1 : b = c ∧ a = e
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases hab : a = b
    · subst hab
      rw [show trace ((reg odd s).e a a * (reg odd s).e a a) = pairTr odd s a a from rfl, hself a ha]
      simp only [and_self, ite_true]; ring
    · rw [e_mul_flip s ha hb hab, trace_add, trace_num s ha ha₀,
        show trace ((reg odd s).e a a * (reg odd s).e b b) = pairTr odd s a b from rfl, hβ a b ha hb hab]
      simp [hab]
  · by_cases h2 : a = b ∧ c = e
    · obtain ⟨rfl, rfl⟩ := h2
      have hac : a ≠ c := fun h => h1 ⟨h, h⟩
      rw [show trace ((reg odd s).e a a * (reg odd s).e c c) = pairTr odd s a c from rfl, hβ a c ha hc hac]
      simp [hac]
    · rw [trace_pair_zero s ha hb hc he h1 h2, ite_eq_right h1, ite_eq_right h2, mul_zero, mul_zero, add_zero]

/-! ### The number of even particles -/

/-- The number of even particles, `M = Σ_{a even} N_a`. -/
def evenNum (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ) : Matrix (Sec odd s) (Sec odd s) ℂ :=
  ∑ a with ¬odd a, (reg odd s).e a a

/-- The number of even particles in a state. -/
def evenCount (x : Sec odd s) : ℕ := s - x.1.2.card

lemma evenNum_eq : evenNum odd s = diagonal fun x => (evenCount s x : ℂ) := by
  have h1 : evenNum odd s = (s : ℂ) • 1 - total odd s (oddP odd) := by
    rw [oddP, total_diagonal, ← reg_sum, ← sum_sub_distrib, evenNum, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : odd a <;> simp [h]
  rw [h1, total_oddP, ← diagonal_one, ← diagonal_smul, diagonal_sub]
  congr 1
  funext x
  have h2 : x.1.2.card ≤ s := by have := x.2.2.2; omega
  rw [evenCount, Nat.cast_sub h2]
  simp

lemma evenCount_le (x : Sec odd s) : evenCount s x ≤ s := Nat.sub_le _ _

lemma le_evenCount (x : Sec odd s) : s - d ≤ evenCount s x :=
  Nat.sub_le_sub_left ((card_le_univ _).trans_eq (Fintype.card_fin d)) s

/-- `n(n+1) D = Tr(M² + nM)`. -/
lemma size_eq {a₀ b₀ : Fin d} (ha₀ : ¬odd a₀) (hb₀ : ¬odd b₀) (h₀ : a₀ ≠ b₀) :
    (numEven odd : ℂ) * (numEven odd + 1) * (trace ((reg odd s).e a₀ a₀) + pairTr odd s a₀ b₀) =
      ((∑ x : Sec odd s, ((evenCount s x : ℝ) ^ 2 + numEven odd * evenCount s x) : ℝ) : ℂ) := by
  have h1 : trace (evenNum odd s) = numEven odd * trace ((reg odd s).e a₀ a₀) := by
    unfold evenNum
    rw [trace_sum, sum_congr rfl fun a ha => trace_num s (mem_filter.1 ha).2 ha₀, sum_const, nsmul_eq_mul]
    rfl
  have h2 : trace (evenNum odd s * evenNum odd s) = numEven odd * (trace ((reg odd s).e a₀ a₀) + pairTr odd s a₀ b₀) +
      (numEven odd : ℂ) ^ 2 * pairTr odd s a₀ b₀ := by
    have h : ∀ a ∈ univ.filter (fun a => ¬odd a), ∑ b with ¬odd b, trace ((reg odd s).e a a * (reg odd s).e b b) =
        (trace ((reg odd s).e a₀ a₀) + pairTr odd s a₀ b₀) + numEven odd * pairTr odd s a₀ b₀ := fun a ha => by
      rw [sum_congr rfl fun b hb => trace_pair s ha₀ hb₀ h₀ (mem_filter.1 ha).2 (mem_filter.1 ha).2 (mem_filter.1 hb).2
        (mem_filter.1 hb).2, sum_add_distrib]
      simp only [and_self, ite_true, mul_one, sum_const, nsmul_eq_mul]
      rw [← mul_sum, sum_ite_eq, ite_eq_left ha, mul_one]; rfl
    unfold evenNum
    simp only [sum_mul, mul_sum, trace_sum]
    rw [sum_comm, sum_congr rfl h, sum_const, nsmul_eq_mul]
    change (numEven odd : ℂ) * _ = _
    ring
  have h3 : ((∑ x : Sec odd s, ((evenCount s x : ℝ) ^ 2 + numEven odd * evenCount s x) : ℝ) : ℂ) =
      trace (evenNum odd s * evenNum odd s) + numEven odd * trace (evenNum odd s) := by
    rw [evenNum_eq, diagonal_mul_diagonal, trace_diagonal, trace_diagonal, mul_sum, ← sum_add_distrib]
    push_cast
    exact sum_congr rfl fun x _ => by ring
  rw [h3, h1, h2]
  ring

/-- **The size of the charge**: `Tr(Q²) = D Tr(q²)` with
`(s-d)² ≤ n(n+1) D/dim ≤ s² + ns`. -/
theorem total_size {q : Matrix (Fin d) (Fin d) ℂ} (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) :
    2 ≤ numEven odd ∧ ∃ D : ℝ, hs (total odd s q) = D * hs q ∧
      ((s - d : ℕ) : ℝ) ^ 2 * Fintype.card (Sec odd s) ≤ numEven odd * (numEven odd + 1) * D ∧
      numEven odd * (numEven odd + 1) * D ≤ ((s : ℝ) ^ 2 + numEven odd * s) * Fintype.card (Sec odd s) := by
  obtain ⟨a₀, b₀, ha₀, hb₀, h₀⟩ : ∃ a₀ b₀, ¬odd a₀ ∧ ¬odd b₀ ∧ a₀ ≠ b₀ := by
    by_contra hcon
    push Not at hcon
    refine hne ?_
    ext a b
    rw [Matrix.zero_apply]
    by_contra hab
    have h1 := hq a b hab
    have h2 := hcon a b h1.1 h1.2
    subst h2
    refine hab ?_
    rw [← h0, Matrix.trace, sum_eq_single a (fun c _ hc => by
      by_contra h3
      exact hc (hcon c a (hq c c h3).1 h1.1)) (by simp)]
    rfl
  have hn : 2 ≤ numEven odd := by
    have h1 : ({a₀, b₀} : Finset (Fin d)) ⊆ univ.filter fun a => ¬odd a := by
      intro x hx
      rw [mem_filter]
      rcases mem_insert.1 hx with h | h
      · exact ⟨mem_univ _, h ▸ ha₀⟩
      · exact ⟨mem_univ _, (mem_singleton.1 h) ▸ hb₀⟩
    exact (card_pair h₀).symm.le.trans (card_le_card h1)
  have hn' : (0 : ℝ) < numEven odd * (numEven odd + 1) := by
    have : (0 : ℝ) < numEven odd := by exact_mod_cast (by omega : 0 < numEven odd)
    positivity
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ x : Sec odd s, ((evenCount s x : ℝ) ^ 2 + numEven odd * evenCount s x) := ⟨_, rfl⟩
  have hsize := size_eq s ha₀ hb₀ h₀
  rw [← hS] at hsize
  have hD : trace ((reg odd s).e a₀ a₀) + pairTr odd s a₀ b₀ = ((S / (numEven odd * (numEven odd + 1)) : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff (by exact_mod_cast hn'.ne'), ← hsize]; ring
  refine ⟨hn, S / (numEven odd * (numEven odd + 1)), ?_, ?_, ?_⟩
  · apply Complex.ofReal_injective
    rw [← trace_star_self, total_star, hH]
    have h1 : ∀ a b c e, q a b * q c e * trace ((reg odd s).e a b * (reg odd s).e c e) = q a b * q c e *
        ((trace ((reg odd s).e a₀ a₀) + pairTr odd s a₀ b₀) * (if b = c ∧ a = e then 1 else 0) +
        pairTr odd s a₀ b₀ * if a = b ∧ c = e then 1 else 0) := fun a b c e => by
      by_cases h1 : q a b = 0
      · rw [h1]; ring
      by_cases h2 : q c e = 0
      · rw [h2]; ring
      rw [trace_pair s ha₀ hb₀ h₀ (hq a b h1).1 (hq a b h1).2 (hq c e h2).1 (hq c e h2).2]
    have h2 : trace (total odd s q * total odd s q) = ∑ a, ∑ b, ∑ c, ∑ e, q a b * q c e *
        trace ((reg odd s).e a b * (reg odd s).e c e) := by
      unfold total
      rw [sum_mul, trace_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul, trace_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum, trace_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum, trace_sum]
      exact sum_congr rfl fun e _ => by rw [smul_mul_smul_comm, trace_smul, smul_eq_mul]
    have h3 : ∀ (X β : ℂ) (a b : Fin d), ∑ c, ∑ e, q a b * q c e * (X * (if b = c ∧ a = e then 1 else 0) +
        β * if a = b ∧ c = e then 1 else 0) = X * (q a b * q b a) + β * (if a = b then q a b * trace q else 0) :=
      fun X β a b => by
        have g1 : ∀ c, ∑ e, q a b * q c e * (X * (if b = c ∧ a = e then 1 else 0) + β * if a = b ∧ c = e then 1 else 0) =
            (if b = c then X * (q a b * q b a) else 0) + β * (if a = b then q a b * q c c else 0) := fun c => by
          simp only [mul_add, sum_add_distrib]
          congr 1
          · by_cases hbc : b = c
            · subst hbc
              rw [sum_eq_single a (fun e _ he => by simp [Ne.symm he]) (by simp)]
              simp only [and_self, ite_true]; ring
            · simp [hbc]
          · by_cases hab : a = b
            · rw [sum_eq_single c (fun e _ he => by simp [Ne.symm he]) (by simp)]
              simp only [hab, and_self, ite_true]; ring
            · simp [hab]
        rw [sum_congr rfl fun c _ => g1 c, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _), ← mul_sum]
        congr 2
        split_ifs
        · rw [← mul_sum]; rfl
        · exact sum_const_zero
    have h4 : trace (qᴴ * q) = ∑ a, ∑ b, q a b * q b a := by
      rw [hH]; rfl
    rw [h2]
    simp only [h1, h3, h0, mul_zero, ite_self, add_zero]
    simp only [← mul_sum]
    rw [← h4, trace_star_self, hD]
    push_cast; ring
  · rw [mul_div_cancel₀ _ hn'.ne', hS, mul_comm, ← nsmul_eq_mul, ← card_univ]
    refine card_nsmul_le_sum _ _ _ fun x _ => ?_
    have h1 : ((s - d : ℕ) : ℝ) ≤ evenCount s x := by exact_mod_cast le_evenCount s x
    have h2 : (0 : ℝ) ≤ numEven odd * evenCount s x := by positivity
    have h3 : ((s - d : ℕ) : ℝ) ^ 2 ≤ (evenCount s x : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  · rw [mul_div_cancel₀ _ hn'.ne', hS, mul_comm _ (Fintype.card _ : ℝ), ← nsmul_eq_mul, ← card_univ]
    refine sum_le_card_nsmul _ _ _ fun x _ => ?_
    have h1 : (evenCount s x : ℝ) ≤ s := by exact_mod_cast evenCount_le s x
    exact add_le_add (pow_le_pow_left₀ (by positivity) h1 2) (mul_le_mul_of_nonneg_left h1 (by positivity))

end Kpz.Graded
