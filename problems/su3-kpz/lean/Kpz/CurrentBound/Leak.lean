import Kpz.CurrentBound.Compressed

/-!
# Step 4 of prop:block: leakage

`‖(1-P) 𝒯 P_i w‖ ≤ 4√r λ^{J+1-i} ‖w‖` for `1 ≤ i ≤ J` (Step 4 of the proof of prop:block; here `λ = μ²`).
The output patterns with more than `J` occupied sites are sorted by the processing step `k+1`
at which the `(J+1)`-th occupied output letter appears (`cond J k`, the class of `Q_σ` of the
manuscript); `Q_k 𝒯 = τ_A ∘ conjL_{>k} ∘ Q'_k ∘ conjL_{≤k}` with `Q'_k` acting on the processed
sites only (`sum_split_PSl`), and lem:schur applies to the blocks of `Q'_k ∘ conjL_{≤k} ∘ P_i`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.CurrentBound

/-! ### Counting along lists -/

lemma cnt_append {r : ℕ} (X : Finset (Fin r)) (l1 l2 : List (Fin r)) :
    cnt X (l1 ++ l2) = cnt X l1 + cnt X l2 := by
  unfold cnt; rw [List.filter_append, List.length_append]

lemma cnt_congr {r : ℕ} {A B : Finset (Fin r)} {l : List (Fin r)}
    (h : ∀ j ∈ l, (j ∈ A ↔ j ∈ B)) : cnt A l = cnt B l := by
  unfold cnt
  congr 1
  exact List.filter_congr fun j hj => by simp [h j hj]

lemma cnt_eq_card {r : ℕ} {l : List (Fin r)} (hl : l.Nodup) {Z : Finset (Fin r)}
    (hZ : Z ⊆ l.toFinset) : cnt Z l = Z.card := by
  unfold cnt
  rw [← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hZ h), h⟩⟩

lemma cnt_le_card {r : ℕ} {l : List (Fin r)} (hl : l.Nodup) (Z : Finset (Fin r)) :
    cnt Z l ≤ Z.card := by
  unfold cnt
  rw [← List.toFinset_card_of_nodup (hl.filter _)]
  apply card_le_card
  intro j hj
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hj
  exact hj.2

lemma cnt_prefix_le {r : ℕ} (X : Finset (Fin r)) {l1 l2 : List (Fin r)} (h : l1 <+: l2) :
    cnt X l1 ≤ cnt X l2 :=
  (h.filter _).length_le

lemma cnt_take_succ_le {r : ℕ} (X : Finset (Fin r)) (l : List (Fin r)) (k : ℕ) :
    cnt X (l.take (k + 1)) ≤ cnt X (l.take k) + 1 := by
  rw [List.take_succ, cnt_append]
  apply Nat.add_le_add_left
  unfold cnt
  cases l[k]? <;> simp [List.filter_cons] <;> split_ifs <;> simp

lemma cnt_take_mono {r : ℕ} (X : Finset (Fin r)) (l : List (Fin r)) {k k' : ℕ} (h : k ≤ k') :
    cnt X (l.take k) ≤ cnt X (l.take k') :=
  cnt_prefix_le X (List.take_prefix_take_left h)

/-- The `(J+1)`-th occupied output letter of `T` is the `(k+1)`-th processed site. -/
def cond (r J k : ℕ) (T : Finset (Fin r)) : Prop :=
  cnt T ((lI r).take (k + 1)) = J + 1 ∧ cnt T ((lI r).take k) = J

instance (r J k : ℕ) : DecidablePred (cond r J k) := fun T => by unfold cond; infer_instance

lemma cond_unique {r J k k' : ℕ} {T : Finset (Fin r)} (h : cond r J k T) (h' : cond r J k' T) :
    k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := cnt_take_mono T (lI r) (Nat.succ_le_of_lt hlt)
    rw [h.1, h'.2] at this; omega
  · have := cnt_take_mono T (lI r) (Nat.succ_le_of_lt hlt)
    rw [h'.1, h.2] at this; omega

lemma cnt_take_lI {r : ℕ} (T : Finset (Fin r)) : cnt T ((lI r).take r) = T.card := by
  rw [List.take_of_length_le (by rw [length_lI]), cnt_lI]

lemma exists_cond {r J : ℕ} {T : Finset (Fin r)} (hT : J < T.card) :
    ∃ k < r, cond r J k T := by
  classical
  have hP : ∃ k, J + 1 ≤ cnt T ((lI r).take k) := ⟨r, by rw [cnt_take_lI]; omega⟩
  have hk₀P : J + 1 ≤ cnt T ((lI r).take (Nat.find hP)) := Nat.find_spec hP
  have hk₀r : Nat.find hP ≤ r := Nat.find_min' hP (by rw [cnt_take_lI]; omega)
  have hk₀0 : Nat.find hP ≠ 0 := by
    intro h; rw [h] at hk₀P; simp [cnt] at hk₀P
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hP = k + 1 := Nat.exists_eq_succ_of_ne_zero hk₀0
  have hmin : ¬ J + 1 ≤ cnt T ((lI r).take k) := Nat.find_min hP (by omega)
  rw [hk] at hk₀P hk₀r
  have hstep := cnt_take_succ_le T (lI r) k
  exact ⟨k, by omega, by unfold cond; omega⟩

lemma filter_univ {r : ℕ} (l : List (Fin r)) :
    l.filter (fun x => decide (x ∈ (univ : Finset (Fin r)))) = l :=
  List.filter_eq_self.mpr fun j _ => by simp

lemma lt_of_cond {r J k : ℕ} (hk : k < r) {T : Finset (Fin r)} (h : cond r J k T) :
    J < T.card := by
  have := cnt_take_mono T (lI r) (Nat.succ_le_of_lt hk)
  rw [h.1, cnt_take_lI] at this; omega

lemma sum_cond_ite {r J : ℕ} {M : Type*} [AddCommMonoid M] (T : Finset (Fin r)) (v : M) :
    ∑ k ∈ range r, (if cond r J k T then v else 0) = if J < T.card then v else 0 := by
  by_cases hT : J < T.card
  · obtain ⟨k₀, hk₀, hc⟩ := exists_cond hT
    rw [if_pos hT, Finset.sum_eq_single k₀]
    · rw [if_pos hc]
    · intro k _ hk; rw [if_neg]; intro h; exact hk (cond_unique h hc)
    · intro h; exact absurd (mem_range.mpr hk₀) h
  · rw [if_neg hT]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [if_neg]; intro h; exact hT (lt_of_cond (mem_range.mp hk) h)

/-- Splitting a sum over all patterns along `X` and its complement. -/
lemma sum_split {r : ℕ} {M : Type*} [AddCommMonoid M] (X : Finset (Fin r))
    (g : Finset (Fin r) → M) :
    ∑ T, g T = ∑ T' ∈ X.powerset, ∑ T'' ∈ Xᶜ.powerset, g (T' ∪ T'') := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun T => (T ∩ X, T \ X))
  · intro p _; exact mem_univ _
  · intro T _
    simp only [mem_product, mem_powerset]
    exact ⟨inter_subset_right, fun x hx => by
      rw [mem_compl]; exact (mem_sdiff.mp hx).2⟩
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    obtain ⟨h1, h2⟩ := hp
    ext x
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd hx (mem_compl.mp (h2 h))
      · intro h; exact ⟨Or.inl h, h1 h⟩
    · simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd (h1 h) hx
        · exact h
      · intro h; exact ⟨Or.inr h, mem_compl.mp (h2 h)⟩
  · intro T _
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · intro p _; rfl

lemma pattern_schur {r : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (𝒮 𝒯 : Finset (Finset (Fin r))) (N : ℕ) (hNS : ∀ S ∈ 𝒮, S.card ≤ N)
    (hNT : ∀ T ∈ 𝒯, T.card ≤ N) (κ q : ℝ) (hκ0 : 0 ≤ κ) (hq : κ * Real.sqrt ((N : ℝ) * r) ≤ q)
    (a b : ℕ) (x : Finset (Fin r) → Matrix m m ℂ)
    (y : Finset (Fin r) → Finset (Fin r) → Matrix m m ℂ)
    (hy : ∀ T ∈ 𝒯, ∀ S ∈ 𝒮, (S \ T).card = a ∧ (T \ S).card = b →
      hn (y T S) ≤ κ ^ (a + b) * hn (x S))
    (horth : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ S S', T ≠ T' → trace ((y T S)ᴴ * y T' S') = 0) :
    hn (∑ T ∈ 𝒯, ∑ S ∈ 𝒮, if (S \ T).card = a ∧ (T \ S).card = b then y T S else 0)
      ≤ q ^ (a + b) * Real.sqrt (∑ S ∈ 𝒮, hn (x S) ^ 2) := by
  classical
  let c : Finset (Fin r) → Finset (Fin r) → Prop :=
    fun T S => S ∈ 𝒮 ∧ T ∈ 𝒯 ∧ ((S \ T).card = a ∧ (T \ S).card = b)
  let yy : Finset (Fin r) → Finset (Fin r) → Matrix m m ℂ := fun T S => if c T S then y T S else 0
  let M : Finset (Fin r) → Finset (Fin r) → ℝ := fun T S => if c T S then κ ^ (a + b) else 0
  let aa : Finset (Fin r) → ℝ := fun S => if S ∈ 𝒮 then hn (x S) else 0
  have hsum : (∑ T ∈ 𝒯, ∑ S ∈ 𝒮, if (S \ T).card = a ∧ (T \ S).card = b then y T S else 0)
      = ∑ T, ∑ S, yy T S := by
    rw [← Finset.sum_subset (subset_univ 𝒯)]
    · refine Finset.sum_congr rfl fun T hT => ?_
      rw [← Finset.sum_subset (subset_univ 𝒮)]
      · refine Finset.sum_congr rfl fun S hS => ?_
        simp only [yy, c]
        by_cases h : (S \ T).card = a ∧ (T \ S).card = b
        · rw [if_pos h, if_pos ⟨hS, hT, h⟩]
        · rw [if_neg h, if_neg (fun h' => h h'.2.2)]
      · intro S _ hS; simp only [yy, c]; rw [if_neg (fun h => hS h.1)]
    · intro T _ hT
      refine Finset.sum_eq_zero fun S _ => ?_
      simp only [yy, c]; rw [if_neg (fun h => hT h.2.1)]
  rw [hsum]
  have hM0 : ∀ T S, 0 ≤ M T S := fun T S => by
    simp only [M]; split_ifs
    · exact pow_nonneg hκ0 _
    · exact le_rfl
  have ha0 : ∀ S, 0 ≤ aa S := fun S => by simp only [aa]; split_ifs <;> simp [hn_nonneg]
  have hyy : ∀ T S, hn (yy T S) ≤ M T S * aa S := by
    intro T S
    simp only [yy, M, aa]
    split_ifs with h
    · exact hy T h.2.1 S h.1 h.2.2
    · exact absurd h.1 ‹_›
    · simp [hn]
    · simp [hn]
  set A := κ ^ (a + b) * ((N : ℝ) ^ a * (r : ℝ) ^ b)
  set Bc := κ ^ (a + b) * ((N : ℝ) ^ b * (r : ℝ) ^ a)
  have hA : ∀ S, ∑ T, M T S ≤ A := by
    intro S
    by_cases hS : S ∈ 𝒮
    · have hcount := card_pairs_le S a b
      calc ∑ T, M T S
          = ∑ T ∈ univ.filter (fun T : Finset (Fin r) => (S \ T).card = a ∧ (T \ S).card = b),
              M T S := by
            rw [Finset.sum_filter_of_ne]
            intro T _ hT
            by_contra h
            simp only [M] at hT
            split_ifs at hT with h'
            · exact h h'.2.2
            · exact hT rfl
        _ ≤ ∑ T ∈ univ.filter (fun T : Finset (Fin r) => (S \ T).card = a ∧ (T \ S).card = b),
              κ ^ (a + b) := by
            apply Finset.sum_le_sum; intro T _
            simp only [M]; split_ifs
            · exact le_rfl
            · exact pow_nonneg hκ0 _
        _ ≤ A := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp only [A]
            rw [mul_comm]
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hκ0 _)
            have h1 : ((S.card ^ a * r ^ b : ℕ) : ℝ) ≤ (N : ℝ) ^ a * (r : ℝ) ^ b := by
              push_cast
              gcongr
              exact_mod_cast hNS S hS
            exact (Nat.cast_le.mpr hcount).trans h1
    · have : ∀ T, M T S = 0 := fun T => by simp only [M, c]; rw [if_neg (fun h => hS h.1)]
      simp only [this, Finset.sum_const_zero]
      exact mul_nonneg (pow_nonneg hκ0 _) (by positivity)
  have hB : ∀ T, ∑ S, M T S ≤ Bc := by
    intro T
    by_cases hT : T ∈ 𝒯
    · have hcount := card_pairs_le T b a
      calc ∑ S, M T S
          = ∑ S ∈ univ.filter (fun S : Finset (Fin r) => (T \ S).card = b ∧ (S \ T).card = a),
              M T S := by
            rw [Finset.sum_filter_of_ne]
            intro S _ hS
            by_contra h
            simp only [M] at hS
            split_ifs at hS with h'
            · exact h ⟨h'.2.2.2, h'.2.2.1⟩
            · exact hS rfl
        _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin r) => (T \ S).card = b ∧ (S \ T).card = a),
              κ ^ (a + b) := by
            apply Finset.sum_le_sum; intro S _
            simp only [M]; split_ifs
            · exact le_rfl
            · exact pow_nonneg hκ0 _
        _ ≤ Bc := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp only [Bc]
            rw [mul_comm]
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hκ0 _)
            have h1 : ((T.card ^ b * r ^ a : ℕ) : ℝ) ≤ (N : ℝ) ^ b * (r : ℝ) ^ a := by
              push_cast
              gcongr
              exact_mod_cast hNT T hT
            exact (Nat.cast_le.mpr hcount).trans h1
    · have : ∀ S, M T S = 0 := fun S => by simp only [M, c]; rw [if_neg (fun h => hT h.2.1)]
      simp only [this, Finset.sum_const_zero]
      exact mul_nonneg (pow_nonneg hκ0 _) (by positivity)
  have hor : ∀ T T', T ≠ T' → trace ((∑ S, yy T S)ᴴ * ∑ S, yy T' S) = 0 := by
    intro T T' hTT'
    rw [conjTranspose_sum, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [Finset.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun S' _ => ?_
    simp only [yy]
    split_ifs with h1 h2
    · exact horth T h1.2.1 T' h2.2.1 S S' hTT'
    · simp
    · simp
    · simp
  have hB0 : 0 ≤ Bc := mul_nonneg (pow_nonneg hκ0 _) (by positivity)
  have hschur := schur_hn aa yy M A Bc hB0 hM0 hyy hA hB hor
  have haa : ∑ S, aa S ^ 2 = ∑ S ∈ 𝒮, hn (x S) ^ 2 := by
    rw [← Finset.sum_subset (subset_univ 𝒮)]
    · exact Finset.sum_congr rfl fun S hS => by simp only [aa]; rw [if_pos hS]
    · intro S _ hS; simp only [aa]; rw [if_neg hS]; ring
  rw [haa] at hschur
  have hNr : (0 : ℝ) ≤ (N : ℝ) * r := by positivity
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have hAB : A * Bc = ((κ * Real.sqrt ((N : ℝ) * r)) ^ (a + b)) ^ 2 := by
    have hs : (Real.sqrt ((N : ℝ) * r) ^ (a + b)) ^ 2
        = (N : ℝ) ^ a * (r : ℝ) ^ b * ((N : ℝ) ^ b * (r : ℝ) ^ a) := by
      rw [← pow_mul, mul_comm (a + b) 2, pow_mul, Real.sq_sqrt hNr, mul_pow, pow_add, pow_add]
      ring
    rw [mul_pow, mul_pow, hs]
    simp only [A, Bc]; ring
  have hle : A * Bc ≤ (q ^ (a + b)) ^ 2 := by
    rw [hAB]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hq _) 2
  have hS0 : 0 ≤ ∑ S ∈ 𝒮, hn (x S) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : hn (∑ T, ∑ S, yy T S) ^ 2 ≤ (q ^ (a + b) * Real.sqrt (∑ S ∈ 𝒮, hn (x S) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS0]
    exact hschur.trans (mul_le_mul_of_nonneg_right hle hS0)
  exact (pow_le_pow_iff_left₀ (hn_nonneg _) (by positivity) two_ne_zero).mp h2

lemma rect_decomp {r : ℕ} {M : Type*} [AddCommMonoid M] (𝒮 𝒯 : Finset (Finset (Fin r)))
    (P : Finset (ℕ × ℕ)) (hP : ∀ T ∈ 𝒯, ∀ S ∈ 𝒮, ((S \ T).card, (T \ S).card) ∈ P)
    (f : Finset (Fin r) → Finset (Fin r) → M) :
    ∑ T ∈ 𝒯, ∑ S ∈ 𝒮, f T S = ∑ p ∈ P, ∑ T ∈ 𝒯, ∑ S ∈ 𝒮,
      if (S \ T).card = p.1 ∧ (T \ S).card = p.2 then f T S else 0 := by
  have key : ∀ T ∈ 𝒯, ∀ S ∈ 𝒮, f T S = ∑ p ∈ P,
      if (S \ T).card = p.1 ∧ (T \ S).card = p.2 then f T S else 0 := by
    intro T hT S hS
    have h1 : ∀ p : ℕ × ℕ, ((S \ T).card = p.1 ∧ (T \ S).card = p.2)
        ↔ ((S \ T).card, (T \ S).card) = p := by
      intro p; constructor
      · rintro ⟨h1, h2⟩; ext <;> simp [h1, h2]
      · intro h; subst h; exact ⟨rfl, rfl⟩
    simp_rw [h1]
    rw [Finset.sum_ite_eq, if_pos (hP T hT S hS)]
  rw [Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl (key T hT)]
  rw [Finset.sum_congr rfl fun T _ => Finset.sum_comm]
  exact Finset.sum_comm

lemma leak_sum_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) (J k₀ : ℕ) :
    ∑ p ∈ (range (J + 1)) ×ˢ (Ico k₀ (J + 2)), μ ^ (2 * (p.1 + p.2)) ≤ 4 * μ ^ (2 * k₀) := by
  have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg _
  have hμ2' : μ ^ 2 ≤ 1 / 2 := by nlinarith
  have e : ∑ p ∈ (range (J + 1)) ×ˢ (Ico k₀ (J + 2)), μ ^ (2 * (p.1 + p.2))
      = (∑ a ∈ range (J + 1), (μ ^ 2) ^ a) * (∑ b ∈ Ico k₀ (J + 2), (μ ^ 2) ^ b) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  rw [e]
  have hg := geom_le hμ2 (by linarith) (J + 1)
  have h2 : 1 / (1 - μ ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hb : ∑ b ∈ Ico k₀ (J + 2), (μ ^ 2) ^ b ≤ 2 * μ ^ (2 * k₀) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [← Finset.mul_sum, ← pow_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left ((geom_le hμ2 (by linarith) _).trans h2)
      (pow_nonneg hμ0 _)
  have ha0 : 0 ≤ ∑ a ∈ range (J + 1), (μ ^ 2) ^ a := Finset.sum_nonneg fun _ _ => pow_nonneg hμ2 _
  calc (∑ a ∈ range (J + 1), (μ ^ 2) ^ a) * (∑ b ∈ Ico k₀ (J + 2), (μ ^ 2) ^ b)
      ≤ 2 * (2 * μ ^ (2 * k₀)) := mul_le_mul (hg.trans h2) hb
        (Finset.sum_nonneg fun _ _ => pow_nonneg hμ2 _) (by norm_num)
    _ = 4 * μ ^ (2 * k₀) := by ring

namespace Frame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d r : ℕ} {n : Type*} [Fintype n]
  [DecidableEq n]
variable (F : Frame ι d r n) [NeZero d]

lemma PSl_append (S : Finset (Fin r)) (l1 l2 : List (Fin r)) (Y : Matrix ι ι ℂ) :
    F.PSl S (l1 ++ l2) Y = F.PSl S l1 (F.PSl S l2 Y) := by
  unfold PSl; rw [List.foldr_append]
  induction l1 with
  | nil => rfl
  | cons j l ih => simp only [List.foldr_cons, LinearMap.comp_apply, ih]

lemma conjL_append (l1 l2 : List (Fin r)) (Y : Matrix ι ι ℂ) :
    F.conjL (l1 ++ l2) Y = F.conjL l2 (F.conjL l1 Y) := by
  induction l1 generalizing Y with
  | nil => rfl
  | cons j l ih => rw [List.cons_append, conjL_cons, conjL_cons, ih]

lemma PSl_conjL (S : Finset (Fin r)) :
    ∀ (l1 l2 : List (Fin r)), (∀ j ∈ l1, j ∉ l2) → ∀ Y,
      F.PSl S l1 (F.conjL l2 Y) = F.conjL l2 (F.PSl S l1 Y)
  | [], _, _, _ => rfl
  | j :: l, l2, h, Y => by
    rw [PSl_cons, PSl_cons, PSl_conjL S l l2 (fun k hk => h k (List.mem_cons_of_mem _ hk)),
      F.pi_conjL S l2 (h j List.mem_cons_self)]

lemma trace_PSl_PSl {l : List (Fin r)} {T T' : Finset (Fin r)} (hT : T ⊆ l.toFinset)
    (hT' : T' ⊆ l.toFinset) (h : T ≠ T') (X Y : Matrix ι ι ℂ) :
    trace ((F.PSl T l X)ᴴ * F.PSl T' l Y) = 0 := by
  rw [F.PSl_symm, F.PSl_PSl, if_neg, Matrix.mul_zero, trace_zero]
  intro hc
  apply h
  ext j
  constructor
  · intro hj; exact (hc j (List.mem_toFinset.mp (hT hj))).mp hj
  · intro hj; exact (hc j (List.mem_toFinset.mp (hT' hj))).mpr hj

lemma hn_sq_PSl {l : List (Fin r)} (hl : l.Nodup) (Y : Matrix ι ι ℂ) :
    hn Y ^ 2 = ∑ S ∈ l.toFinset.powerset, hn (F.PSl S l Y) ^ 2 := by
  conv_lhs => rw [← F.sum_PSl l hl Y]
  exact hn_sum_sq_orth _ _ fun S hS S' hS' h =>
    F.trace_PSl_PSl (mem_powerset.mp hS) (mem_powerset.mp hS') h Y Y

lemma sum_split_PSl (l1 l2 : List (Fin r)) (hl : (l1 ++ l2).Nodup)
    (hcov : ∀ j, j ∈ l1 ++ l2) (c : Finset (Fin r) → Prop) [DecidablePred c]
    (hc : ∀ T, c T ↔ c (T ∩ l1.toFinset)) (Y : Matrix ι ι ℂ) :
    ∑ T ∈ univ.filter c, F.PSl T (l1 ++ l2) Y
      = ∑ T' ∈ l1.toFinset.powerset.filter c, F.PSl T' l1 Y := by
  set X := l1.toFinset with hX
  obtain ⟨-, hl2, hdisj⟩ := List.nodup_append.mp hl
  have hl2X : l2.toFinset = Xᶜ := by
    ext j
    simp only [List.mem_toFinset, mem_compl, hX]
    constructor
    · intro h h1; exact hdisj j h1 j h rfl
    · intro h
      rcases List.mem_append.mp (hcov j) with h1 | h1
      · exact absurd h1 h
      · exact h1
  rw [Finset.sum_filter, sum_split X, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T' hT' => ?_
  have hT'X : T' ⊆ X := mem_powerset.mp hT'
  have key : ∀ T'' ∈ Xᶜ.powerset,
      (if c (T' ∪ T'') then F.PSl (T' ∪ T'') (l1 ++ l2) Y else 0)
        = if c T' then F.PSl T' l1 (F.PSl T'' l2 Y) else 0 := by
    intro T'' hT''
    have hT''X : T'' ⊆ Xᶜ := mem_powerset.mp hT''
    have hinter : (T' ∪ T'') ∩ X = T' := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd hx (mem_compl.mp (hT''X h))
      · intro h; exact ⟨Or.inl h, hT'X h⟩
    have hcc : c (T' ∪ T'') ↔ c T' := by rw [hc, hinter]
    by_cases hcT : c T'
    · rw [if_pos (hcc.mpr hcT), if_pos hcT, F.PSl_append]
      rw [F.PSl_congr (A := T' ∪ T'') (B := T'') l2 (fun j hj => by
        have : j ∉ X := by rw [← mem_compl, ← hl2X]; exact List.mem_toFinset.mpr hj
        constructor
        · intro h
          rcases mem_union.mp h with h | h
          · exact absurd (hT'X h) this
          · exact h
        · exact fun h => mem_union_right _ h)]
      rw [F.PSl_congr (A := T' ∪ T'') (B := T') l1 (fun j hj => by
        constructor
        · intro h
          rcases mem_union.mp h with h | h
          · exact h
          · exact absurd (List.mem_toFinset.mpr hj) (mem_compl.mp (hT''X h))
        · exact fun h => mem_union_left _ h)]
    · rw [if_neg (fun h => hcT (hcc.mp h)), if_neg hcT]
  rw [Finset.sum_congr rfl key]
  by_cases hcT : c T'
  · simp only [if_pos hcT]
    rw [← map_sum, ← hl2X, F.sum_PSl l2 hl2 Y]
  · simp only [if_neg hcT, Finset.sum_const_zero]

/-- The class `Q_k` of output patterns. -/
def Q (J k : ℕ) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ := F.PSset (univ.filter (cond r J k)) Y

lemma one_sub_P_eq (J : ℕ) (Y : Matrix ι ι ℂ) :
    Y - F.PSset (small r J) Y = ∑ k ∈ range r, F.Q J k Y := by
  have h1 : Y - F.PSset (small r J) Y = ∑ T, if J < T.card then F.PS T Y else 0 := by
    have e : F.PSset (small r J) Y = ∑ T, if T.card ≤ J then F.PS T Y else 0 := by
      unfold PSset small; rw [Finset.sum_filter]
    rw [show Y - F.PSset (small r J) Y
        = ∑ T, (F.PS T Y - if T.card ≤ J then F.PS T Y else 0) by
      rw [Finset.sum_sub_distrib, F.sum_PS, e]]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : T.card ≤ J
    · rw [if_pos h, if_neg (by omega), sub_self]
    · rw [if_neg h, if_pos (by omega), sub_zero]
  rw [h1]
  unfold Q PSset
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ => (sum_cond_ite T _).symm

lemma hn_sq_one_sub_P (J : ℕ) (Y : Matrix ι ι ℂ) :
    hn (Y - F.PSset (small r J) Y) ^ 2 = ∑ k ∈ range r, hn (F.Q J k Y) ^ 2 := by
  rw [F.one_sub_P_eq]
  apply hn_sum_sq_orth
  intro k _ k' _ hkk'
  unfold Q PSset
  rw [conjTranspose_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [Finset.mul_sum, trace_sum]
  refine Finset.sum_eq_zero fun T' hT' => ?_
  apply F.trace_PS_PS
  intro h
  subst h
  exact hkk' (cond_unique (mem_filter.mp hT).2 (mem_filter.mp hT').2)

/-- `P_i = Σ_{|S| = i} P_S`. -/
def Pi (i : ℕ) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ := F.PSset (univ.filter (fun S => S.card = i)) Y

/-- **Step 4** for one class `k`. -/
lemma leak_k [Nonempty n] (J i k : ℕ) (hk : k < r) (hiJ : i ≤ J) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ : μ ≤ 1 / 2)
    (hκ : F.kap (4 * (J + 1)) * Real.sqrt (((J + 1 : ℕ) : ℝ) * r) ≤ μ ^ 2)
    {w : Matrix ι ι ℂ} (hw : F.V.Comm w) :
    hn (F.Q J k (F.chan univ (F.Pi i w))) ≤ 4 * μ ^ (2 * (J + 1 - i)) * hn w := by
  set l1 := (lI r).take (k + 1) with hl1
  set l2 := (lI r).drop (k + 1) with hl2
  set X := l1.toFinset with hX
  have hlI : lI r = l1 ++ l2 := (List.take_append_drop _ _).symm
  have hnd : (l1 ++ l2).Nodup := hlI ▸ lI_nodup r
  obtain ⟨hl1nd, -, hdisj⟩ := List.nodup_append.mp hnd
  have hcov : ∀ j, j ∈ l1 ++ l2 := fun j => hlI ▸ mem_lI j
  set Y := F.Pi i w with hYdef
  have hYV : F.V.Comm Y := F.V.comm_sum _ fun S _ => F.VComm_PSl S _ hw
  have hY0 : Y ∈ F.deg 0 := F.deg0_of_VComm hYV
  have hYw : hn Y ≤ hn w := F.hn_PSset_le _ w
  -- `Q_k` acts through the first `k+1` processed sites
  have hcond : ∀ T, cond r J k T ↔ cond r J k (T ∩ X) := by
    intro T
    have hsub : ∀ m ≤ k + 1, ∀ j ∈ (lI r).take m, (j ∈ T ↔ j ∈ T ∩ X) := by
      intro m hm j hj
      have : j ∈ l1 := List.take_subset_take_left _ hm hj
      simp only [mem_inter, hX, List.mem_toFinset]
      tauto
    unfold cond
    rw [cnt_congr (hsub (k + 1) le_rfl), cnt_congr (hsub k (by omega))]
  set C' := X.powerset.filter (cond r J k) with hC'
  have hQ : ∀ Z, F.Q J k Z = ∑ T' ∈ C', F.PSl T' l1 Z := by
    intro Z
    unfold Q PSset PS
    rw [hlI]
    exact F.sum_split_PSl l1 l2 hnd hcov _ hcond Z
  have hchan : F.chan univ Y = F.V.ptr (F.conjL l2 (F.conjL l1 Y)) := by
    rw [chan_apply, ← F.conjL_append, ← hlI, filter_univ]
  have hstep1 : F.Q J k (F.chan univ Y)
      = F.V.ptr (F.conjL l2 (∑ T' ∈ C', F.PSl T' l1 (F.conjL l1 Y))) := by
    rw [hQ, hchan, map_sum (F.conjL l2), F.V.ptr_sum]
    refine Finset.sum_congr rfl fun T' _ => ?_
    rw [← F.Vptr_PSl, F.PSl_conjL T' l1 l2 (fun j hj hj2 => hdisj j hj j hj2 rfl)]
  rw [hstep1]
  refine (F.hn_Vptr_le _).trans ((F.hn_conjL_le _ _).trans ?_)
  -- decompose the input along the processed sites
  set 𝒮' := X.powerset.filter (fun S => S.card ≤ i) with h𝒮'
  have hzero : ∀ S' ∈ X.powerset, ¬ S'.card ≤ i → F.PSl S' l1 Y = 0 := by
    intro S' hS' hcard
    simp only [hYdef, Pi, PSset, map_sum]
    refine Finset.sum_eq_zero fun S hS => ?_
    unfold PS
    rw [hlI, F.PSl_append, F.PSl_PSl, if_neg]
    intro hc
    apply hcard
    have : S' ⊆ S := fun j hj => (hc j (List.mem_toFinset.mp (mem_powerset.mp hS' hj))).mp hj
    exact (card_le_card this).trans (mem_filter.mp hS).2.le
  have hYdec : Y = ∑ S' ∈ 𝒮', F.PSl S' l1 Y := by
    conv_lhs => rw [← F.sum_PSl l1 hl1nd Y]
    rw [h𝒮', Finset.sum_filter]
    refine Finset.sum_congr rfl fun S' hS' => ?_
    split_ifs with h
    · rfl
    · exact hzero S' hS' h
  have hblocks : ∑ T' ∈ C', F.PSl T' l1 (F.conjL l1 Y)
      = ∑ T' ∈ C', ∑ S' ∈ 𝒮', F.conjPat univ T' S' l1 Y := by
    refine Finset.sum_congr rfl fun T' _ => ?_
    conv_lhs => rw [hYdec]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [← F.fact univ T' S' l1 hl1nd, filter_univ]
  rw [hblocks]
  -- each output pattern has `J+1` occupied sites; each input at most `i`
  have hC'card : ∀ T' ∈ C', T'.card = J + 1 := by
    intro T' hT'
    have h1 := (mem_filter.mp hT').2.1
    rwa [cnt_eq_card hl1nd (mem_powerset.mp (mem_filter.mp hT').1)] at h1
  set k₀ := J + 1 - i with hk₀
  have hP : ∀ T' ∈ C', ∀ S' ∈ 𝒮', ((S' \ T').card, (T' \ S').card)
      ∈ (range (J + 1)) ×ˢ (Ico k₀ (J + 2)) := by
    intro T' hT' S' hS'
    have hS'i := (mem_filter.mp hS').2
    have hT'c := hC'card T' hT'
    have h1 := card_sdiff_add_card_inter T' S'
    have h2 : (T' ∩ S').card ≤ S'.card := card_le_card inter_subset_right
    have h3 : (S' \ T').card ≤ S'.card := card_le_card sdiff_subset
    simp only [mem_product, mem_range, mem_Ico]
    omega
  rw [rect_decomp 𝒮' C' _ hP]
  refine (hn_sum_le _ _).trans ?_
  have hx : Real.sqrt (∑ S' ∈ 𝒮', hn (F.PSl S' l1 Y) ^ 2) ≤ hn w := by
    rw [Real.sqrt_le_left (hn_nonneg _)]
    refine le_trans ?_ (pow_le_pow_left₀ (hn_nonneg _) hYw 2)
    rw [F.hn_sq_PSl hl1nd Y]
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hgroup : ∀ p ∈ (range (J + 1)) ×ˢ (Ico k₀ (J + 2)),
      hn (∑ T' ∈ C', ∑ S' ∈ 𝒮', if (S' \ T').card = p.1 ∧ (T' \ S').card = p.2
        then F.conjPat univ T' S' l1 Y else 0) ≤ μ ^ (2 * (p.1 + p.2)) * hn w := by
    intro p _
    have hb := pattern_schur 𝒮' C' (J + 1)
      (fun S hS => (mem_filter.mp hS).2.trans (by omega))
      (fun T hT => (hC'card T hT).le) (F.kap (4 * (J + 1))) (μ ^ 2) (F.kap_nonneg _) hκ
      p.1 p.2 (fun S' => F.PSl S' l1 Y) (fun T' S' => F.conjPat univ T' S' l1 Y)
      (by
        intro T' hT' S' hS' hab
        have hT'X := mem_powerset.mp (mem_filter.mp hT').1
        have hS'X := mem_powerset.mp (mem_filter.mp hS').1
        have e : F.conjPat univ T' S' l1 Y = F.conjPat univ T' S' l1 (F.PSl S' l1 Y) := by
          rw [← F.fact univ T' S' l1 hl1nd, ← F.fact univ T' S' l1 hl1nd]
          congr 2
          rw [F.PSl_PSl, if_pos (fun _ _ => Iff.rfl)]
        show hn (F.conjPat univ T' S' l1 Y) ≤ _
        rw [e]
        have hcnt1 : cnt (S' ∪ T') l1 ≤ S'.card + T'.card :=
          (cnt_le_card hl1nd _).trans (card_union_le _ _)
        have hb := F.conjPat_bound univ T' S' l1 0 (4 * (J + 1)) (F.PSl S' l1 Y)
          (F.PSl_mem_deg S' l1 hY0) (by
            have := (mem_filter.mp hS').2; have := hC'card T' hT'; omega)
        rwa [cnt_eq_card hl1nd (fun x hx => by
          rw [mem_symmDiff] at hx
          rcases hx with h | h
          exacts [hS'X h.1, hT'X h.1]),
          card_symmDiff_eq, hab.1, hab.2] at hb)
      (by
        intro T hT T' hT' S S' hTT'
        show trace ((F.conjPat univ T S l1 Y)ᴴ * F.conjPat univ T' S' l1 Y) = 0
        rw [← F.fact univ T S l1 hl1nd, ← F.fact univ T' S' l1 hl1nd]
        exact F.trace_PSl_PSl (mem_powerset.mp (mem_filter.mp hT).1)
          (mem_powerset.mp (mem_filter.mp hT').1) hTT' _ _)
    refine hb.trans ?_
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_left hx (pow_nonneg hμ0.le _)
  calc ∑ p ∈ (range (J + 1)) ×ˢ (Ico k₀ (J + 2)),
        hn (∑ T' ∈ C', ∑ S' ∈ 𝒮', if (S' \ T').card = p.1 ∧ (T' \ S').card = p.2
          then F.conjPat univ T' S' l1 Y else 0)
      ≤ ∑ p ∈ (range (J + 1)) ×ˢ (Ico k₀ (J + 2)), μ ^ (2 * (p.1 + p.2)) * hn w :=
        Finset.sum_le_sum hgroup
    _ = (∑ p ∈ (range (J + 1)) ×ˢ (Ico k₀ (J + 2)), μ ^ (2 * (p.1 + p.2))) * hn w := by
        rw [Finset.sum_mul]
    _ ≤ 4 * μ ^ (2 * k₀) * hn w :=
        mul_le_mul_of_nonneg_right (leak_sum_le hμ0.le hμ J k₀) (hn_nonneg _)

/-- **Step 4** of the proof of prop:block: `‖(1-P) 𝒯 P_i w‖ ≤ 4√r λ^{J+1-i} ‖w‖`, `λ = μ²`. -/
theorem leak [Nonempty n] (J i : ℕ) (hiJ : i ≤ J) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2)
    (hκ : F.kap (4 * (J + 1)) * Real.sqrt (((J + 1 : ℕ) : ℝ) * r) ≤ μ ^ 2)
    {w : Matrix ι ι ℂ} (hw : F.V.Comm w) :
    hn (F.chan univ (F.Pi i w) - F.PSset (small r J) (F.chan univ (F.Pi i w)))
      ≤ Real.sqrt r * (4 * μ ^ (2 * (J + 1 - i))) * hn w := by
  have hsq := F.hn_sq_one_sub_P J (F.chan univ (F.Pi i w))
  have hb : ∀ k ∈ range r, hn (F.Q J k (F.chan univ (F.Pi i w))) ^ 2
      ≤ (4 * μ ^ (2 * (J + 1 - i)) * hn w) ^ 2 := fun k hk =>
    pow_le_pow_left₀ (hn_nonneg _) (F.leak_k J i k (mem_range.mp hk) hiJ hμ0 hμ hκ hw) 2
  apply hn_le_of_sq_le (by positivity)
  rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
  calc ∑ k ∈ range r, hn (F.Q J k (F.chan univ (F.Pi i w))) ^ 2
      ≤ ∑ k ∈ range r, (4 * μ ^ (2 * (J + 1 - i)) * hn w) ^ 2 := Finset.sum_le_sum hb
    _ = (r : ℝ) * ((4 * μ ^ (2 * (J + 1 - i))) ^ 2 * hn w ^ 2) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring

end Frame

end Kpz.CurrentBound
