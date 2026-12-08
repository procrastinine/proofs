import Kpz.CurrentBound.Frame

/-!
# The occupied-set projections and the compressed channel (Steps 1 and 3 of prop:block)

* `PS_symm`, `PS_PS`, `sum_PS`, `hn_sq_PS`: `(P_S)` is a resolution of the identity by mutually
  orthogonal orthogonal projections.
* `card_pairs_le`: given `S`, at most `|S|^a r^b` sets `T` have `|S∖T| = a`, `|T∖S| = b`.
* `offdiag_bound`: eq:block-ab via lem:schur: one `(a,b)`-group of blocks has norm
  at most `w q^{a+b}` when `κ(K) √(N r) ≤ q`.
* `step3` (Step 3 of the proof of prop:block): `‖L_ν z - c P z‖ ≤ (r c(2J) + ε₂ + 8μ)‖z‖` on the adjoint
  component, for the compressed channel `L = P𝒯P` (`ν = 1`) and its conjugate `ΛLΛ⁻¹` (`ν = μ`).
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.CurrentBound

open Kpz.Lax

/-! ### Counting -/

lemma card_pairs_le {r : ℕ} (S : Finset (Fin r)) (a b : ℕ) :
    (univ.filter (fun T : Finset (Fin r) => (S \ T).card = a ∧ (T \ S).card = b)).card
      ≤ S.card ^ a * r ^ b := by
  classical
  have hmap : Set.MapsTo (fun T : Finset (Fin r) => (S \ T, T \ S))
      (univ.filter (fun T : Finset (Fin r) => (S \ T).card = a ∧ (T \ S).card = b) : Set _)
      ((S.powersetCard a ×ˢ (univ : Finset (Fin r)).powersetCard b : Finset _) : Set _) := by
    intro T hT
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hT
    simp only [mem_coe, mem_product, mem_powersetCard]
    exact ⟨⟨sdiff_subset, hT.1⟩, ⟨subset_univ _, hT.2⟩⟩
  have hinj : Set.InjOn (fun T : Finset (Fin r) => (S \ T, T \ S))
      (univ.filter (fun T : Finset (Fin r) => (S \ T).card = a ∧ (T \ S).card = b) : Set _) := by
    intro T _ T' _ h
    simp only [Prod.mk.injEq] at h
    ext x
    constructor
    · intro hx
      by_cases hS : x ∈ S
      · by_contra hx'
        have : x ∈ S \ T' := mem_sdiff.mpr ⟨hS, hx'⟩
        rw [← h.1] at this
        exact (mem_sdiff.mp this).2 hx
      · have : x ∈ T \ S := mem_sdiff.mpr ⟨hx, hS⟩
        rw [h.2] at this
        exact (mem_sdiff.mp this).1
    · intro hx
      by_cases hS : x ∈ S
      · by_contra hx'
        have : x ∈ S \ T := mem_sdiff.mpr ⟨hS, hx'⟩
        rw [h.1] at this
        exact (mem_sdiff.mp this).2 hx
      · have : x ∈ T' \ S := mem_sdiff.mpr ⟨hx, hS⟩
        rw [← h.2] at this
        exact (mem_sdiff.mp this).1
  refine (card_le_card_of_injOn _ hmap hinj).trans ?_
  rw [card_product, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)

lemma card_symmDiff_eq {r : ℕ} (S T : Finset (Fin r)) :
    (symmDiff S T).card = (S \ T).card + (T \ S).card := by
  rw [symmDiff_def, sup_eq_union, card_union_of_disjoint disjoint_sdiff_sdiff]

/-- Splitting a double sum over pairs of patterns into the diagonal and the `(a,b)` groups. -/
lemma sum_decomp {r : ℕ} {M : Type*} [AddCommMonoid M] (𝒮 : Finset (Finset (Fin r))) (N : ℕ)
    (hN : ∀ S ∈ 𝒮, S.card ≤ N) (f : Finset (Fin r) → Finset (Fin r) → M) :
    ∑ T ∈ 𝒮, ∑ S ∈ 𝒮, f T S = ∑ S ∈ 𝒮, f S S
      + ∑ p ∈ ((range (N + 1)) ×ˢ (range (N + 1))).erase (0, 0),
          ∑ T ∈ 𝒮, ∑ S ∈ 𝒮, if (S \ T).card = p.1 ∧ (T \ S).card = p.2 then f T S else 0 := by
  have key : ∀ T ∈ 𝒮, ∀ S ∈ 𝒮, f T S = (if S = T then f T S else 0)
      + ∑ p ∈ ((range (N + 1)) ×ˢ (range (N + 1))).erase (0, 0),
          (if (S \ T).card = p.1 ∧ (T \ S).card = p.2 then f T S else 0) := by
    intro T hT S hS
    have h1 : ∀ p : ℕ × ℕ, ((S \ T).card = p.1 ∧ (T \ S).card = p.2)
        ↔ ((S \ T).card, (T \ S).card) = p := by
      intro p; constructor
      · rintro ⟨h1, h2⟩; ext <;> simp [h1, h2]
      · intro h; subst h; exact ⟨rfl, rfl⟩
    simp_rw [h1]
    rw [Finset.sum_ite_eq]
    have hbox : ((S \ T).card, (T \ S).card) ∈ (range (N + 1)) ×ˢ (range (N + 1)) := by
      simp only [mem_product, mem_range]
      exact ⟨Nat.lt_succ_of_le ((card_le_card sdiff_subset).trans (hN S hS)),
        Nat.lt_succ_of_le ((card_le_card sdiff_subset).trans (hN T hT))⟩
    have hz : ((S \ T).card, (T \ S).card) = (0, 0) ↔ S = T := by
      simp only [Prod.mk.injEq, card_eq_zero, sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Subset.antisymm h.1 h.2, fun h => ⟨h ▸ Subset.rfl, h ▸ Subset.rfl⟩⟩
    by_cases hST : S = T
    · rw [if_pos hST, if_neg]
      · simp
      · rw [mem_erase, not_and_or, not_not]; left; exact hz.mpr hST
    · rw [if_neg hST, if_pos]
      · simp
      · rw [mem_erase]; exact ⟨fun h => hST (hz.mp h), hbox⟩
  rw [Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl (key T hT)]
  simp only [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S hS => by rw [Finset.sum_ite_eq, if_pos hS]
  · rw [Finset.sum_congr rfl fun T _ => Finset.sum_comm]
    exact Finset.sum_comm

lemma geom_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < 1) (N : ℕ) :
    ∑ a ∈ range N, μ ^ a ≤ 1 / (1 - μ) := by
  rw [geom_sum_eq (ne_of_lt hμ)]
  have h1 : (0 : ℝ) < 1 - μ := by linarith
  have e : (μ ^ N - 1) / (μ - 1) = (1 - μ ^ N) / (1 - μ) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [e]
  apply div_le_div_of_nonneg_right _ h1.le
  linarith [pow_nonneg hμ0 N]

lemma offdiag_sum_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) (N : ℕ) :
    ∑ p ∈ ((range (N + 1)) ×ˢ (range (N + 1))).erase (0, 0), μ ^ (p.1 + p.2) ≤ 8 * μ := by
  have hbox : ∑ p ∈ (range (N + 1)) ×ˢ (range (N + 1)), μ ^ (p.1 + p.2)
      = (∑ a ∈ range (N + 1), μ ^ a) * (∑ b ∈ range (N + 1), μ ^ b) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    simp only [pow_add]
  have h0 : ((0 : ℕ), (0 : ℕ)) ∈ (range (N + 1)) ×ˢ (range (N + 1)) := by simp
  have hsplit := Finset.add_sum_erase _ (fun p : ℕ × ℕ => μ ^ (p.1 + p.2)) h0
  simp only [add_zero, pow_zero] at hsplit
  have hg := geom_le hμ0 (by linarith) (N + 1)
  have h1 : (0 : ℝ) < 1 - μ := by linarith
  have hg' : ∑ a ∈ range (N + 1), μ ^ a ≤ 1 + 2 * μ := by
    refine hg.trans ?_
    rw [div_le_iff₀ h1]; nlinarith
  have hg0 : 0 ≤ ∑ a ∈ range (N + 1), μ ^ a := Finset.sum_nonneg fun _ _ => pow_nonneg hμ0 _
  have hprod : (∑ a ∈ range (N + 1), μ ^ a) * (∑ b ∈ range (N + 1), μ ^ b)
      ≤ (1 + 2 * μ) * (1 + 2 * μ) := mul_le_mul hg' hg' hg0 (by positivity)
  nlinarith

namespace Frame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d r : ℕ} {n : Type*} [Fintype n]
  [DecidableEq n]
variable (F : Frame ι d r n) [NeZero d]

/-! ### The projections `P_S` -/

lemma pi_symm (S : Finset (Fin r)) (j : Fin r) (X Y : Matrix ι ι ℂ) :
    trace ((F.pi S j X)ᴴ * Y) = trace (Xᴴ * F.pi S j Y) := by
  have h := (F.U j).trace_conjTranspose_ptr (star_U (F.hU j)) X Y
  rw [pi_apply, pi_apply]; split_ifs
  · rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, h]
  · exact h.symm

lemma PSl_symm (S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) (X Y : Matrix ι ι ℂ),
      trace ((F.PSl S l X)ᴴ * Y) = trace (Xᴴ * F.PSl S l Y)
  | [], _, _ => rfl
  | j :: l, X, Y => by rw [PSl_cons, PSl_cons, F.pi_symm, PSl_symm S l, F.pi_PSl]

lemma pi_pi_self (A B : Finset (Fin r)) (j : Fin r) (Y : Matrix ι ι ℂ) :
    F.pi A j (F.pi B j Y) = if (j ∈ A ↔ j ∈ B) then F.pi A j Y else 0 := by
  simp only [pi_apply]
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B
  · simp [hA, hB, MU.ptr_sub, (F.U j).ptr_ptr]
  · simp [hA, hB, MU.ptr_sub, (F.U j).ptr_ptr]
  · simp [hA, hB, MU.ptr_sub, (F.U j).ptr_ptr]
  · simp [hA, hB, (F.U j).ptr_ptr]

lemma PSl_PSl (A B : Finset (Fin r)) :
    ∀ (l : List (Fin r)) (Y : Matrix ι ι ℂ),
      F.PSl A l (F.PSl B l Y) = if (∀ j ∈ l, (j ∈ A ↔ j ∈ B)) then F.PSl A l Y else 0
  | [], Y => by simp
  | j :: l, Y => by
    rw [PSl_cons, PSl_cons, ← F.pi_PSl B j A l, F.pi_pi_self, PSl_PSl A B l]
    by_cases h1 : (j ∈ A ↔ j ∈ B) <;> by_cases h2 : ∀ k ∈ l, (k ∈ A ↔ k ∈ B)
    · rw [if_pos h1, if_pos h2, if_pos, PSl_cons]
      intro k hk; rcases List.mem_cons.mp hk with rfl | hk; exacts [h1, h2 k hk]
    · rw [if_pos h1, if_neg h2, if_neg, map_zero]
      intro h; exact h2 fun k hk => h k (List.mem_cons_of_mem _ hk)
    · rw [if_neg h1, if_neg]
      intro h; exact h1 (h j List.mem_cons_self)
    · rw [if_neg h1, if_neg]
      intro h; exact h1 (h j List.mem_cons_self)

lemma PSl_congr {A B : Finset (Fin r)} :
    ∀ (l : List (Fin r)), (∀ j ∈ l, (j ∈ A ↔ j ∈ B)) → ∀ Y, F.PSl A l Y = F.PSl B l Y
  | [], _, _ => rfl
  | j :: l, h, Y => by
    rw [PSl_cons, PSl_cons, PSl_congr l (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    have hj := h j List.mem_cons_self
    simp only [pi_apply, hj]

lemma sum_PSl : ∀ (l : List (Fin r)), l.Nodup → ∀ Y : Matrix ι ι ℂ,
    ∑ S ∈ l.toFinset.powerset, F.PSl S l Y = Y
  | [], _, Y => by simp
  | j :: l, hl, Y => by
    rw [List.nodup_cons] at hl
    have hj : j ∉ l.toFinset := by simpa using hl.1
    rw [List.toFinset_cons, Finset.sum_powerset_insert hj]
    have h1 : ∀ S ∈ l.toFinset.powerset, F.PSl S (j :: l) Y = (F.U j).ptr (F.PSl S l Y) := by
      intro S hS
      have : j ∉ S := fun h => hj (mem_powerset.mp hS h)
      rw [PSl_cons, pi_apply, if_neg this]
    have h2 : ∀ S ∈ l.toFinset.powerset, F.PSl (insert j S) (j :: l) Y
        = F.PSl S l Y - (F.U j).ptr (F.PSl S l Y) := by
      intro S _
      rw [PSl_cons, pi_apply, if_pos (mem_insert_self j S)]
      rw [F.PSl_congr (A := insert j S) (B := S) l (fun k hk => by
        rw [mem_insert]; constructor
        · rintro (rfl | h); exacts [absurd hk hl.1, h]
        · exact Or.inr)]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_add_distrib]
    simp only [add_sub_cancel]
    exact sum_PSl l hl.2 Y

lemma PS_symm (S : Finset (Fin r)) (X Y : Matrix ι ι ℂ) :
    trace ((F.PS S X)ᴴ * Y) = trace (Xᴴ * F.PS S Y) := F.PSl_symm S _ X Y

lemma PS_PS (A B : Finset (Fin r)) (Y : Matrix ι ι ℂ) :
    F.PS A (F.PS B Y) = if A = B then F.PS A Y else 0 := by
  unfold PS
  rw [F.PSl_PSl]
  congr 1
  apply propext
  constructor
  · intro h; ext j; exact h j (mem_lI j)
  · rintro rfl j _; exact Iff.rfl

lemma PS_idem (S : Finset (Fin r)) (Y : Matrix ι ι ℂ) : F.PS S (F.PS S Y) = F.PS S Y := by
  rw [F.PS_PS, if_pos rfl]

lemma sum_PS (Y : Matrix ι ι ℂ) : ∑ S, F.PS S Y = Y := by
  have h := F.sum_PSl (lI r) (lI_nodup r) Y
  have hu : (lI r).toFinset = univ := by ext j; simp [mem_lI]
  rw [hu, Finset.powerset_univ] at h
  exact h

lemma trace_PS_PS {A B : Finset (Fin r)} (h : A ≠ B) (X Y : Matrix ι ι ℂ) :
    trace ((F.PS A X)ᴴ * F.PS B Y) = 0 := by
  rw [F.PS_symm, F.PS_PS, if_neg h, Matrix.mul_zero, trace_zero]

lemma hn_sq_PS (Y : Matrix ι ι ℂ) : hn Y ^ 2 = ∑ S, hn (F.PS S Y) ^ 2 := by
  conv_lhs => rw [← F.sum_PS Y]
  exact hn_sum_sq_orth _ _ fun S _ S' _ h => F.trace_PS_PS h Y Y

lemma hn_PS_le (S : Finset (Fin r)) (Y : Matrix ι ι ℂ) : hn (F.PS S Y) ≤ hn Y :=
  F.hn_PSl_le S _ Y

lemma pi_PSl_self (S : Finset (Fin r)) (j : Fin r) :
    ∀ (l : List (Fin r)), j ∈ l → ∀ Y : Matrix ι ι ℂ, F.pi S j (F.PSl S l Y) = F.PSl S l Y
  | [], h, _ => by simp at h
  | k :: l, h, Y => by
    rw [PSl_cons]
    by_cases hjk : j = k
    · subst hjk; rw [F.pi_pi_self, if_pos Iff.rfl]
    · rw [F.pi_pi, pi_PSl_self S j l ((List.mem_cons.mp h).resolve_left hjk)]

/-- Off `S`, `P_S Y` commutes with the site units. -/
lemma UComm_PS {S : Finset (Fin r)} {j : Fin r} (hj : j ∉ S) (Y : Matrix ι ι ℂ) :
    (F.U j).Comm (F.PS S Y) := by
  have h := F.pi_PSl_self S j (lI r) (mem_lI j) Y
  rw [pi_apply, if_neg hj] at h
  show (F.U j).Comm (F.PSl S (lI r) Y)
  rw [← h]
  exact (F.U j).comm_ptr _

/-- `Σ_{S ∈ 𝒮} P_S`. -/
def PSset (𝒮 : Finset (Finset (Fin r))) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ := ∑ S ∈ 𝒮, F.PS S Y

lemma PS_PSset (S : Finset (Fin r)) (𝒮 : Finset (Finset (Fin r))) (Y : Matrix ι ι ℂ) :
    F.PS S (F.PSset 𝒮 Y) = if S ∈ 𝒮 then F.PS S Y else 0 := by
  unfold PSset
  rw [map_sum]
  simp_rw [F.PS_PS]
  rw [Finset.sum_ite_eq]

lemma hn_sq_PSset (𝒮 : Finset (Finset (Fin r))) (Y : Matrix ι ι ℂ) :
    hn (F.PSset 𝒮 Y) ^ 2 = ∑ S ∈ 𝒮, hn (F.PS S Y) ^ 2 :=
  hn_sum_sq_orth _ _ fun S _ S' _ h => F.trace_PS_PS h Y Y

lemma hn_PSset_le (𝒮 : Finset (Finset (Fin r))) (Y : Matrix ι ι ℂ) :
    hn (F.PSset 𝒮 Y) ≤ hn Y := by
  have h1 := F.hn_sq_PSset 𝒮 Y
  have h2 := F.hn_sq_PS Y
  have : hn (F.PSset 𝒮 Y) ^ 2 ≤ hn Y ^ 2 := by
    rw [h1, h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  exact (pow_le_pow_iff_left₀ (hn_nonneg _) (hn_nonneg _) two_ne_zero).mp this

lemma VComm_pi {Y : Matrix ι ι ℂ} (hY : F.V.Comm Y) (S : Finset (Fin r)) (j : Fin r) :
    F.V.Comm (F.pi S j Y) := by
  rw [pi_apply]; split_ifs
  · exact F.V.comm_sub hY (F.V.comm_ptr_of_comm (F.U j) (F.hVU j) hY)
  · exact F.V.comm_ptr_of_comm (F.U j) (F.hVU j) hY

lemma VComm_PSl (S : Finset (Fin r)) :
    ∀ (l : List (Fin r)) {Y : Matrix ι ι ℂ}, F.V.Comm Y → F.V.Comm (F.PSl S l Y)
  | [], _, hY => hY
  | j :: l, _, hY => by rw [PSl_cons]; exact F.VComm_pi (VComm_PSl S l hY) S j

lemma deg0_of_VComm {Y : Matrix ι ι ℂ} (hY : F.V.Comm Y) : Y ∈ F.deg 0 := F.deg_zero Y hY

/-! ### One `(a,b)`-group of blocks (eq:block-ab) -/

/-- The block `P_T 𝒯 P_S`. -/
def B (T S : Finset (Fin r)) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  F.PS T (F.chan univ (F.PS S Y))

lemma B_PS (T S : Finset (Fin r)) (Y : Matrix ι ι ℂ) : F.B T S (F.PS S Y) = F.B T S Y := by
  unfold B; rw [F.PS_idem]

theorem offdiag_bound [Nonempty n] (𝒮 : Finset (Finset (Fin r))) (N K : ℕ)
    (hN : ∀ S ∈ 𝒮, S.card ≤ N) (hK : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, 2 * (S ∪ T).card ≤ K)
    (q : ℝ) (hq : F.kap K * Real.sqrt ((N : ℝ) * r) ≤ q)
    (wf : Finset (Fin r) → Finset (Fin r) → ℝ) (w : ℝ) (hw : 0 ≤ w) (a b : ℕ)
    (hwf : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, (S \ T).card = a ∧ (T \ S).card = b → wf S T = w)
    {Y : Matrix ι ι ℂ} (hY : F.V.Comm Y) :
    hn (∑ T ∈ 𝒮, ∑ S ∈ 𝒮, if (S \ T).card = a ∧ (T \ S).card = b
        then ((wf S T : ℝ) : ℂ) • F.B T S Y else 0) ≤ w * q ^ (a + b) * hn Y := by
  set κ := F.kap K with hκdef
  have hκ0 : 0 ≤ κ := F.kap_nonneg _
  let c : Finset (Fin r) → Finset (Fin r) → Prop :=
    fun T S => S ∈ 𝒮 ∧ T ∈ 𝒮 ∧ ((S \ T).card = a ∧ (T \ S).card = b)
  let y : Finset (Fin r) → Finset (Fin r) → Matrix ι ι ℂ := fun T S =>
    if c T S then ((w : ℝ) : ℂ) • F.B T S Y else 0
  let M : Finset (Fin r) → Finset (Fin r) → ℝ := fun T S => if c T S then w * κ ^ (a + b) else 0
  have hsum : (∑ T ∈ 𝒮, ∑ S ∈ 𝒮, if (S \ T).card = a ∧ (T \ S).card = b
        then ((wf S T : ℝ) : ℂ) • F.B T S Y else 0) = ∑ T, ∑ S, y T S := by
    rw [← Finset.sum_subset (subset_univ 𝒮)]
    · refine Finset.sum_congr rfl fun T hT => ?_
      rw [← Finset.sum_subset (subset_univ 𝒮)]
      · refine Finset.sum_congr rfl fun S hS => ?_
        simp only [y, c]
        by_cases h : (S \ T).card = a ∧ (T \ S).card = b
        · rw [if_pos h, if_pos ⟨hS, hT, h⟩, hwf S hS T hT h]
        · rw [if_neg h, if_neg (fun h' => h h'.2.2)]
      · intro S _ hS; simp only [y, c]; rw [if_neg (fun h => hS h.1)]
    · intro T _ hT
      refine Finset.sum_eq_zero fun S _ => ?_
      simp only [y, c]; rw [if_neg (fun h => hT h.2.1)]
  rw [hsum]
  have hM0 : ∀ T S, 0 ≤ M T S := fun T S => by
    simp only [M]; split_ifs
    · exact mul_nonneg hw (pow_nonneg hκ0 _)
    · exact le_rfl
  have hy : ∀ T S, hn (y T S) ≤ M T S * hn (F.PS S Y) := by
    intro T S
    simp only [y, M]
    split_ifs with h
    · obtain ⟨hS, hT, hab⟩ := h
      rw [hn_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, ← F.B_PS, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hw
      have hb := F.block_bound univ T S (Y := F.PS S Y)
        (F.deg0_of_VComm (F.VComm_PSl S (lI r) hY)) (hK S hS T hT)
      unfold B
      rw [card_symmDiff_eq, hab.1, hab.2] at hb
      exact hb
    · simp [hn]
  set A := w * κ ^ (a + b) * ((N : ℝ) ^ a * (r : ℝ) ^ b)
  set Bc := w * κ ^ (a + b) * ((N : ℝ) ^ b * (r : ℝ) ^ a)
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
              w * κ ^ (a + b) := by
            apply Finset.sum_le_sum; intro T _
            simp only [M]; split_ifs
            · exact le_rfl
            · exact mul_nonneg hw (pow_nonneg hκ0 _)
        _ ≤ A := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp only [A]
            rw [mul_comm]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hw (pow_nonneg hκ0 _))
            have h1 : ((S.card ^ a * r ^ b : ℕ) : ℝ) ≤ (N : ℝ) ^ a * (r : ℝ) ^ b := by
              push_cast
              gcongr
              exact_mod_cast hN S hS
            exact (Nat.cast_le.mpr hcount).trans h1
    · have : ∀ T, M T S = 0 := fun T => by simp only [M, c]; rw [if_neg (fun h => hS h.1)]
      simp only [this, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg hw (pow_nonneg hκ0 _)) (by positivity)
  have hB : ∀ T, ∑ S, M T S ≤ Bc := by
    intro T
    by_cases hT : T ∈ 𝒮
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
              w * κ ^ (a + b) := by
            apply Finset.sum_le_sum; intro S _
            simp only [M]; split_ifs
            · exact le_rfl
            · exact mul_nonneg hw (pow_nonneg hκ0 _)
        _ ≤ Bc := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp only [Bc]
            rw [mul_comm]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hw (pow_nonneg hκ0 _))
            have h1 : ((T.card ^ b * r ^ a : ℕ) : ℝ) ≤ (N : ℝ) ^ b * (r : ℝ) ^ a := by
              push_cast
              gcongr
              exact_mod_cast hN T hT
            exact (Nat.cast_le.mpr hcount).trans h1
    · have : ∀ S, M T S = 0 := fun S => by simp only [M, c]; rw [if_neg (fun h => hT h.2.1)]
      simp only [this, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg hw (pow_nonneg hκ0 _)) (by positivity)
  have horth : ∀ T T', T ≠ T' → trace ((∑ S, y T S)ᴴ * ∑ S, y T' S) = 0 := by
    intro T T' hTT'
    have e : ∀ T, ∑ S, y T S = F.PS T (∑ S, if c T S then ((w : ℝ) : ℂ) •
        F.chan univ (F.PS S Y) else 0) := by
      intro T
      rw [map_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [y, B]
      split_ifs <;> simp
    rw [e T, e T', F.trace_PS_PS hTT']
  have hB0 : 0 ≤ Bc := mul_nonneg (mul_nonneg hw (pow_nonneg hκ0 _)) (by positivity)
  have hschur := schur_hn (fun S => hn (F.PS S Y)) y M A Bc hB0 hM0 hy hA hB horth
  rw [← F.hn_sq_PS Y] at hschur
  apply hn_le_of_sq_le (by have : 0 ≤ q := le_trans (by positivity) hq; positivity)
  refine hschur.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  -- `A * Bc = (w (κ √(N r))^{a+b})² ≤ (w q^{a+b})²`
  have hNr : (0 : ℝ) ≤ (N : ℝ) * r := by positivity
  have hAB : A * Bc = (w * (κ * Real.sqrt ((N : ℝ) * r)) ^ (a + b)) ^ 2 := by
    have hs : (Real.sqrt ((N : ℝ) * r) ^ (a + b)) ^ 2
        = (N : ℝ) ^ a * (r : ℝ) ^ b * ((N : ℝ) ^ b * (r : ℝ) ^ a) := by
      rw [← pow_mul, mul_comm (a + b) 2, pow_mul, Real.sq_sqrt hNr, mul_pow, pow_add, pow_add]
      ring
    rw [mul_pow, mul_pow, mul_pow, hs]
    simp only [A, Bc]; ring
  rw [hAB]
  have h0 : 0 ≤ κ * Real.sqrt ((N : ℝ) * r) := by positivity
  have := pow_le_pow_left₀ h0 hq (a + b)
  have h1 : w * (κ * Real.sqrt ((N : ℝ) * r)) ^ (a + b) ≤ w * q ^ (a + b) :=
    mul_le_mul_of_nonneg_left this hw
  exact pow_le_pow_left₀ (by positivity) h1 2

end Frame

end Kpz.CurrentBound
