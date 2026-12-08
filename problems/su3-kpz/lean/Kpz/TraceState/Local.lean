import Kpz.Singlet.Evolve

/-! # Local operators on a finite chain and the trace state

For the chain of `L` sites with configurations `Config d L = Fin L → Fin d` and a set of sites
`S`, an operator `A` acts on `S` (`IsLoc S A`) if its matrix element `⟨w|A|w'⟩` vanishes unless `w`
and `w'` agree off `S`, and otherwise depends only on the letters of `w` and `w'` in `S`. This is
the finite-volume form of the local algebra `𝔄_S` used in sec:singlet-gauss.

* The operators acting on `S` form a closed subalgebra (`locAlg`), stable under `ᴴ`, so it
  contains `e^{iX}` for every `X` in it (`IsLoc.exp`, `IsLoc.expI`); enlarging `S` keeps
  locality (`IsLoc.mono`).
* Operators acting on disjoint sets commute (`IsLoc.commute`).
* The normalized trace `τ(A) = tr A / d^L` is a product state: `τ(AB) = τ(A)τ(B)` for operators
  acting on disjoint sets (`tau_mul_of_disjoint`), and `τ(∏ A_i) = ∏ τ(A_i)` for finitely many
  operators acting on pairwise disjoint sets (`tau_prod_of_disjoint`). -/

noncomputable section
open Matrix Finset

namespace Kpz.TraceState

open Kpz.Singlet (Op Config)

variable {d L : ℕ}

/-- `A` acts only on the sites in `S`. -/
def IsLoc (S : Finset (Fin L)) (A : Op d L) : Prop :=
  (∀ w w' : Config d L, (∃ k ∉ S, w k ≠ w' k) → A w w' = 0) ∧
  (∀ w w' u u' : Config d L, (∀ k ∈ S, w k = u k) → (∀ k ∈ S, w' k = u' k) →
    (∀ k ∉ S, w k = w' k) → (∀ k ∉ S, u k = u' k) → A w w' = A u u')

/-- The configuration with the letters of `x` on `S` and those of `y` elsewhere. -/
def glue (S : Finset (Fin L)) (x y : Config d L) : Config d L := fun k => if k ∈ S then x k else y k

theorem glue_of_mem {S : Finset (Fin L)} {x y : Config d L} {k : Fin L} (h : k ∈ S) :
    glue S x y k = x k := if_pos h

theorem glue_of_not_mem {S : Finset (Fin L)} {x y : Config d L} {k : Fin L} (h : k ∉ S) :
    glue S x y k = y k := if_neg h

theorem IsLoc.eq_zero {S : Finset (Fin L)} {A : Op d L} (hA : IsLoc S A) {w w' : Config d L}
    {k : Fin L} (hk : k ∉ S) (h : w k ≠ w' k) : A w w' = 0 :=
  hA.1 w w' ⟨k, hk, h⟩

theorem IsLoc.agree {S : Finset (Fin L)} {A : Op d L} (hA : IsLoc S A) {w w' : Config d L}
    (h : A w w' ≠ 0) : ∀ k ∉ S, w k = w' k := by
  intro k hk; by_contra h'; exact h (hA.eq_zero hk h')

theorem IsLoc.mono {S T : Finset (Fin L)} {A : Op d L} (hA : IsLoc S A) (hST : S ⊆ T) :
    IsLoc T A := by
  refine ⟨fun w w' ⟨k, hk, h⟩ => hA.eq_zero (fun h' => hk (hST h')) h, ?_⟩
  intro w w' u u' h1 h2 h3 h4
  by_cases h : ∀ k ∉ S, w k = w' k
  · refine hA.2 w w' u u' (fun k hk => h1 k (hST hk)) (fun k hk => h2 k (hST hk)) h ?_
    intro k hk
    by_cases hkT : k ∈ T
    · rw [← h1 k hkT, ← h2 k hkT]; exact h k hk
    · exact h4 k hkT
  · push_neg at h
    obtain ⟨k, hk, hne⟩ := h
    have hkT : k ∈ T := by by_contra hkT; exact hne (h3 k hkT)
    rw [hA.eq_zero hk hne, hA.eq_zero hk (by rw [← h1 k hkT, ← h2 k hkT]; exact hne)]

theorem isLoc_zero (S : Finset (Fin L)) : IsLoc S (0 : Op d L) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem isLoc_one (S : Finset (Fin L)) : IsLoc S (1 : Op d L) := by
  refine ⟨fun w w' ⟨k, _, h⟩ => ?_, fun w w' u u' h1 h2 h3 h4 => ?_⟩
  · rw [Matrix.one_apply_ne]; intro e; exact h (by rw [e])
  · by_cases e : w = w'
    · subst e
      have : u = u' := funext fun k => by
        by_cases hk : k ∈ S
        · rw [← h1 k hk, ← h2 k hk]
        · exact h4 k hk
      subst this; simp
    · have e' : u ≠ u' := fun e' => e (funext fun k => by
        by_cases hk : k ∈ S
        · rw [h1 k hk, h2 k hk, e']
        · exact h3 k hk)
      rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e']

theorem IsLoc.add {S : Finset (Fin L)} {A B : Op d L} (hA : IsLoc S A) (hB : IsLoc S B) :
    IsLoc S (A + B) := by
  refine ⟨fun w w' h => ?_, fun w w' u u' h1 h2 h3 h4 => ?_⟩
  · simp [hA.1 w w' h, hB.1 w w' h]
  · simp only [Matrix.add_apply]; rw [hA.2 w w' u u' h1 h2 h3 h4, hB.2 w w' u u' h1 h2 h3 h4]

theorem IsLoc.smul {S : Finset (Fin L)} {A : Op d L} (hA : IsLoc S A) (c : ℂ) :
    IsLoc S (c • A) := by
  refine ⟨fun w w' h => ?_, fun w w' u u' h1 h2 h3 h4 => ?_⟩
  · simp [hA.1 w w' h]
  · simp only [Matrix.smul_apply]; rw [hA.2 w w' u u' h1 h2 h3 h4]

theorem IsLoc.neg {S : Finset (Fin L)} {A : Op d L} (hA : IsLoc S A) : IsLoc S (-A) := by
  simpa using hA.smul (-1)

theorem IsLoc.sub {S : Finset (Fin L)} {A B : Op d L} (hA : IsLoc S A) (hB : IsLoc S B) :
    IsLoc S (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

theorem IsLoc.conjTranspose {S : Finset (Fin L)} {A : Op d L} (hA : IsLoc S A) : IsLoc S Aᴴ := by
  refine ⟨fun w w' ⟨k, hk, h⟩ => ?_, fun w w' u u' h1 h2 h3 h4 => ?_⟩
  · simp only [Matrix.conjTranspose_apply]
    rw [hA.eq_zero hk (Ne.symm h), star_zero]
  · simp only [Matrix.conjTranspose_apply]
    rw [hA.2 w' w u' u h2 h1 (fun k hk => (h3 k hk).symm) (fun k hk => (h4 k hk).symm)]

/-- Products of operators acting on `S` act on `S`. -/
theorem IsLoc.mul {S : Finset (Fin L)} {A B : Op d L} (hA : IsLoc S A) (hB : IsLoc S B) :
    IsLoc S (A * B) := by
  refine ⟨fun w w'' ⟨k, hk, h⟩ => ?_, fun w w'' u u'' h1 h2 h3 h4 => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w' _ => ?_
    by_cases ha : A w w' = 0
    · rw [ha, zero_mul]
    · have e := hA.agree ha k hk
      rw [hB.eq_zero hk (by rw [← e]; exact h), mul_zero]
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_bij_ne_zero (fun w' _ _ => glue S w' u) (fun _ _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro a _ ha b _ hb hab
      have ea := hA.agree (left_ne_zero_of_mul ha)
      have eb := hA.agree (left_ne_zero_of_mul hb)
      funext k
      by_cases hk : k ∈ S
      · have := congrFun hab k; rwa [glue_of_mem hk, glue_of_mem hk] at this
      · rw [← ea k hk, ← eb k hk]
    · intro u' _ hu'
      have eu := hA.agree (left_ne_zero_of_mul hu')
      refine ⟨glue S u' w, Finset.mem_univ _, ?_, ?_⟩
      · intro h0
        apply hu'
        have hA' : A w (glue S u' w) = A u u' := hA.2 _ _ _ _ h1
          (fun k hk => by rw [glue_of_mem hk]) (fun k hk => by rw [glue_of_not_mem hk])
          (fun k hk => eu k hk)
        have hB' : B (glue S u' w) w'' = B u' u'' := hB.2 _ _ _ _
          (fun k hk => by rw [glue_of_mem hk]) h2
          (fun k hk => by rw [glue_of_not_mem hk]; exact h3 k hk)
          (fun k hk => by rw [← eu k hk]; exact h4 k hk)
        rw [← hA', ← hB']; exact h0
      · funext k
        by_cases hk : k ∈ S
        · rw [glue_of_mem hk, glue_of_mem hk]
        · rw [glue_of_not_mem hk, eu k hk]
    · intro w' _ hw'
      have ew := hA.agree (left_ne_zero_of_mul hw')
      have hA' : A w w' = A u (glue S w' u) := hA.2 _ _ _ _ h1
        (fun k hk => by rw [glue_of_mem hk]) ew (fun k hk => by rw [glue_of_not_mem hk])
      have hB' : B w' w'' = B (glue S w' u) u'' := hB.2 _ _ _ _
        (fun k hk => by rw [glue_of_mem hk]) h2
        (fun k hk => by rw [← ew k hk]; exact h3 k hk)
        (fun k hk => by rw [glue_of_not_mem hk]; exact h4 k hk)
      rw [hA', hB']

/-- The operators acting on `S`, as a subalgebra. -/
def locAlg (S : Finset (Fin L)) : Subalgebra ℂ (Op d L) where
  carrier := {A | IsLoc S A}
  mul_mem' := fun ha hb => IsLoc.mul ha hb
  add_mem' := fun ha hb => IsLoc.add ha hb
  algebraMap_mem' := fun c => by
    show IsLoc S (algebraMap ℂ (Op d L) c)
    rw [Algebra.algebraMap_eq_smul_one]; exact (isLoc_one S).smul c

theorem isClosed_locAlg (S : Finset (Fin L)) : IsClosed ((locAlg S : Subalgebra ℂ (Op d L)) : Set (Op d L)) := by
  have hc : ∀ w w' : Config d L, Continuous fun A : Op d L => A w w' :=
    fun w w' => (continuous_apply w').comp (continuous_apply w)
  have e : ((locAlg S : Subalgebra ℂ (Op d L)) : Set (Op d L)) =
      (⋂ (w : Config d L) (w' : Config d L) (_ : ∃ k ∉ S, w k ≠ w' k),
        {A : Op d L | A w w' = 0}) ∩
      (⋂ (w : Config d L) (w' : Config d L) (u : Config d L) (u' : Config d L)
        (_ : (∀ k ∈ S, w k = u k) ∧ (∀ k ∈ S, w' k = u' k) ∧
          (∀ k ∉ S, w k = w' k) ∧ (∀ k ∉ S, u k = u' k)),
        {A : Op d L | A w w' = A u u'}) := by
    ext A
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨fun w w' hw => h.1 w w' hw,
      fun w w' u u' hh => h.2 w w' u u' hh.1 hh.2.1 hh.2.2.1 hh.2.2.2⟩,
      fun h => ⟨fun w w' hw => h.1 w w' hw,
      fun w w' u u' h1 h2 h3 h4 => h.2 w w' u u' ⟨h1, h2, h3, h4⟩⟩⟩
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun w => isClosed_iInter fun w' => isClosed_iInter
    fun _ => isClosed_eq (hc w w') continuous_const) (isClosed_iInter fun w =>
    isClosed_iInter fun w' => isClosed_iInter fun u => isClosed_iInter fun u' =>
    isClosed_iInter fun _ => isClosed_eq (hc w w') (hc u u'))

theorem IsLoc.exp {S : Finset (Fin L)} {A : Op d L} (hA : IsLoc S A) :
    IsLoc S (NormedSpace.exp A) :=
  NormedSpace.exp_mem (R := ℂ) (s := locAlg S) (isClosed_locAlg S) hA

theorem IsLoc.expI {S : Finset (Fin L)} {A : Op d L} (hA : IsLoc S A) (t : ℝ) :
    IsLoc S (Kpz.Singlet.expI A t) := by
  unfold Kpz.Singlet.expI
  refine IsLoc.exp ?_
  rw [show (t • (Complex.I • A) : Op d L) = ((t : ℂ) * Complex.I) • A by
    rw [← smul_assoc, Complex.real_smul]]
  exact hA.smul _

theorem IsLoc.sum {S : Finset (Fin L)} {ι : Type*} (s : Finset ι) {A : ι → Op d L}
    (hA : ∀ i ∈ s, IsLoc S (A i)) : IsLoc S (∑ i ∈ s, A i) :=
  Subalgebra.sum_mem (locAlg S) hA

/-- The matrix element of a product of operators acting on disjoint sets. -/
theorem IsLoc.mul_apply_of_disjoint {S T : Finset (Fin L)} {A B : Op d L} (hA : IsLoc S A)
    (hB : IsLoc T B) (hST : Disjoint S T) (w w'' : Config d L) :
    (A * B) w w'' = A w (glue S w'' w) * B (glue S w'' w) w'' := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single _ (fun w' _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
  by_contra h0
  apply hne
  have ea := hA.agree (left_ne_zero_of_mul h0)
  have eb := hB.agree (right_ne_zero_of_mul h0)
  funext k
  by_cases hk : k ∈ S
  · rw [glue_of_mem hk]; exact eb k (Finset.disjoint_left.1 hST hk)
  · rw [glue_of_not_mem hk]; exact (ea k hk).symm

/-- Operators acting on disjoint sets commute. -/
theorem IsLoc.commute {S T : Finset (Fin L)} {A B : Op d L} (hA : IsLoc S A) (hB : IsLoc T B)
    (hST : Disjoint S T) : Commute A B := by
  ext w w''
  rw [hA.mul_apply_of_disjoint hB hST, hB.mul_apply_of_disjoint hA hST.symm]
  have hS : ∀ k ∈ S, k ∉ T := fun k hk => Finset.disjoint_left.1 hST hk
  have hT : ∀ k ∈ T, k ∉ S := fun k hk => Finset.disjoint_right.1 hST hk
  by_cases hc : ∀ k, k ∉ S → k ∉ T → w k = w'' k
  · have e1 : A w (glue S w'' w) = A (glue T w'' w) w'' := hA.2 _ _ _ _
      (fun k hk => by rw [glue_of_not_mem (hS k hk)]) (fun k hk => by rw [glue_of_mem hk])
      (fun k hk => by rw [glue_of_not_mem hk])
      (fun k hk => by
        by_cases hkT : k ∈ T
        · rw [glue_of_mem hkT]
        · rw [glue_of_not_mem hkT]; exact hc k hk hkT)
    have e2 : B (glue S w'' w) w'' = B w (glue T w'' w) := hB.2 _ _ _ _
      (fun k hk => by rw [glue_of_not_mem (hT k hk)]) (fun k hk => by rw [glue_of_mem hk])
      (fun k hk => by
        by_cases hkS : k ∈ S
        · rw [glue_of_mem hkS]
        · rw [glue_of_not_mem hkS]; exact hc k hkS hk)
      (fun k hk => by rw [glue_of_not_mem hk])
    rw [e1, e2, mul_comm]
  · push_neg at hc
    obtain ⟨k, hkS, hkT, hne⟩ := hc
    rw [hB.eq_zero (w := glue S w'' w) hkT (by rw [glue_of_not_mem hkS]; exact hne),
      hA.eq_zero (w := glue T w'' w) hkS (by rw [glue_of_not_mem hkT]; exact hne),
      mul_zero, mul_zero]

/-! ### The trace state -/

/-- The normalized trace `τ(A) = tr A / d^L`. -/
def tau (A : Op d L) : ℂ := trace A / (d : ℂ) ^ L

theorem tau_add (A B : Op d L) : tau (A + B) = tau A + tau B := by
  unfold tau; rw [Matrix.trace_add, add_div]

theorem tau_smul (c : ℂ) (A : Op d L) : tau (c • A) = c * tau A := by
  unfold tau; rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem tau_sub (A B : Op d L) : tau (A - B) = tau A - tau B := by
  unfold tau; rw [Matrix.trace_sub, sub_div]

theorem tau_one (hd : 0 < d) : tau (1 : Op d L) = 1 := by
  unfold tau
  rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  exact div_self (pow_ne_zero _ this)

theorem tau_mul_comm (A B : Op d L) : tau (A * B) = tau (B * A) := by
  unfold tau; rw [Matrix.trace_mul_comm]

theorem tau_sum {ι : Type*} (s : Finset ι) (A : ι → Op d L) :
    tau (∑ i ∈ s, A i) = ∑ i ∈ s, tau (A i) := by
  unfold tau; rw [Matrix.trace_sum, Finset.sum_div]

/-- The diagonal matrix elements of an operator acting on `S` depend only on the letters in `S`. -/
theorem IsLoc.diag_eq {S : Finset (Fin L)} {A : Op d L} (hA : IsLoc S A) {w u : Config d L}
    (h : ∀ k ∈ S, w k = u k) : A w w = A u u :=
  hA.2 w w u u h h (fun _ _ => rfl) (fun _ _ => rfl)

/-- Swapping the letters in `S` of two configurations. -/
def swapS (S : Finset (Fin L)) : Config d L × Config d L ≃ Config d L × Config d L where
  toFun p := (glue S p.1 p.2, glue S p.2 p.1)
  invFun p := (glue S p.1 p.2, glue S p.2 p.1)
  left_inv p := by
    ext k <;> simp only [glue] <;> split_ifs <;> rfl
  right_inv p := by
    ext k <;> simp only [glue] <;> split_ifs <;> rfl

/-- **Product state.** `τ(AB) = τ(A) τ(B)` for operators acting on disjoint sets. -/
theorem tau_mul_of_disjoint {S T : Finset (Fin L)} {A B : Op d L} (hA : IsLoc S A)
    (hB : IsLoc T B) (hST : Disjoint S T) : tau (A * B) = tau A * tau B := by
  have hd : ∀ w, (A * B) w w = A w w * B w w := by
    intro w
    rw [hA.mul_apply_of_disjoint hB hST]
    have : glue S w w = w := funext fun k => by simp [glue]
    rw [this]
  unfold tau Matrix.trace
  simp only [Matrix.diag_apply, hd]
  rw [div_mul_div_comm, ← pow_add, ← two_mul]
  have key : (∑ w : Config d L, A w w) * (∑ w : Config d L, B w w) =
      (d : ℂ) ^ L * ∑ w : Config d L, A w w * B w w := by
    rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type' (f := fun w u => A w w * B u u)]
    rw [← (swapS S).sum_comp]
    have hpt : ∀ p : Config d L × Config d L, A ((swapS S) p).1 ((swapS S) p).1 *
        B ((swapS S) p).2 ((swapS S) p).2 = A p.1 p.1 * B p.1 p.1 := by
      intro p
      simp only [swapS, Equiv.coe_fn_mk]
      rw [hA.diag_eq (u := p.1) (fun k hk => by rw [glue_of_mem hk]),
        hB.diag_eq (u := p.1) (fun k hk => by
          rw [glue_of_not_mem (Finset.disjoint_right.1 hST hk)])]
    simp only [hpt]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [Finset.mul_sum]
  rw [key]
  rcases eq_or_ne ((d : ℂ) ^ L) 0 with h | h
  · rw [h, zero_mul, zero_div]
    simp
  · rw [pow_mul', sq, mul_div_mul_left _ _ h]

/-- **Product state**, finitely many factors: `τ(∏ A_i) = ∏ τ(A_i)` for operators acting on
pairwise disjoint sets (the product in the order of `List.range n`). -/
theorem tau_prod_of_disjoint (hd : 0 < d) {n : ℕ} (S : ℕ → Finset (Fin L)) (A : ℕ → Op d L)
    (hA : ∀ i < n, IsLoc (S i) (A i)) (hS : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (S i) (S j)) :
    tau ((List.range n).map A).prod = ∏ i ∈ Finset.range n, tau (A i) ∧
      IsLoc ((Finset.range n).biUnion S) ((List.range n).map A).prod := by
  induction n with
  | zero => simp [tau_one hd, isLoc_one]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hA i (by omega))
      (fun i hi j hj hij => hS i (by omega) j (by omega) hij)
    have hdisj : Disjoint ((Finset.range n).biUnion S) (S n) := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      exact hS i (by simp at hi; omega) n (by omega) (by simp at hi; omega)
    have hAn := hA n (by omega)
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Finset.prod_range_succ, Finset.range_add_one, Finset.biUnion_insert]
    refine ⟨by rw [tau_mul_of_disjoint ih2 hAn hdisj, ih1], ?_⟩
    exact (ih2.mono Finset.subset_union_right).mul (hAn.mono Finset.subset_union_left)

end Kpz.TraceState
