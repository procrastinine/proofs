import Kpz.Noise.Commutant

/-! Translation-invariant two-site Hamiltonians that conserve colour (thm:noise-class).

If `H = Σ_j 𝖲^j h` with a Hermitian two-site `h` commutes with every total charge, then
`H = k + J₀ Σ_j P_{j,j+1}` with a real `J₀`. The manuscript obtains this by averaging `h` over
the Haar measure of `SU(d)`. Here it is read off from the matrix elements: the commutators
`[H, Q_A] = Σ_j 𝖲^j [h, A ⊗ 1 + 1 ⊗ A]` vanish, which constrains the two-site commutators; these
constraints force the exchange matrix elements of `h` to be one real constant `J₀`; then
`H - J₀ Σ_j P_{j,j+1}` is diagonal and commutes with the charges, hence is a constant. The
two-site operator `h` itself need not be a combination of the identity and the permutation:
terms of the form `1 ⊗ g - g ⊗ 1` cancel in the sum over the bonds. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate

namespace Kpz.Noise

variable {d L : ℕ}

/-! ### Charges and permutations -/

theorem relabel_siteOp (σ : Equiv.Perm (Fin L)) (x : Fin L) (A : Matrix (Fin d) (Fin d) ℂ) :
    relabel σ (siteOp x A : Op d L) = siteOp (σ x) A := by
  ext w w'
  rw [relabel_apply, siteOp_apply, siteOp_apply]
  have hiff : (w' ∘ σ = Function.update (w ∘ σ) x (w' (σ x))) ↔
      (w' = Function.update w (σ x) (w' (σ x))) := by
    constructor
    · intro h
      funext z
      have := congrFun h (σ.symm z)
      by_cases hz : z = σ x
      · rw [hz]; simp
      · have hz' : σ.symm z ≠ x := fun e => hz (by rw [← e]; simp)
        rw [Function.update_of_ne hz', Function.comp_apply, Function.comp_apply,
          Equiv.apply_symm_apply] at this
        rw [Function.update_of_ne hz]
        exact this
    · intro h
      funext z
      by_cases hz : z = x
      · rw [hz]; simp
      · have hz' : σ z ≠ σ x := fun e => hz (σ.injective e)
        have := congrFun h (σ z)
        rw [Function.update_of_ne hz'] at this
        rw [Function.update_of_ne hz]
        exact this
  simp only [Function.comp_apply, hiff]

theorem relabel_charge (σ : Equiv.Perm (Fin L)) (A : Matrix (Fin d) (Fin d) ℂ) :
    relabel σ (charge L A : Op d L) = charge L A := by
  unfold charge
  rw [relabel_sum]
  simp only [relabel_siteOp]
  exact Equiv.sum_comp σ fun x => (siteOp x A : Op d L)

/-- The permutation operators commute with the total charges. -/
theorem swapOp_comm_charge (i j : Fin L) (A : Matrix (Fin d) (Fin d) ℂ) :
    (swapOp i j * charge L A : Op d L) = charge L A * swapOp i j := by
  have h := swapOp_conj i j (charge L A : Op d L)
  rw [relabel_charge] at h
  calc (swapOp i j * charge L A : Op d L)
      = swapOp i j * charge L A * (swapOp i j * swapOp i j) := by
        rw [swapOp_mul_self, Matrix.mul_one]
    _ = swapOp i j * charge L A * swapOp i j * swapOp i j := by
        simp only [Matrix.mul_assoc]
    _ = charge L A * swapOp i j := by rw [h]

/-- An operator that commutes with the charges of the traceless Hermitian one-site matrices
commutes with the charge of every one-site matrix. -/
theorem comm_charge_of_traceless (hd : 0 < d) (X : Op d L)
    (hX : ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → trace q = 0 →
      X * charge L q = charge L q * X)
    (A : Matrix (Fin d) (Fin d) ℂ) : X * charge L A = charge L A * X := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hadd : ∀ A B : Matrix (Fin d) (Fin d) ℂ, X * charge L A = charge L A * X →
      X * charge L B = charge L B * X → X * charge L (A + B) = charge L (A + B) * X := by
    intro A B hA hB
    rw [charge_add, Matrix.mul_add, Matrix.add_mul, hA, hB]
  have hsmul : ∀ (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ), X * charge L A = charge L A * X →
      X * charge L (c • A) = charge L (c • A) * X := by
    intro c A hA
    rw [charge_smul, Matrix.mul_smul, Matrix.smul_mul, hA]
  have hone : X * charge L (1 : Matrix (Fin d) (Fin d) ℂ) = charge L 1 * X := by
    rw [charge_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hherm : ∀ B : Matrix (Fin d) (Fin d) ℂ, Bᴴ = B → X * charge L B = charge L B * X := by
    intro B hB
    have ht : star (trace B) = trace B := by rw [← Matrix.trace_conjTranspose, hB]
    have h0 : X * charge L (B - (trace B / d) • (1 : Matrix (Fin d) (Fin d) ℂ))
        = charge L (B - (trace B / d) • (1 : Matrix (Fin d) (Fin d) ℂ)) * X := by
      apply hX
      · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hB,
          star_div₀, ht]
        simp
      · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul, div_mul_cancel₀ _ hd', sub_self]
    have h1 := hadd _ _ h0 (hsmul (trace B / d) _ hone)
    rwa [sub_add_cancel] at h1
  have hdecomp : A = (1 / 2 : ℂ) • (A + Aᴴ) + (-Complex.I / 2) • (Complex.I • (A - Aᴴ)) := by
    rw [smul_smul]
    have : (-Complex.I / 2) * Complex.I = 1 / 2 := by
      rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I]
      norm_num
    rw [this]
    module
  rw [hdecomp]
  refine hadd _ _ (hsmul _ _ (hherm _ ?_)) (hsmul _ _ (hherm _ ?_))
  · rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-! ### Functions of the configuration -/

/-- A function of the configuration that does not change when one colour is changed is
constant. -/
theorem const_of_update (f : Config d L → ℂ)
    (hf : ∀ (w : Config d L) (x : Fin L) (b : Fin d), f (Function.update w x b) = f w)
    (w w' : Config d L) : f w' = f w := by
  have key : ∀ S : Finset (Fin L), f (fun x => if x ∈ S then w' x else w x) = f w := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S _ ih =>
      rw [← ih, ← hf (fun y => if y ∈ S then w' y else w y) x (w' x)]
      congr 1
      funext y
      by_cases hy : y = x
      · rw [hy]; simp
      · rw [Function.update_of_ne hy]
        simp [hy]
  have := key Finset.univ
  simpa using this

/-! ### The Hamiltonian -/

/-- **Colour-conserving two-site Hamiltonians.** -/
theorem hamiltonian_structure (hd : 2 ≤ d) (hL : 3 ≤ L) (h : Op d 2) (hh : hᴴ = h)
    (hQ : ∀ p q : Fin d, (∑ j : Fin L, bondOp j h : Op d L) * charge L (unit p q)
      = charge L (unit p q) * ∑ j : Fin L, bondOp j h) :
    ∃ (J₀ : ℝ) (k : ℂ),
      (∑ j : Fin L, bondOp j h : Op d L) = k • 1 + (J₀ : ℂ) • ∑ j : Fin L, bondSwap j := by
  have hL2 : 2 ≤ L := by omega
  -- the two-site commutators sum to zero over the bonds
  have hc : ∀ p q : Fin d, (∑ j : Fin L,
      bondOp j (h * charge 2 (unit p q) - charge 2 (unit p q) * h) : Op d L) = 0 := by
    intro p q
    simp only [← bondOp_comm_charge hL2]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hQ p q, sub_self]
  have B1 : ∀ p q a b a' b' : Fin d, a ≠ a' → b ≠ b' →
      (if a' = q then h ![a, b] ![p, b'] else 0) + (if b' = q then h ![a, b] ![a', p] else 0)
        - (if a = p then h ![q, b] ![a', b'] else 0)
        - (if b = p then h ![a, q] ![a', b'] else 0) = 0 := by
    intro p q a b a' b' ha hb
    rw [← comm_charge_unit_apply]
    exact sum_bondOp_zero_both hL _ (hc p q) ha hb
  have B2 : ∀ p q a e b b' : Fin d, b ≠ b' →
      (h * charge 2 (unit p q) - charge 2 (unit p q) * h : Op d 2) ![a, b] ![a, b']
        + (h * charge 2 (unit p q) - charge 2 (unit p q) * h : Op d 2) ![b, e] ![b', e] = 0 :=
    fun p q a e b b' hb => sum_bondOp_zero_one hL _ (hc p q) a e hb
  -- matrix elements changing both colours
  have h1 : ∀ a b a' b' : Fin d, a ≠ a' → b ≠ b' → h ![a, b] ![a', b'] ≠ 0 →
      a' = b ∧ b' = a := by
    intro a b a' b' ha hb hne
    rcases pair_of_comm h a b a' b' hne
      (fun e => sum_bondOp_zero_both hL _ (hc e e) ha hb) with h' | h'
    · exact absurd h'.1.symm ha
    · exact h'
  -- matrix elements changing one colour
  have h2 : ∀ a b b' e : Fin d, b ≠ b' → h ![a, b] ![a, b'] + h ![b, e] ![b', e] = 0 := by
    intro a b b' e hb
    have := B2 b' b' a e b b' hb
    rw [comm_charge_unit_apply, comm_charge_unit_apply] at this
    simp only [eq_self, hb, ite_true, ite_false] at this
    split_ifs at this <;> subst_vars <;> linear_combination this
  -- the exchange matrix elements
  have hT : ∀ p q e : Fin d, p ≠ e → q ≠ e → h ![p, e] ![e, p] = h ![q, e] ![e, q] := by
    intro p q e hpe hqe
    rcases eq_or_ne p q with rfl | hpq
    · rfl
    have := B1 p q p e e q hpe (Ne.symm hqe)
    rw [ite_eq_right (Ne.symm hqe), ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right (Ne.symm hpe)] at this
    linear_combination this
  have hherm : ∀ v v' : Config d 2, h v v' = conj (h v' v) := by
    intro v v'
    have := congrFun (congrFun hh v) v'
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have hdiag : ∀ p : Fin d, (h ![p, p] ![p, p]).im = 0 := by
    intro p
    have := congrArg Complex.im (hherm ![p, p] ![p, p])
    rw [Complex.conj_im] at this
    linarith
  have hreal : ∀ p q : Fin d, p ≠ q → (h ![p, q] ![q, p]).im = 0 := by
    intro p q hpq
    have := B2 p q q p p q hpq
    rw [comm_charge_unit_apply, comm_charge_unit_apply] at this
    simp only [eq_self, hpq, Ne.symm hpq, ite_true, ite_false] at this
    have him := congrArg Complex.im this
    have hc' := congrArg Complex.im (hherm ![q, p] ![p, q])
    rw [Complex.conj_im] at hc'
    simp only [Complex.add_im, Complex.sub_im, Complex.zero_im, hdiag] at him
    linarith
  have hS : ∀ p q : Fin d, p ≠ q → h ![p, q] ![q, p] = h ![q, p] ![p, q] := by
    intro p q hpq
    rw [hherm ![q, p] ![p, q]]
    apply Complex.ext
    · rw [Complex.conj_re]
    · rw [Complex.conj_im, hreal p q hpq, neg_zero]
  let z : Fin d := ⟨0, by omega⟩
  let o : Fin d := ⟨1, by omega⟩
  have hoz : o ≠ z := by
    intro h'
    have := congrArg Fin.val h'
    simp [o, z] at this
  have hβ : ∀ a b : Fin d, a ≠ b → h ![a, b] ![b, a] = h ![o, z] ![z, o] := by
    intro a b hab
    rcases eq_or_ne b z with rfl | hbz
    · exact hT a o z hab hoz
    · rw [hT a z b hab (Ne.symm hbz), hS z b (Ne.symm hbz)]
      exact hT b o z hbz hoz
  set J₀ : ℝ := (h ![o, z] ![z, o]).re with hJ
  have hJ' : h ![o, z] ![z, o] = (J₀ : ℂ) := by
    apply Complex.ext
    · simp [hJ]
    · rw [hreal o z hoz, Complex.ofReal_im]
  -- the remainder is diagonal
  set g : Op d 2 := h - (J₀ : ℂ) • swapOp 0 1 with hg
  have k1 : ∀ a b a' b' : Fin d, a ≠ a' → b ≠ b' → g ![a, b] ![a', b'] = 0 := by
    intro a b a' b' ha hb
    rw [hg, Matrix.sub_apply, Matrix.smul_apply, swap_vec2, smul_eq_mul]
    by_cases hsw : a' = b ∧ b' = a
    · obtain ⟨rfl, rfl⟩ := hsw
      rw [ite_eq_left ⟨rfl, rfl⟩, hβ b' a' ha, hJ']
      ring
    · rw [ite_eq_right hsw, mul_zero, sub_zero]
      by_contra hne
      exact hsw (h1 a b a' b' ha hb hne)
  have k2 : ∀ a b b' e : Fin d, b ≠ b' → g ![a, b] ![a, b'] + g ![b, e] ![b', e] = 0 := by
    intro a b b' e hb
    rw [hg, Matrix.sub_apply, Matrix.smul_apply, swap_vec2, Matrix.sub_apply, Matrix.smul_apply,
      swap_vec2, ite_eq_right (fun hc => hb (hc.1.symm.trans hc.2.symm)),
      ite_eq_right (fun hc => hb (hc.2.symm.trans hc.1.symm))]
    simp only [smul_zero, sub_zero]
    exact h2 a b b' e hb
  set K : Op d L := ∑ j : Fin L, bondOp j g with hK
  have hKoff : ∀ w w' : Config d L, w ≠ w' → K w w' = 0 :=
    fun w w' hne => sum_bondOp_apply_eq_zero hL g k1 k2 w w' hne
  have hKeq : (∑ j : Fin L, bondOp j h : Op d L) = K + (J₀ : ℂ) • ∑ j : Fin L, bondSwap j := by
    rw [hK, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg, bondOp_sub, bondOp_smul, bondOp_swap, sub_add_cancel]
  -- the remainder commutes with the charges
  have hKQ : ∀ p q : Fin d, K * charge L (unit p q) = charge L (unit p q) * K := by
    intro p q
    have hS' : (∑ j : Fin L, bondSwap j : Op d L) * charge L (unit p q)
        = charge L (unit p q) * ∑ j : Fin L, bondSwap j := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => swapOp_comm_charge j (next j) (unit p q)
    have hK' : K = (∑ j : Fin L, bondOp j h : Op d L) - (J₀ : ℂ) • ∑ j : Fin L, bondSwap j := by
      rw [hKeq, add_sub_cancel_right]
    rw [hK', Matrix.sub_mul, Matrix.mul_sub, hQ p q, Matrix.smul_mul, Matrix.mul_smul, hS']
  -- hence its diagonal is constant
  have hupd : ∀ (w : Config d L) (x : Fin L) (b : Fin d),
      K (Function.update w x b) (Function.update w x b) = K w w := by
    intro w x b
    rcases eq_or_ne b (w x) with rfl | hb
    · rw [Function.update_eq_self]
    have := congrFun (congrFun (hKQ (w x) b) w) (Function.update w x b)
    unfold charge at this
    rw [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, Matrix.sum_apply] at this
    simp only [mul_siteOp_unit, siteOp_unit_mul] at this
    rw [Finset.sum_eq_single x, Finset.sum_eq_single x] at this
    · rw [Function.update_self, ite_eq_left rfl, ite_eq_left rfl, Function.update_idem,
        Function.update_eq_self] at this
      exact this.symm
    · intro y _ hy
      split_ifs with hwy
      · apply hKoff
        intro e
        have := congrFun e y
        rw [Function.update_self, Function.update_of_ne hy] at this
        exact hb (this.trans hwy)
      · rfl
    · intro hx
      exact absurd (Finset.mem_univ x) hx
    · intro y _ hy
      split_ifs with hwy
      · apply hKoff
        intro e
        have := congrFun e x
        rw [Function.update_of_ne (Ne.symm hy), Function.update_self] at this
        exact hb this.symm
      · rfl
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hconst := const_of_update (fun w => K w w) hupd
  refine ⟨J₀, K (fun _ => z) (fun _ => z), ?_⟩
  rw [hKeq]
  congr 1
  ext w w'
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hw : w = w'
  · rw [ite_eq_left hw, mul_one, ← hw]
    exact hconst (fun _ => z) w
  · rw [ite_eq_right hw, mul_zero]
    exact hKoff w w' hw

end Kpz.Noise
