import Kpz.Noise.BoxSemigroup

/-! Locality of the dissipative evolution (thm:noise-diffusion (ii), "Locality").

On the ring of `L` sites let `A_m(t)` be the evolution of `q_x` under the `2m` bonds inside the
box `[x-m, x+m]` (`boxEvol`). By Duhamel's formula and the bound `‖ℓ_j‖ ≤ b = 2(|J| + |r|)`
on the bond terms,
`‖A_{m+1}(t) - A_m(t)‖ ≤ ‖q_x‖ (2bt)^{m+1} / (m+1)!` (`norm_boxEvol_succ_sub`), because the
two bonds added to the box annihilate `A_{m-1}(t)`. The norm is the Euclidean norm of the
matrix entries, a multiple of the Hilbert--Schmidt norm. Summing these steps
(`Kpz.Noise.norm_evolution_sub_boxEvol` in `Kpz.Noise.InfVolume`) gives
`‖e^{t𝓛} q_x - A_m(t)‖ ≤ ‖q_x‖ e^{2bt} (2bt)^{m+1} / (m+1)!` uniformly in `L`.

The box evolution is the embedding of the evolution of an open chain of `2m+1` sites
(`boxEvol_eq_emb`); hence `τ(q_0 A_m(t))` does not depend on `L` once `L > |x| + 2m + 1`, and it
vanishes if `m < |x|` (both in `Kpz.Noise.InfVolume`). -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

variable {d L : ℕ}

/-! ### Integer coordinates on the ring -/

/-- The site `z mod L` of the ring, for an integer `z`. -/
def site (L : ℕ) [NeZero L] (z : ℤ) : Fin L := ringAdd (0 : Fin L) z

section Site

variable [NeZero L]

theorem L_pos_int : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)

theorem site_val (z : ℤ) : (((site L z) : ℕ) : ℤ) = z % L := by
  unfold site ringAdd
  simp only [Fin.val_zero, Nat.cast_zero, zero_add]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ L_pos_int.ne')

theorem site_eq_iff (a b : ℤ) : site L a = site L b ↔ a % L = b % L := by
  constructor
  · intro h
    rw [← site_val, ← site_val, h]
  · intro h
    apply Fin.ext
    exact_mod_cast (site_val a).trans (h.trans (site_val b).symm)

theorem site_inj {a b : ℤ} (h1 : -(L : ℤ) < a - b) (h2 : a - b < L) (h : site L a = site L b) :
    a = b := by
  rw [site_eq_iff] at h
  have := Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd h) (by rw [abs_lt]; constructor <;> omega)
  omega

theorem next_site (z : ℤ) : next (site L z) = site L (z + 1) := by
  have hL := L_pos_int (L := L)
  apply Fin.ext
  rw [next_val]
  have h1 := site_val (L := L) z
  have h2 := site_val (L := L) (z + 1)
  have h3 : (z + 1) % L = (z % L + 1) % L := (Int.emod_add_emod z L 1).symm
  have h4 : 0 ≤ z % L := Int.emod_nonneg _ hL.ne'
  have h5 : z % L < L := Int.emod_lt_of_pos _ hL
  split_ifs with h
  · have h6 : z % L + 1 < L := by
      have : (((site L z : ℕ) + 1 : ℕ) : ℤ) < L := by exact_mod_cast h
      push_cast at this
      rw [h1] at this
      exact this
    have : ((((site L z : ℕ) + 1 : ℕ)) : ℤ) = ((site L (z + 1) : ℕ) : ℤ) := by
      push_cast
      rw [h1, h2, h3, Int.emod_eq_of_lt (by omega) h6]
    exact_mod_cast this
  · have h6 : z % L + 1 = L := by
      have : ¬ (((site L z : ℕ) + 1 : ℕ) : ℤ) < L := by exact_mod_cast h
      push_cast at this
      rw [h1] at this
      omega
    have : ((0 : ℕ) : ℤ) = ((site L (z + 1) : ℕ) : ℤ) := by
      rw [h2, h3, h6, Int.emod_self]
      rfl
    exact_mod_cast this

theorem site_natCast_val (j : Fin L) : site L (j.val : ℤ) = j := by
  apply Fin.ext
  have := site_val (L := L) j.val
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)] at this
  exact_mod_cast this

theorem site_add_mul (z k : ℤ) : site L (z + L * k) = site L z := by
  rw [site_eq_iff, Int.add_mul_emod_self_left]

end Site

/-! ### Boxes of bonds -/

section Box

variable [NeZero L]

/-- The sites `x - m, …, x + m` of the ring, as the image of the open chain of `2m+1` sites. -/
def boxEmb (L : ℕ) [NeZero L] (x : ℤ) (m : ℕ) (i : Fin (2 * m + 1)) : Fin L :=
  site L (x - m + i.val)

/-- The bonds `(x + z, x + z + 1)`, `-m ≤ z < m`, inside the box `[x - m, x + m]`. -/
def boxBonds (L : ℕ) [NeZero L] (x : ℤ) (m : ℕ) : Finset (Fin L) :=
  (Finset.Ico (-(m : ℤ)) m).image fun z => site L (x + z)

/-- The bonds of the open chain of `N` sites. -/
def chainBonds (N : ℕ) : Finset (Fin N) := univ.filter fun i => i.val + 1 < N

theorem boxEmb_injective {x : ℤ} {m : ℕ} (h : 2 * m + 1 ≤ L) :
    Function.Injective (boxEmb L x m) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have := site_inj (L := L) (by omega) (by omega) hij
  omega

theorem chainBonds_image (x : ℤ) (m : ℕ) :
    (chainBonds (2 * m + 1)).image (boxEmb L x m) = boxBonds L x m := by
  ext j
  simp only [chainBonds, boxBonds, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_Ico, boxEmb]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i.val - m, ⟨by omega, by omega⟩, ?_⟩
    congr 1
    ring
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    refine ⟨⟨(z + m).toNat, by omega⟩, by simp only []; omega, ?_⟩
    congr 1
    simp only []
    omega

theorem boxEmb_next (x : ℤ) (m : ℕ) (i : Fin (2 * m + 1)) (hi : i ∈ chainBonds (2 * m + 1)) :
    boxEmb L x m (next i) = next (boxEmb L x m i) := by
  simp only [chainBonds, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [boxEmb, boxEmb, next_site, next_val, ite_eq_left hi]
  congr 1
  push_cast
  ring

theorem boxEmb_center (x : ℤ) (m : ℕ) :
    boxEmb L x m ⟨m, by omega⟩ = site L x := by
  unfold boxEmb
  congr 1
  simp

theorem boxBonds_mono (x : ℤ) (m : ℕ) : boxBonds L x m ⊆ boxBonds L x (m + 1) :=
  Finset.image_subset_image (Finset.Ico_subset_Ico (by omega) (by omega))

theorem card_boxBonds_sdiff (x : ℤ) (m : ℕ) :
    (boxBonds L x (m + 1) \ boxBonds L x m).card ≤ 2 := by
  have hsub : boxBonds L x (m + 1) \ boxBonds L x m ⊆
      {site L (x + (-((m : ℤ) + 1))), site L (x + m)} := by
    intro j hj
    simp only [Finset.mem_sdiff, boxBonds, Finset.mem_image, Finset.mem_Ico] at hj
    obtain ⟨⟨z, hz, rfl⟩, hnot⟩ := hj
    have : z = -((m : ℤ) + 1) ∨ z = m := by
      by_contra hc
      push Not at hc
      exact hnot ⟨z, ⟨by push_cast at hz; omega, by push_cast at hz; omega⟩, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases this with rfl | rfl
    · left; rfl
    · right; rfl
  refine (Finset.card_le_card hsub).trans ?_
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem boxBonds_eq_univ (x : ℤ) {m : ℕ} (h : L ≤ 2 * m) : boxBonds L x m = univ := by
  have hL := L_pos_int (L := L)
  ext j
  simp only [Finset.mem_univ, iff_true, boxBonds, Finset.mem_image, Finset.mem_Ico]
  refine ⟨((j.val : ℤ) - x + m) % L - m, ?_, ?_⟩
  · have h1 := Int.emod_nonneg ((j.val : ℤ) - x + m) hL.ne'
    have h2 := Int.emod_lt_of_pos ((j.val : ℤ) - x + m) hL
    constructor <;> omega
  · conv_rhs => rw [← site_natCast_val j]
    rw [site_eq_iff]
    have : x + (((j.val : ℤ) - x + m) % L - m) = (j.val : ℤ) + L * (-(((j.val : ℤ) - x + m) / L))
      := by rw [Int.emod_def]; ring
    rw [this, Int.add_mul_emod_self_left]

/-- The two bonds added to the box `[x-m-1, x+m+1]` have no site in `[x-m, x+m]`. -/
theorem notMem_boxEmb_of_bond {x : ℤ} {m : ℕ} (h : 2 * m + 2 < L) {j : Fin L}
    (hj : j ∈ boxBonds L x (m + 2) \ boxBonds L x (m + 1)) :
    (∀ i, boxEmb L x m i ≠ j) ∧ (∀ i, boxEmb L x m i ≠ next j) := by
  simp only [Finset.mem_sdiff, boxBonds, Finset.mem_image, Finset.mem_Ico] at hj
  obtain ⟨⟨z, hz, rfl⟩, hnot⟩ := hj
  have hz' : z = -((m : ℤ) + 2) ∨ z = (m : ℤ) + 1 := by
    by_contra hc
    push Not at hc
    exact hnot ⟨z, ⟨by push_cast at hz; omega, by push_cast at hz; omega⟩, rfl⟩
  constructor
  · intro i hi
    have := i.isLt
    unfold boxEmb at hi
    have := site_inj (L := L) (by omega) (by omega) hi
    omega
  · intro i hi
    have := i.isLt
    rw [next_site] at hi
    unfold boxEmb at hi
    have := site_inj (L := L) (by omega) (by omega) hi
    omega

theorem site_zero_notMem_boxEmb {x : ℤ} {m : ℕ} (hm : (m : ℤ) < |x|) (hL : |x| + m < L) :
    ∀ i, boxEmb L x m i ≠ site L 0 := by
  intro i hi
  have := i.isLt
  unfold boxEmb at hi
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩
  · have := site_inj (L := L) (by omega) (by omega) hi
    omega
  · have := site_inj (L := L) (by omega) (by omega) hi
    omega

theorem boxEmb_of_abs_le {x : ℤ} {m : ℕ} (hx : |x| ≤ m) :
    boxEmb L x m ⟨((m : ℤ) - x).toNat, by rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
      = site L 0 := by
  unfold boxEmb
  congr 1
  simp only []
  rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

end Box

/-! ### The box evolution -/

section BoxEvol

variable [NeZero L] (J r : ℝ) (q : Matrix (Fin d) (Fin d) ℂ)

/-- The evolution `A_m(t)` of `q_x` under the bonds inside the box `[x-m, x+m]`. -/
def boxEvol (L : ℕ) [NeZero L] (x : ℤ) (m : ℕ) (t : ℝ) : Op d L :=
  evolS J r (boxBonds L x m) t (siteOp (site L x) q)

/-- The box evolution is the embedded evolution of the open chain of `2m+1` sites. -/
theorem boxEvol_eq_emb {x : ℤ} {m : ℕ} (h : 2 * m + 1 ≤ L) (t : ℝ) :
    boxEvol J r q L x m t = emb (boxEmb L x m)
      (evolS J r (chainBonds (2 * m + 1)) t (siteOp ⟨m, by omega⟩ q)) := by
  rw [emb_evolS (boxEmb_injective h) J r (fun i hi => boxEmb_next x m i hi), chainBonds_image,
    emb_siteOp (boxEmb_injective h), boxEmb_center]
  rfl

theorem bondTerm_boxEvol_eq_zero {x : ℤ} {m : ℕ} (h : 2 * m + 2 < L) {j : Fin L}
    (hj : j ∈ boxBonds L x (m + 2) \ boxBonds L x (m + 1)) (t : ℝ) :
    bondTerm J r j (boxEvol J r q L x m t) = 0 := by
  rw [boxEvol_eq_emb J r q (by omega)]
  obtain ⟨h1, h2⟩ := notMem_boxEmb_of_bond h hj
  exact bondTerm_emb_eq_zero J r h1 h2 _

theorem opEquiv_boxEvol (x : ℤ) (m : ℕ) (t : ℝ) :
    opEquiv (boxEvol J r q L x m t) =
      NormedSpace.exp ((t : ℂ) • genS J r (boxBonds L x m)) (opEquiv (siteOp (site L x) q)) :=
  opEquiv_evolS J r _ t _

theorem norm_genS_sub_apply (x : ℤ) (m : ℕ) (Y : Op d L) :
    ‖((genS J r (boxBonds L x m) - genS J r (boxBonds L x (m + 1)) :
        Crd d L →L[ℂ] Crd d L) (opEquiv Y))‖ =
      ‖opEquiv (∑ j ∈ boxBonds L x (m + 1) \ boxBonds L x m, bondTerm J r j Y)‖ := by
  rw [sub_apply, genS_apply, genS_apply, ← map_sub, ← norm_neg, ← map_neg, neg_sub,
    boxGen_sub_boxGen J r (boxBonds_mono x m)]

/-- The rate `4(|J| + |r|)`: twice the bound `2(|J| + |r|)` on the norm of one bond term (two
bonds are added to a box at each step). -/
def lrRate (J r : ℝ) : ℝ := 4 * (|J| + |r|)

theorem lrRate_nonneg (J r : ℝ) : 0 ≤ lrRate J r := by unfold lrRate; positivity

/-- **One Duhamel step**: `‖A_{m+1}(u) - A_m(u)‖ ≤ ‖q_x‖ (ρu)^{m+1} / (m+1)!` for `2m < L`,
with `ρ = lrRate J r`. -/
theorem norm_boxEvol_succ_sub (hr : 0 ≤ r) (x : ℤ) :
    ∀ m : ℕ, 2 * m < L → ∀ u : ℝ, 0 ≤ u →
      ‖opEquiv (boxEvol J r q L x (m + 1) u - boxEvol J r q L x m u)‖ ≤
        ‖opEquiv (siteOp (site L x) q : Op d L)‖ * (lrRate J r * u) ^ (m + 1) /
          (m + 1).factorial := by
  set b := 2 * (|J| + |r|) with hb
  have hb0 : 0 ≤ b := by positivity
  have hrate : lrRate J r = 2 * b := by rw [lrRate, hb]; ring
  set v := opEquiv (siteOp (site L x) q : Op d L) with hv
  intro m
  induction m with
  | zero =>
    intro _ u hu
    rw [map_sub, opEquiv_boxEvol, opEquiv_boxEvol, norm_sub_rev]
    have key := duhamel_le (genS J r (boxBonds L x (0 + 1))) (genS J r (boxBonds L x 0))
      (fun t ht w => norm_exp_genS_le J r hr _ ht w) v (2 * b * ‖v‖) 0 hu (fun s hs => by
        obtain ⟨Y, hY⟩ := opEquiv.surjective (NormedSpace.exp ((s : ℂ) • genS J r
          (boxBonds L x 0)) v)
        rw [← hY, norm_genS_sub_apply]
        refine (norm_opEquiv_sum_bondTerm_le J r _ Y).trans ?_
        have hc := card_boxBonds_sdiff (L := L) x 0
        have hY' : ‖opEquiv Y‖ ≤ ‖v‖ := by rw [hY]; exact norm_exp_genS_le J r hr _ hs.1 v
        have hc' : ((boxBonds L x (0 + 1) \ boxBonds L x 0).card : ℝ) ≤ 2 := by exact_mod_cast hc
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hc' hb0) hY' (norm_nonneg _)
          (by positivity))
    refine key.trans (le_of_eq ?_)
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, hrate]
    ring
  | succ m ih =>
    intro hm u hu
    rw [map_sub, opEquiv_boxEvol, opEquiv_boxEvol, norm_sub_rev]
    have key := duhamel_le (genS J r (boxBonds L x (m + 1 + 1)))
      (genS J r (boxBonds L x (m + 1)))
      (fun t ht w => norm_exp_genS_le J r hr _ ht w) v
      (‖v‖ * lrRate J r ^ (m + 2)) (m + 1) hu (fun s hs => by
        rw [← opEquiv_boxEvol, norm_genS_sub_apply]
        have hzero : ∀ j ∈ boxBonds L x (m + 1 + 1) \ boxBonds L x (m + 1),
            bondTerm J r j (boxEvol J r q L x (m + 1) s) =
              bondTerm J r j (boxEvol J r q L x (m + 1) s - boxEvol J r q L x m s) := by
          intro j hj
          rw [bondTerm_sub, bondTerm_boxEvol_eq_zero J r q (by omega) hj, sub_zero]
        rw [Finset.sum_congr rfl hzero]
        refine (norm_opEquiv_sum_bondTerm_le J r _ _).trans ?_
        have hc := card_boxBonds_sdiff (L := L) x (m + 1)
        have hc' : ((boxBonds L x (m + 1 + 1) \ boxBonds L x (m + 1)).card : ℝ) ≤ 2 := by
          exact_mod_cast hc
        have hih := ih (by omega) s hs.1
        have hs0 : 0 ≤ s := hs.1
        calc ((boxBonds L x (m + 1 + 1) \ boxBonds L x (m + 1)).card : ℝ) * b *
              ‖opEquiv (boxEvol J r q L x (m + 1) s - boxEvol J r q L x m s)‖
            ≤ 2 * b * (‖v‖ * (lrRate J r * s) ^ (m + 1) / (m + 1).factorial) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hc' hb0) hih (norm_nonneg _)
              positivity
          _ = ‖v‖ * lrRate J r ^ (m + 2) * s ^ (m + 1) / (m + 1).factorial := by
              rw [hrate]
              ring_nf)
    refine key.trans (le_of_eq ?_)
    ring

end BoxEvol

end Kpz.Noise
