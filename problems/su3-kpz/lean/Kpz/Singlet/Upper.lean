import Kpz.Singlet.Recolour
import Kpz.Singlet.Walk

/-! The upper bound of thm:singlet-bond in finite volume.

In the Temperley--Lieb picture the charge of the left half of the chain of `2n` sites is the
diagonal operator `F(x_n)` (lem:staggered). The operator `D = F(z)`, where `z` is the vertex at
half depth of the endpoint `x_{2n}` of the walk, commutes with the Hamiltonian (lem:path-action
(i)), so the variance of the transferred charge is at most `4 ⟨(F(x_n) - D)²⟩`. The difference
`F(x_n) - D` is the sum of two alternating sums of charges along segments of the branches of
`x_n` and of `x_{2n}`, whose ends depend only on the depth profile of the walk; the colour
statistics of `Kpz.Singlet.Branch` bound their second moments by `χ` times the mean lengths of
the segments, which are controlled by the walk estimates of `Kpz.Singlet.Walk`. -/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace Kpz.Singlet

open Branch (rr chi chi_nonneg)

variable {d L : ℕ}

theorem dep_swapRecol (s : ℕ) (a b : Fin d) (w : Config d L) : dep (swapRecol s a b w) = dep w :=
  funext fun l => length_stk_swapRecol s a b w l

theorem dep_globRecol (π : Equiv.Perm (Fin d)) (w : Config d L) : dep (globRecol π w) = dep w :=
  funext fun l => length_stk_globRecol π w l

theorem minDepth_congr {w w' : Config d L} (h : dep w = dep w') (n k : ℕ) :
    minDepth w n k = minDepth w' n k := by
  induction k with
  | zero => exact congrFun h n
  | succ k ih =>
    show min _ _ = min _ _
    rw [ih, congrFun h]

/-- The uniform measure on configurations with the branch of the position of the walk at time
`m₀`, and the recolourings of the tree as symmetries. -/
def walkBranch (d L m₀ : ℕ) : Branch d (Config d L) where
  P := fun _ => ((d : ℝ) ^ L)⁻¹
  y := fun w => stk w m₀
  kk := fun _ => 0
  ll := fun w => (stk w m₀).length
  loc := fun s a b => swapRecol s a b
  glob := fun π => globRecol π
  P_nonneg := fun _ => by positivity
  reduced := fun w => reduced_stk w m₀
  ll_le := fun _ => le_rfl
  loc_P := fun _ _ _ _ => rfl
  loc_kk := fun _ _ _ _ => rfl
  loc_ll := fun s a b w => length_stk_swapRecol s a b w m₀
  loc_take := fun s a b w => take_stk_swapRecol s a b w m₀
  loc_get := fun s a b w _ h ha hb => by
    rw [stk_swapRecol]; exact getElem?_recStack_swap h ha hb
  glob_P := fun _ _ => rfl
  glob_kk := fun _ _ => rfl
  glob_ll := fun π w => length_stk_globRecol π w m₀
  glob_y := fun π w => stk_globRecol π w m₀

theorem walkBranch_coarse (m₀ : ℕ) {α : Type*} {G : Config d L → α}
    (hG : ∀ w w', dep w = dep w' → G w = G w') : (walkBranch d L m₀).Coarse G :=
  ⟨fun s a b w => hG _ _ (dep_swapRecol s a b w), fun π w => hG _ _ (dep_globRecol π w)⟩

theorem walkBranch_sum (m₀ : ℕ) (f : Config d L → ℝ) :
    ∑ w, (walkBranch d L m₀).P w * f w = avg f := by
  show ∑ w, ((d : ℝ) ^ L)⁻¹ * f w = avg f
  unfold avg
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- Subtracting a conserved diagonal operator: the variance of the change of a diagonal operator
under the dynamics is at most four times its squared distance to the commutant. -/
theorem hs_evo_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : Hᴴ = H)
    (t : ℝ) (g g' : ι → ℝ) (hc : Commute H (diagonal fun w => (g' w : ℂ))) :
    hs (evo H t (diagonal fun w => (g w : ℂ)) - diagonal fun w => (g w : ℂ)) ≤
      4 * ∑ w, (g w - g' w) ^ 2 := by
  set X : Matrix ι ι ℂ := diagonal fun w => ((g w - g' w : ℝ) : ℂ) with hX
  have hX' : X = (diagonal fun w => (g w : ℂ)) - diagonal fun w => (g' w : ℂ) := by
    rw [hX, Matrix.diagonal_sub]
    congr 1
    funext w
    push_cast
    rfl
  have e : evo H t (diagonal fun w => (g w : ℂ)) - (diagonal fun w => (g w : ℂ)) =
      evo H t X - X := by
    rw [hX', evo_sub, evo_of_commute hc]; abel
  have h1 : ‖evo H t X - X‖ ≤ 2 * ‖X‖ := by
    calc ‖evo H t X - X‖ ≤ ‖evo H t X‖ + ‖X‖ := norm_sub_le _ _
      _ = 2 * ‖X‖ := by rw [norm_evo hH]; ring
  have h2 : ‖X‖ ^ 2 = ∑ w, (g w - g' w) ^ 2 := by
    rw [frobenius_sq, hs_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hX, diagonal_apply_ne _ hj.symm]; simp)
      (fun h => absurd (Finset.mem_univ i) h), hX, diagonal_apply_eq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [e, ← frobenius_sq, ← h2]
  nlinarith [norm_nonneg (evo H t X - X), norm_nonneg X]

/-- The variance of the charge transferred across the middle of the Temperley--Lieb chain of
`2n` sites, for the staggered charge with eigenvalues `q` (`V(t)` as defined before thm:singlet-bond). -/
def tlVar (q : Fin d → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  hs (evo (tlH d (2 * n)) t (stagCharge q n) - stagCharge q n) / (d : ℝ) ^ (2 * n)

/-- lem:path-action (i): functions of the endpoint of the walk are conserved. -/
theorem tlH_commute_diagonal_last (f : List (Fin d) → ℂ) {m : ℕ} (hm : L ≤ m) :
    Commute (tlH d L) (diagonal fun w => f (stk w m)) := by
  unfold tlH
  refine Commute.sum_left _ _ _ fun l _ => ?_
  by_cases h : l + 1 < L
  · exact bond_commute_diagonal_stk f (by omega)
  · rw [bond_of_ge (by omega)]; exact Commute.zero_left _

/-- After time `n` the walk stays below its lowest vertex. -/
theorem take_minDepth (w : Config d L) (n k : ℕ) {i : ℕ} (h : i ≤ k) :
    (stk w (n + i)).take (minDepth w n k) = (stk w n).take (minDepth w n k) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih := ih (by omega)
    by_cases hL : n + i < L
    · have h2 := minDepth_le w n h
      rw [dep, ← add_assoc, stk_succ w hL] at h2
      rw [← add_assoc, stk_succ w hL, take_push (minDepth_le w n (by omega : i ≤ k)) h2, ih]
    · rw [← add_assoc, stk_succ_of_ge w (by omega), ih]

/-- The decomposition of `F(x_n) - F(z)` into two alternating sums along branches. -/
theorem upper_decomp (q : Fin d → ℝ) (w : Config d L) (n k : ℕ) {K : ℕ} (hK : n + k ≤ K) :
    (altSum q (stk w n) - altSum q ((stk w (n + k)).take ((stk w (n + k)).length / 2))) ^ 2 ≤
      2 * ((walkBranch d L n).seg (fun w => minDepth w n k) (fun w => dep w n) K q w) ^ 2 +
      2 * ((walkBranch d L (n + k)).seg (fun w => min (minDepth w n k) (dep w (n + k) / 2))
        (fun w => max (minDepth w n k) (dep w (n + k) / 2)) K q w) ^ 2 := by
  have hμ1 : minDepth w n k ≤ (stk w n).length := minDepth_le_dep w n k
  have hμ2 : minDepth w n k ≤ (stk w (n + k)).length := minDepth_le w n le_rfl
  have hm : dep w (n + k) / 2 ≤ (stk w (n + k)).length := Nat.div_le_self _ _
  have hdn : dep w n ≤ K := (dep_le w n).trans (by omega)
  have hdk : dep w (n + k) ≤ K := (dep_le w (n + k)).trans hK
  have e1 : (walkBranch d L n).seg (fun w => minDepth w n k) (fun w => dep w n) K q w =
      altSum q (stk w n) - altSum q ((stk w n).take (minDepth w n k)) := by
    rw [Branch.seg_eq_Ico (walkBranch d L n) (fun w => minDepth w n k) (fun w => dep w n) q
      (ω := w) hdn, altSum_sub_take q _ hμ1]; rfl
  have e2 : ((walkBranch d L (n + k)).seg (fun w => min (minDepth w n k) (dep w (n + k) / 2))
      (fun w => max (minDepth w n k) (dep w (n + k) / 2)) K q w) ^ 2 =
      (altSum q ((stk w (n + k)).take (minDepth w n k)) -
        altSum q ((stk w (n + k)).take (dep w (n + k) / 2))) ^ 2 := by
    rw [Branch.seg_eq_Ico (walkBranch d L (n + k))
      (fun w => min (minDepth w n k) (dep w (n + k) / 2))
      (fun w => max (minDepth w n k) (dep w (n + k) / 2)) q (ω := w)
      (show max (minDepth w n k) (dep w (n + k) / 2) ≤ K from
        max_le (hμ2.trans hdk) (hm.trans hdk))]
    show (∑ s ∈ Ico (min (minDepth w n k) (dep w (n + k) / 2))
      (max (minDepth w n k) (dep w (n + k) / 2)), (-1 : ℝ) ^ s * lv q (stk w (n + k)) s) ^ 2 = _
    rcases le_total (minDepth w n k) (dep w (n + k) / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, ← altSum_take_sub q _ h hm]; ring
    · rw [min_eq_right h, max_eq_left h, ← altSum_take_sub q _ h hμ2]
  have e3 : (stk w (n + k)).take (minDepth w n k) = (stk w n).take (minDepth w n k) :=
    take_minDepth w n k le_rfl
  rw [e1, e2, e3]
  show (altSum q (stk w n) - altSum q ((stk w (n + k)).take (dep w (n + k) / 2))) ^ 2 ≤ _
  nlinarith [sq_nonneg ((altSum q (stk w n) - altSum q ((stk w n).take (minDepth w n k))) -
    (altSum q ((stk w n).take (minDepth w n k)) -
      altSum q ((stk w (n + k)).take (dep w (n + k) / 2))))]

theorem abs_le_sq_add {lam : ℝ} (hlam : 0 < lam) (x : ℝ) : |x| ≤ lam / 2 + x ^ 2 / (2 * lam) := by
  rw [← sub_nonneg]
  have : lam / 2 + x ^ 2 / (2 * lam) - |x| = (|x| - lam) ^ 2 / (2 * lam) := by
    rw [← sq_abs x]; field_simp; ring
  rw [this]; positivity

theorem nat_max_sub_min (a b : ℕ) : ((max a b - min a b : ℕ) : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.2 (by exact_mod_cast h)
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.2 (by exact_mod_cast h)

/-- The upper bound of thm:singlet-bond on the chain of `2n` sites, at all times:
the variance of the transferred charge is at most of order `χ √n`. The free parameter `lam`
plays the role of `√n`. -/
theorem tlVar_le (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (n : ℕ) (t : ℝ) {lam : ℝ}
    (hlam : 0 < lam) : tlVar q n t ≤ 100 * chi q * (1 + lam + n / lam) := by
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  have hχ := chi_nonneg q
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- reduction to the distance to a conserved operator
  have hcomm := tlH_commute_diagonal_last (d := d) (L := 2 * n)
    (fun y => ((altSum q (y.take (y.length / 2)) : ℝ) : ℂ)) (show 2 * n ≤ n + n by omega)
  have h1 := hs_evo_sub_le (tlH_conjTranspose (d := d) (L := 2 * n)) t
    (fun w : Config d (2 * n) => altSum q (stk w n))
    (fun w => altSum q ((stk w (n + n)).take ((stk w (n + n)).length / 2))) hcomm
  have h2 : tlVar q n t ≤ 4 * avg (fun w : Config d (2 * n) => (altSum q (stk w n) -
      altSum q ((stk w (n + n)).take ((stk w (n + n)).length / 2))) ^ 2) := by
    unfold tlVar avg
    rw [stagCharge_eq_diagonal q (show n ≤ 2 * n by omega), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  -- the two segments
  set B₁ := walkBranch d (2 * n) n with hB₁
  set B₂ := walkBranch d (2 * n) (n + n) with hB₂
  set S₁ : Config d (2 * n) → ℝ :=
    B₁.seg (fun w => minDepth w n n) (fun w => dep w n) (n + n) q with hS₁
  set S₂ : Config d (2 * n) → ℝ :=
    B₂.seg (fun w => min (minDepth w n n) (dep w (n + n) / 2))
      (fun w => max (minDepth w n n) (dep w (n + n) / 2)) (n + n) q with hS₂
  have h3 : avg (fun w : Config d (2 * n) => (altSum q (stk w n) -
      altSum q ((stk w (n + n)).take ((stk w (n + n)).length / 2))) ^ 2) ≤
      2 * avg (fun w => S₁ w ^ 2) + 2 * avg (fun w => S₂ w ^ 2) := by
    rw [← avg_mul_left, ← avg_mul_left, ← avg_add]
    exact avg_mono fun w => upper_decomp q w n n le_rfl
  -- first segment
  have h4 : avg (fun w => S₁ w ^ 2) ≤ 3 * chi q * 1 := by
    have hc₀ : B₁.Coarse (fun w : Config d (2 * n) => minDepth w n n) :=
      walkBranch_coarse n fun w w' h => minDepth_congr h n n
    have hc₁ : B₁.Coarse (fun w : Config d (2 * n) => dep w n) :=
      walkBranch_coarse n fun w w' h => congrFun h n
    have := B₁.seg_sq_le hd hq hc₀ hc₁ (fun _ => Nat.zero_le _) (fun _ => le_rfl) (n + n)
    rw [walkBranch_sum, walkBranch_sum] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hlen : ∀ w : Config d (2 * n),
        Branch.len (fun w : Config d (2 * n) => minDepth w n n) (fun w => dep w n) (n + n) w =
          ((dep w n - minDepth w n n : ℕ) : ℝ) := fun w =>
      Branch.len_eq (fun w : Config d (2 * n) => minDepth w n n) (fun w => dep w n) (ω := w)
        ((dep_le w n).trans (by omega))
    rw [funext hlen]
    exact avg_dip hd (by omega)
  -- second segment
  have h5 : avg (fun w => S₂ w ^ 2) ≤ 3 * chi q * (3 / 2 + 3 / 4 * lam + 4 * n / lam) := by
    have hc₀ : B₂.Coarse (fun w : Config d (2 * n) => min (minDepth w n n) (dep w (n + n) / 2)) :=
      walkBranch_coarse (n + n) fun w w' h => by
        show min (minDepth w n n) (dep w (n + n) / 2) = min (minDepth w' n n) (dep w' (n + n) / 2)
        rw [minDepth_congr h, congrFun h]
    have hc₁ : B₂.Coarse (fun w : Config d (2 * n) => max (minDepth w n n) (dep w (n + n) / 2)) :=
      walkBranch_coarse (n + n) fun w w' h => by
        show max (minDepth w n n) (dep w (n + n) / 2) = max (minDepth w' n n) (dep w' (n + n) / 2)
        rw [minDepth_congr h, congrFun h]
    have := B₂.seg_sq_le hd hq hc₀ hc₁ (fun _ => Nat.zero_le _)
      (fun w => max_le (minDepth_le w n le_rfl) (Nat.div_le_self _ _)) (n + n)
    rw [walkBranch_sum, walkBranch_sum] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hlen : ∀ w : Config d (2 * n),
        Branch.len (fun w : Config d (2 * n) => min (minDepth w n n) (dep w (n + n) / 2))
          (fun w => max (minDepth w n n) (dep w (n + n) / 2)) (n + n) w ≤
          (((dep w n - minDepth w n n : ℕ) : ℝ) +
            1 / (2 * lam) * ((dep w n : ℝ) - vel d * n) ^ 2) +
          (1 / (4 * lam) * ((dep w (n + n) : ℝ) - vel d * (n + n : ℕ)) ^ 2 +
            (3 / 4 * lam + 1 / 2)) := by
      intro w
      rw [Branch.len_eq (fun w : Config d (2 * n) => min (minDepth w n n) (dep w (n + n) / 2))
        (fun w => max (minDepth w n n) (dep w (n + n) / 2)) (ω := w)
        (show max (minDepth w n n) (dep w (n + n) / 2) ≤ n + n from
          max_le ((minDepth_le w n le_rfl).trans (dep_le w _))
            ((Nat.div_le_self _ _).trans (dep_le w _))), nat_max_sub_min,
        Nat.cast_sub (minDepth_le_dep w n n)]
      have hμ : (minDepth w n n : ℝ) ≤ dep w n := by exact_mod_cast minDepth_le_dep w n n
      have hm1 : (2 : ℝ) * (dep w (n + n) / 2 : ℕ) ≤ dep w (n + n) := by
        exact_mod_cast Nat.mul_div_le (dep w (n + n)) 2
      have hm2 : (dep w (n + n) : ℝ) ≤ 2 * (dep w (n + n) / 2 : ℕ) + 1 := by
        have : dep w (n + n) ≤ 2 * (dep w (n + n) / 2) + 1 := by omega
        exact_mod_cast this
      have a1 := abs_le_sq_add hlam ((dep w n : ℝ) - vel d * n)
      have a2 := abs_le_sq_add hlam ((dep w (n + n) : ℝ) - vel d * (n + n : ℕ))
      have e1 : 1 / (2 * lam) * ((dep w n : ℝ) - vel d * n) ^ 2 =
          ((dep w n : ℝ) - vel d * n) ^ 2 / (2 * lam) := by ring
      have e2 : 1 / (4 * lam) * ((dep w (n + n) : ℝ) - vel d * (n + n : ℕ)) ^ 2 =
          (((dep w (n + n) : ℝ) - vel d * (n + n : ℕ)) ^ 2 / (2 * lam)) / 2 := by ring
      rw [e1, e2]
      have b1 := le_abs_self ((dep w n : ℝ) - vel d * n)
      have b2 := neg_abs_le ((dep w n : ℝ) - vel d * n)
      have b3 := le_abs_self ((dep w (n + n) : ℝ) - vel d * (n + n : ℕ))
      have b4 := neg_abs_le ((dep w (n + n) : ℝ) - vel d * (n + n : ℕ))
      push_cast at a2 b3 b4 ⊢
      rw [abs_le]
      constructor <;> linarith
    refine (avg_mono hlen).trans ?_
    rw [avg_add, avg_add, avg_add, avg_mul_left, avg_mul_left, avg_const hd0]
    have m1 := avg_dip (d := d) (L := 2 * n) hd (show n + n ≤ 2 * n by omega)
    have m2 := avg_dep_sq (d := d) (L := 2 * n) hd2 (show n ≤ 2 * n by omega)
    have m3 := avg_dep_sq (d := d) (L := 2 * n) hd2 (show n + n ≤ 2 * n by omega)
    have c1 : 1 / (2 * lam) * avg (fun w : Config d (2 * n) => ((dep w n : ℝ) - vel d * n) ^ 2) ≤
        1 / (2 * lam) * (4 * n) := mul_le_mul_of_nonneg_left m2 (by positivity)
    have c2 : 1 / (4 * lam) * avg (fun w : Config d (2 * n) =>
        ((dep w (n + n) : ℝ) - vel d * (n + n : ℕ)) ^ 2) ≤ 1 / (4 * lam) * (4 * (n + n : ℕ)) :=
      mul_le_mul_of_nonneg_left m3 (by positivity)
    have e3 : 1 / (2 * lam) * (4 * (n : ℝ)) + 1 / (4 * lam) * (4 * ((n + n : ℕ) : ℝ)) =
        4 * n / lam := by
      push_cast; field_simp; ring
    linarith
  have hfin : 4 * (2 * (3 * chi q * 1) + 2 * (3 * chi q * (3 / 2 + 3 / 4 * lam + 4 * n / lam))) ≤
      100 * chi q * (1 + lam + n / lam) := by
    have hnl : 0 ≤ (n : ℝ) / lam := div_nonneg hn0 hlam.le
    have : 4 * (n : ℝ) / lam = 4 * (n / lam) := by ring
    rw [this]
    nlinarith [mul_nonneg hχ hlam.le, mul_nonneg hχ hnl]
  linarith

end Kpz.Singlet
