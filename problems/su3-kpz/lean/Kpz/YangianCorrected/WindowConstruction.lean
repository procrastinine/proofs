import Kpz.YangianCorrected.WindowTrain

/-!
# Constructing rows from interval matrices

The local step at site `j` is the quotient on the last `d+1` sites.
For purposes of estimating the train and interchange equations, one
needs the input interval matrices only up to length `2d+1`. A bound
on the change in a quotient upon shortening its interval supplies a
uniform comparison on all such windows.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Window

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]


def quotient (U : Steps A) (l j : ℕ) := U l (j+1) * (U l j)⁻¹

def truncate (U : Steps A) (d l j : ℕ) := quotient U (max l (j-d)) j

structure Consistent (U : Steps A) (d : ℕ) (ε : ℝ) : Prop where
  empty : ∀ l, U l l = 1
  difference : ∀ l j, l+d ≤ j → j ≤ l+2*d →
    ‖(quotient U l j:A) - quotient U (j-d) j‖ ≤ ε

variable {l m n d : ℕ} {U V : Steps A} {ε : ℝ}

omit [CStarRing A] in
theorem local_truncate (U : Steps A) (d : ℕ) : Local (truncate U d) d := by
  intro l m j hl hj
  unfold truncate
  congr 1
  omega

omit [CStarRing A] in
theorem Consistent.step (h : Consistent U d ε) (hε : 0 ≤ ε)
    (_hl : l ≤ n) (hn : n ≤ l+2*d) :
    ‖(truncate U d l n:A) - quotient U l n‖ ≤ ε := by
  rw [truncate]
  rcases le_total (l+d) n with he|he
  · rw [max_eq_right (by omega : l ≤ n-d),norm_sub_rev]
    exact h.difference _ _ he hn
  · rw [max_eq_left (by omega : n-d ≤ l),sub_self,norm_zero]
    exact hε

/-- The rows with a bounded memory are close to the interval matrices if this is true for all steps. -/
theorem truncate_approx (h : ∀ l, U l l = 1) (hl : l ≤ n)
    (hs : ∀ j, l ≤ j → j < n → ‖(truncate U d l j : A) - quotient U l j‖ ≤ ε) :
    ‖(row (truncate U d) l n : A) - U l n‖ ≤ ((n-l:ℕ):ℝ) * ε := by
  induction n,hl using Nat.le_induction with
  | base => simp [Window.row,product_empty _ le_rfl,h]
  | succ n hl ih =>
    let W := truncate U d
    have he : (U l (n+1) : A) = (quotient U l n : A) * U l n := by
      rw [quotient,← Submonoid.coe_mul,inv_mul_cancel_right]
    rw [he,row_step _ hl,Submonoid.coe_mul,show n+1-l=n-l+1 by omega,Nat.cast_add_one,
      add_mul,one_mul]
    have hb := norm_sub_le_norm_sub_add_norm_sub
      ((W l n:A) * Window.row W l n) ((W l n:A) * U l n) ((quotient U l n:A) * U l n)
    rw [← mul_sub,← sub_mul,CStarRing.norm_coe_unitary_mul,
      CStarRing.norm_mul_coe_unitary] at hb
    exact hb.trans (add_le_add (ih fun j hj hj' => hs j hj (by omega)) (hs n hl (Nat.lt_succ_self n)))

theorem Consistent.approx (h : Consistent U d ε) (hε : 0 ≤ ε)
    (hl : l ≤ n) (hn : n ≤ l+2*d+1) :
    ‖(row (truncate U d) l n : A) - U l n‖ ≤ ((n-l:ℕ):ℝ) * ε :=
  truncate_approx h.empty hl fun _ hj hj' => h.step hε hj (by omega)

theorem Consistent.short (h : Consistent U d ε) (hε : 0 ≤ ε)
    (hl : l ≤ n) (hn : n ≤ l+2*d+1) :
    ‖(row (truncate U d) l n : A) - U l n‖ ≤ (2 * (d:ℝ) + 1) * ε := by
  refine (h.approx hε hl hn).trans (mul_le_mul_of_nonneg_right ?_ hε)
  exact_mod_cast (show n-l ≤ 2*d+1 by omega)

theorem Consistent.train_inside {h : ℕ → ℕ → A} {C E : ℕ → A} {K : ℝ}
    (hu : Consistent U d ε) (hε : 0 ≤ ε) (hK : 0 ≤ K) {L : ℕ} (hL : L ≤ 2*d)
    (he : ShortRange (truncate U d) h d)
    (hshort : ∀ i j, l ≤ i → j ≤ n → i+L ≤ j → j ≤ i+2*d+1 →
      ‖(U i j : A) * (energy h i j + C i) - (energy h i j + E j) * U i j‖ ≤ ε ∧
      ‖energy h i j + C i‖ + ‖energy h i j + E j‖ ≤ K)
    (hn : l + L ≤ n) :
    ‖train (truncate U d) h C E l n‖ ≤
      (2 * ((n-l:ℕ):ℝ) + 1) * (1+(2*(d:ℝ)+1)*K) * ε := by
  rw [mul_assoc]
  apply train_bound_inside (local_truncate _ _) he C E (by positivity) hL _ hn
  intro k j hk' hj' hk hj
  obtain ⟨hv,hc⟩ := hshort k j hk' hj' hk hj
  have hb := hu.short hε (by omega : k ≤ j) hj
  let X := energy h k j + C k
  let Y := energy h k j + E j
  let Δ : A := (row (truncate U d) k j:A) - U k j
  have ht : Window.train (truncate U d) h C E k j =
      (U k j * X - Y * U k j) + (Δ * X - Y * Δ) := by
    unfold Window.train X Y Δ
    noncomm_ring
  rw [ht]
  refine (norm_add_le ..).trans ((add_le_add hv ((norm_sub_le ..).trans
    (add_le_add (norm_mul_le ..) (norm_mul_le ..)))).trans ?_)
  have hw := mul_le_mul hb hc (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  change ‖Δ‖ * (‖X‖ + ‖Y‖) ≤ _ at hw
  linarith only [hw]

theorem Consistent.train {h : ℕ → ℕ → A} {C E : ℕ → A} {K : ℝ}
    (hu : Consistent U d ε) (hε : 0 ≤ ε) (hK : 0 ≤ K) {L : ℕ} (hL : L ≤ 2*d)
    (he : ShortRange (truncate U d) h d)
    (hshort : ∀ l n, l+L ≤ n → n ≤ l+2*d+1 →
      ‖(U l n : A) * (energy h l n + C l) - (energy h l n + E n) * U l n‖ ≤ ε ∧
      ‖energy h l n + C l‖ + ‖energy h l n + E n‖ ≤ K)
    (hn : l + L ≤ n) :
    ‖train (truncate U d) h C E l n‖ ≤
      (2 * ((n-l:ℕ):ℝ) + 1) * (1+(2*(d:ℝ)+1)*K) * ε := by
  exact hu.train_inside hε hK hL he (fun i j _ _ => hshort i j) hn

theorem product_error (P Q R S : unitary A) :
    ‖(P : A) * Q - (R : A) * S‖ ≤ ‖(P:A)-R‖ + ‖(Q:A)-S‖ := by
  have he := norm_sub_le_norm_sub_add_norm_sub
    ((P:A) * Q) ((R:A) * Q) ((R:A) * S)
  rw [← sub_mul,← mul_sub,CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul] at he
  exact he

theorem Consistent.interchange_inside (hu : Consistent U d ε) (hv : Consistent V d ε)
    (hε : 0 ≤ ε) (he : Separate (truncate U d) (truncate V d) d)
    (hf : Separate (truncate V d) (truncate U d) d) (K : unitary A)
    (hshort : ∀ i j, l ≤ i → j ≤ n → i ≤ j → j ≤ i+2*d+1 →
      ‖(U i j : A) * V i j * K - K * ((V i j:A) * U i j)‖ ≤ ε)
    (hl : l ≤ n) :
    ‖mismatch (truncate U d) (truncate V d) K l n‖ ≤
      (2 * ((n-l:ℕ):ℝ) + 1) * (8*(d:ℝ)+5) * ε := by
  rw [mul_assoc]
  apply Window.interchange_inside (local_truncate _ _) (local_truncate _ _) he hf K
    (by positivity) _ hl
  intro b j hb' hj' hb hj
  let X := row (truncate U d) b j
  let Y := row (truncate V d) b j
  have ha := hu.short hε hb hj
  have hc := hv.short hε hb hj
  have h₁ := (product_error X Y (U b j) (V b j)).trans (add_le_add ha hc)
  have h₂ := (product_error Y X (V b j) (U b j)).trans (add_le_add hc ha)
  have ht := norm_sub_le_norm_sub_add_norm_sub
    ((X:A) * Y * K) ((U b j:A) * V b j * K) ((K:A) * ((Y:A) * X))
  have hs := norm_sub_le_norm_sub_add_norm_sub
    ((U b j:A) * V b j * K) ((K:A) * ((V b j:A) * U b j)) ((K:A) * ((Y:A) * X))
  rw [← sub_mul,CStarRing.norm_mul_coe_unitary] at ht
  rw [← mul_sub,CStarRing.norm_coe_unitary_mul,norm_sub_rev ((V b j:A)*U b j)] at hs
  exact ht.trans ((add_le_add h₁ (hs.trans (add_le_add (hshort _ _ hb' hj' hb hj)
    h₂))).trans_eq (by ring))

theorem Consistent.interchange (hu : Consistent U d ε) (hv : Consistent V d ε)
    (hε : 0 ≤ ε) (he : Separate (truncate U d) (truncate V d) d)
    (hf : Separate (truncate V d) (truncate U d) d) (K : unitary A)
    (hshort : ∀ l n, l ≤ n → n ≤ l+2*d+1 →
      ‖(U l n : A) * V l n * K - K * ((V l n:A) * U l n)‖ ≤ ε)
    (hl : l ≤ n) :
    ‖mismatch (truncate U d) (truncate V d) K l n‖ ≤
      (2 * ((n-l:ℕ):ℝ) + 1) * (8*(d:ℝ)+5) * ε := by
  exact hu.interchange_inside hv hε he hf K (fun i j _ _ => hshort i j) hl

/-- Far from the endpoints the exact join is uniformly close to
the identity as soon as the interval matrices have this property on
a window of length `2d`. -/
theorem Consistent.join_near_one (hu : Consistent U d ε) (hε : 0 ≤ ε)
    {b : ℝ} (hj : ∀ m k, m+d = k →
      ‖(U m (k+d) : A) - (U k (k+d) : A) * U m k‖ ≤ b)
    {k : ℕ} (hl : l+d ≤ k) (hk : k+d ≤ n) :
    ‖(join (truncate U d) l k n : A) - 1‖ ≤ b + (6 * (d:ℝ) + 3) * ε := by
  let m := k-d
  have hm : m+d = k := by unfold m; omega
  rw [(local_truncate U d).join_exact (by omega : l ≤ m) hm.le hk]
  have hs := (split_norm (truncate U d) m k (k+d) 1).symm
  simp only [Submonoid.coe_one,mul_one] at hs
  rw [hs]
  let W := truncate U d
  have h₁ := hu.short hε (by omega : m ≤ k+d) (by omega)
  have h₂ := hu.short hε (by omega : k ≤ k+d) (by omega)
  have h₃ := hu.short hε (by omega : m ≤ k) (by omega)
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (row W m (k+d):A) (U m (k+d)) ((row W k (k+d):A) * row W m k)
  have hv := norm_sub_le_norm_sub_add_norm_sub
    (U m (k+d):A) ((U k (k+d):A) * U m k) ((row W k (k+d):A) * row W m k)
  rw [norm_sub_rev ((U k (k+d):A) * U m k)] at hv
  exact ht.trans ((add_le_add h₁ (hv.trans (add_le_add (hj m k hm)
    ((product_error _ _ _ _).trans (add_le_add h₂ h₃))))).trans_eq (by ring))

end Window
end Kpz.Yangian.Corrected
