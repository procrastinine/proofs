import Kpz.YangianCorrected.Windows

/-!
# Uniform accumulation of errors in rows of local steps

The train and interchange equations both have a defect at every
length. To add one site, transport the preceding defect by a unitary
and estimate the difference. Only a fixed terminal interval is needed
for that difference, so the total error grows at most linearly.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Window

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]


variable {D : ℕ → ℕ → A} {U : Steps A} {l d m n L : ℕ} {ε : ℝ}

def increment (D : ℕ → ℕ → A) (U : Steps A) (l n : ℕ) :=
  D l (n+1) - (U l n : A) * D l n

theorem accumulate_inside (hε : 0 ≤ ε) (hL : L ≤ d)
    (hshort : ∀ a b, l ≤ a → b ≤ n → a + L ≤ b → b ≤ a + d + 1 → ‖D a b‖ ≤ ε)
    (hstep : ∀ l m n, l ≤ m → m + d = n →
      ‖increment D U l n‖ = ‖increment D U m n‖)
    (hn : l + L ≤ n) :
    ‖D l n‖ ≤ (2 * ((n-l : ℕ):ℝ) + 1) * ε := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact (hshort l _ le_rfl le_rfl le_rfl (by omega)).trans
      (le_mul_of_one_le_left hε (by simp only [le_add_iff_nonneg_left]; positivity))
  | succ n hn ih =>
    by_cases hs : n ≤ l+d
    · exact (hshort l _ le_rfl le_rfl (by omega) (by omega)).trans
        (le_mul_of_one_le_left hε (by simp only [le_add_iff_nonneg_left]; positivity))
    let k := n-d
    have hk : k+d = n := by unfold k; omega
    have hb : ‖increment D U k n‖ ≤ ε+ε := by
      rw [increment]
      exact (norm_sub_le ..).trans (add_le_add (hshort _ _ (by omega) (by omega) (by omega) (by omega))
        ((CStarRing.norm_coe_unitary_mul ..).trans_le (hshort _ _ (by omega) (by omega) (by omega) (by omega))))
    rw [← hstep l k n (by omega) hk] at hb
    have hv := norm_le_norm_sub_add (D l (n+1)) ((U l n : A) * D l n)
    rw [← increment,CStarRing.norm_coe_unitary_mul] at hv
    rw [show n+1-l = n-l+1 by omega,Nat.cast_add_one]
    have hi := ih (fun a b h₁ h₂ => hshort _ _ h₁ (by omega))
    linarith only [hi,hv,hb]

theorem accumulate (hε : 0 ≤ ε) (hL : L ≤ d)
    (hshort : ∀ l n, l + L ≤ n → n ≤ l + d + 1 → ‖D l n‖ ≤ ε)
    (hstep : ∀ l m n, l ≤ m → m + d = n →
      ‖increment D U l n‖ = ‖increment D U m n‖)
    (hn : l + L ≤ n) :
    ‖D l n‖ ≤ (2 * ((n-l : ℕ):ℝ) + 1) * ε := by
  exact accumulate_inside (U:=U) hε hL (fun a b _ _ => hshort a b) hstep hn

/-- Registers are distinct. A step and a sufficiently early step in
the other row have disjoint physical supports. -/
def Separate (W V : Steps A) (d : ℕ) : Prop :=
  ∀ ⦃l i k j : ℕ⦄, l ≤ i → k ≤ j → i+d < j → Commute (W l i : A) (V k j : A)

def advance (W V : Steps A) (l n : ℕ) :=
  W l n * (row W l n * V l n * (row W l n)⁻¹)

variable {W V : Steps A}

omit [CStarRing A] in
theorem advance_row (W V : Steps A) (hl : l ≤ n) :
    row W l (n+1) * row V l (n+1) = advance W V l n * (row W l n * row V l n) := by
  rw [row_step _ hl,row_step _ hl,advance]
  group

omit [CStarRing A] in
theorem advance_eq (hw : Local W d) (hv : Local V d) (he : Separate W V d)
    (hl : l ≤ m) (hm : m + 2*d ≤ n) : advance W V l n = advance W V m n := by
  rw [advance,advance,hw hl (by omega : m + d ≤ n),hv hl (by omega : m + d ≤ n)]
  congr 1
  apply Subtype.ext
  exact hw.conjugate_end (X:=(V m n:A)) hl hm (fun _ _ hi hj => he hi (by omega) hj)

def mismatch (W V : Steps A) (K : A) (l n : ℕ) :=
  ((row W l n * row V l n : unitary A) : A) * K -
    K * ((row V l n * row W l n : unitary A) : A)

theorem mismatch_step (W V : Steps A) (K : A) (hl : l ≤ n) :
    ‖increment (mismatch W V K) (advance W V) l n‖ =
      ‖(advance W V l n : A) * K - K * (advance V W l n : A)‖ := by
  rw [increment,mismatch,mismatch,advance_row _ _ hl,advance_row V W hl,
    ← CStarRing.norm_mul_coe_unitary
      ((advance W V l n : A) * K - K * (advance V W l n : A)) (row V l n * row W l n)]
  simp only [Submonoid.coe_mul]
  congr 1
  noncomm_ring

theorem interchange_inside (hw : Local W d) (hv : Local V d) (he : Separate W V d)
    (hf : Separate V W d) (K : A) (hε : 0 ≤ ε)
    (hshort : ∀ a b, l ≤ a → b ≤ n → a ≤ b → b ≤ a + 2*d + 1 → ‖mismatch W V K a b‖ ≤ ε)
    (hn : l ≤ n) : ‖mismatch W V K l n‖ ≤ (2 * ((n-l : ℕ):ℝ) + 1) * ε := by
  refine accumulate_inside (U:=advance W V) hε (Nat.zero_le (2*d)) hshort ?_ hn
  intro b k j hb hj
  rw [mismatch_step _ _ _ (by omega : b ≤ j),mismatch_step _ _ _ (by omega : k ≤ j),
    advance_eq hw hv he hb hj.le,advance_eq hv hw hf hb hj.le]

theorem interchange (hw : Local W d) (hv : Local V d) (he : Separate W V d)
    (hf : Separate V W d) (K : A) (hε : 0 ≤ ε)
    (hshort : ∀ l n, l ≤ n → n ≤ l + 2*d + 1 → ‖mismatch W V K l n‖ ≤ ε)
    (hn : l ≤ n) : ‖mismatch W V K l n‖ ≤ (2 * ((n-l : ℕ):ℝ) + 1) * ε := by
  exact interchange_inside hw hv he hf K hε (fun a b _ _ => hshort a b) hn

end Window
end Kpz.Yangian.Corrected
