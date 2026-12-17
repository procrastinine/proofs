import Kpz.ThermalState.BlockFinite
import Kpz.ThermalState.BlockTilt
import Kpz.ThermalState.MarkFree

/-!
# Long blocks under a finite renewal law

Before conditioning on the endpoint, each possible block start costs
at most the original exponential moment times the uniform renewal
bound. Conditioning changes this estimate by a fixed factor. A bond
marked in advance needs no factor proportional to the interval length.
-/

noncomputable section
open Finset Real Kpz.ThermalState.Block

namespace Kpz.ThermalTransport

def lengthCost (z : ℝ) (js : List ℕ) := (js.map fun j => z^(j+1)).sum

variable {z : ℝ} {j l n : ℕ} {js : List ℕ}

theorem lengthCost_nonneg (hz : 0 ≤ z) (js : List ℕ) :
    0 ≤ lengthCost z js := by
  induction js with
  | nil => simp [lengthCost]
  | cons j js ih =>
    change 0 ≤ z^(j+1) + lengthCost z js
    exact add_nonneg (by positivity) ih

theorem lengthCost_large (hz : 1 ≤ z) (hj : j ∈ js) (hl : l ≤ j+1) :
    z^l ≤ lengthCost z js := by
  induction js with
  | nil => simp at hj
  | cons k ks ih =>
    change _ ≤ z^(k+1) + lengthCost z ks
    rcases List.mem_cons.mp hj with rfl|hj
    · exact (pow_le_pow_right₀ hz hl).trans (le_add_of_nonneg_right
        (lengthCost_nonneg (by linarith) _))
    · exact (ih hj).trans (le_add_of_nonneg_left (by positivity))

namespace Renewal

variable (L : Law)

theorem unconditioned_cost (hz : 1 < z) (hs : Summable (fun j => L.w j * z^(j+1)))
    (n : ℕ) :
    ∑ js ∈ pieces n, L.product js * lengthCost z js ≤
      n * ((L.c+L.K) * ∑' j, L.w j * z^(j+1)) := by
  have hp := zero_lt_one.trans hz
  let M := ∑' j, L.w j * z^(j+1)
  have hm : 0 ≤ M := tsum_nonneg fun j => mul_nonneg (L.wpos _).le (by positivity)
  have hu : 0 ≤ L.c+L.K := add_nonneg L.cpos.le L.bound
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [pieces,lengthCost]
    | succ n =>
      rw [sum_pieces]
      have h₁ (j) (hj : j ∈ range (n+1)) :
          ∑ js ∈ pieces (n-j), L.product (j::js) * lengthCost z (j::js) ≤
            (L.c+L.K) * (L.w j * z^(j+1)) + L.w j * (n*((L.c+L.K)*M)) := by
        have hrec := ih (n-j) (by omega)
        have he (js : List ℕ) :
            L.product (j::js) * lengthCost z (j::js) =
              (L.w j*z^(j+1))*L.product js + L.w j*(L.product js*lengthCost z js) := by
          rw [Law.product_cons]
          change _ * (z^(j+1)+lengthCost z js) = _
          ring
        simp only [he,sum_add_distrib,← Finset.mul_sum,L.product_mass]
        rw [mul_comm (L.c+L.K)]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (L.upper _) (mul_nonneg (L.wpos _).le (by positivity)))
          (mul_le_mul_of_nonneg_left (hrec.trans (by gcongr; omega)) (L.wpos _).le)
      have h₂ : ∑ j ∈ range (n+1), L.w j * z^(j+1) ≤ M :=
        hs.sum_le_tsum _ fun j _ => mul_nonneg (L.wpos _).le (by positivity)
      have h₃ : ∑ j ∈ range (n+1), L.w j ≤ 1 := sub_nonneg.mp (L.survival_nonneg _)
      refine (Finset.sum_le_sum h₁).trans ?_
      rw [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left h₂ hu)
        (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (n:ℝ)*((L.c+L.K)*M)))).trans_eq
        (by rw [Nat.cast_succ]; unfold M; ring)

theorem typical_composition :
    ∃ z C : ℝ, 1 < z ∧ 0 < C ∧ ∀ n : ℕ,
      ∑ js ∈ pieces n, L.conditioned n js * lengthCost z js ≤ C*n := by
  obtain ⟨z,hz,hs⟩ := L.exponential_moment
  obtain ⟨b,hb,hl⟩ := L.lower
  have hp := zero_lt_one.trans hz
  let A := (L.c+L.K) * ∑' j, L.w j * z^(j+1)
  have ha : 0 ≤ A := mul_nonneg (add_nonneg L.cpos.le L.bound)
    (tsum_nonneg fun j => mul_nonneg (L.wpos _).le (by positivity))
  refine ⟨z,A/b+1,hz,by positivity,fun n => ?_⟩
  simp only [Law.conditioned,div_mul_eq_mul_div,← Finset.sum_div]
  calc
    _ ≤ n*A/b := (div_le_div_of_nonneg_right (unconditioned_cost L hz hs n) (L.upos _).le).trans
      (div_le_div_of_nonneg_left (by positivity) hb (hl n))
    _ ≤ _ := by rw [mul_div_assoc,mul_comm]; gcongr; linarith

/-- The probability of a mark, including the two endpoint constraints.
Only marks fitting in the available margins are included in sums. -/
def chance (l r : ℕ) (m : Mark) :=
  L.u (l-Mark.left m) * L.u (r-Mark.right m) * L.markRaw m / L.u (l+r+2)

theorem chance_pos (l r : ℕ) (m : Mark) : 0 < chance L l r m :=
  div_pos (mul_pos (mul_pos (L.upos _) (L.upos _)) (L.raw_pos _)) (L.upos _)

theorem chance_eq (l r : ℕ) (m : Mark) (hm : m ∈ fitting l r) :
    (chance L l r m:ℂ) = L.bridge l r m / (L.u (l+r+2):ℂ) := by
  obtain ⟨hl,hr⟩ := (fit_iff _ _ _).mp hm
  simp only [chance,Law.bridge,Law.outside,ite_eq_left hl,ite_eq_left hr,
    Complex.ofReal_div,Complex.ofReal_mul]

theorem typical_mark :
    ∃ z C : ℝ, 1 < z ∧ 0 < C ∧ ∀ l r,
      ∑ m ∈ fitting l r, chance L l r m * z ^ Mark.width m ≤ C := by
  obtain ⟨A,q,hA,hq,hq',he⟩ := L.raw_geometric
  obtain ⟨b,hb,hb'⟩ := L.lower
  obtain ⟨z,hz,hz'⟩ := _root_.exists_between (show 1 < 1/q from (lt_div_iff₀ hq).mpr (by simpa using hq'))
  have hz₀ := zero_lt_one.trans hz
  have h : q*z < 1 := by rwa [mul_comm,← lt_div_iff₀ hq]
  have hs : Summable (fun m => (q*z)^Mark.width m) := by
    have ht := width_moment (mul_pos hq hz₀) h 0
    simp only [pow_zero,mul_one] at ht
    exact Summable.sum _ ht ht
  let D := (L.c+L.K)^2*A/b
  have hd : 0 ≤ D := by unfold D; positivity
  have hp (m : Mark) : 0 ≤ D * (q*z)^Mark.width m := by positivity
  have ht := hs.mul_left D
  refine ⟨z,(∑' m, D * (q*z)^Mark.width m)+1,
    hz,add_pos_of_nonneg_of_pos (tsum_nonneg hp) one_pos,fun l r => ?_⟩
  refine le_trans ?_ ((ht.sum_le_tsum (fitting l r) fun m _ => hp m).trans (le_add_of_nonneg_right zero_le_one))
  refine Finset.sum_le_sum fun m hm => ?_
  have hu : 0 ≤ L.c+L.K := add_nonneg L.cpos.le L.bound
  have hm' := (mul_le_mul (L.upper (l-Mark.left m)) (L.upper (r-Mark.right m))
    (L.upos _).le hu)
  have ha := mul_le_mul hm' (he m) (L.raw_pos _).le (by positivity)
  unfold chance D
  refine (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right ha
    (L.upos (l+r+2)).le).trans
    (div_le_div_of_nonneg_left (by positivity) hb (hb' _))) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem few_marks (l r k : ℕ) :
    ((fitting l r).filter (fun m => Mark.width m ≤ k)).card ≤ 2*(k+1)^2 := by
  have he : ((fitting l r).filter fun m => Mark.width m ≤ k) ⊆ fitting k k := by
    intro m hm
    rw [fit_iff]
    have h := (mem_filter.mp hm).2
    unfold Mark.width at h
    omega
  refine (card_le_card he).trans ?_
  unfold fitting
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
    (by rw [card_product,card_range]; ring))

end Renewal
end Kpz.ThermalTransport
