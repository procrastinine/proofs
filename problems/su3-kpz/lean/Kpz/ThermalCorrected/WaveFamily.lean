import Kpz.ThermalCorrected.CutTransfer

/-!
# Waves of operators at different cuts

Consider one operator for each cut of a chain. The second moment of a sum of these
operators with bounded coefficients is of the order of the number of cuts if operators at distant
cuts are almost orthogonal. It is sufficient that this is true for
one of the two orders of the cuts.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCorrected

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H K : Matrix ι ι ℂ} {β w w' : ℝ} {N : ℕ} {Q Q' : Fin N → Matrix ι ι ℂ}

/-- A bound for all sums with bounded coefficients. -/
def Waves (K : Matrix ι ι ℂ) (β : ℝ) (Q : Fin N → Matrix ι ι ℂ) (w : ℝ) : Prop :=
  ∀ c : Fin N → ℂ, (∀ x, ‖c x‖ ≤ 1) → thermalNorm K β (∑ x, c x•Q x) ≤ w*Real.sqrt N

namespace Waves

omit [Nonempty ι] in
theorem mono (h : Waves K β Q w) (hw : w ≤ w') : Waves K β Q w' := fun c hc =>
  (h c hc).trans (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _))

theorem add (hK : Kᴴ = K) (h : Waves K β Q w) (h' : Waves K β Q' w') : Waves K β (fun x => Q x+Q' x) (w+w') := fun c hc => by
  have h₁ : ∑ x, c x•(Q x+Q' x) = ∑ x, c x•Q x+∑ x, c x•Q' x := by simp only [smul_add,sum_add_distrib]
  rw [h₁,add_mul]
  exact (thermalNorm_add K β _ _ hK).trans (add_le_add (h c hc) (h' c hc))

/-- Finite sums of operators in a Gibbs state. -/
theorem norm_sum {κ : Type} (s : Finset κ) (hK : Kᴴ = K) (f : κ → Matrix ι ι ℂ) :
    thermalNorm K β (∑ i ∈ s, f i) ≤ ∑ i ∈ s, thermalNorm K β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [thermalNorm]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (thermalNorm_add K β _ _ hK).trans (add_le_add le_rfl ih)

/-- Small operators, without a condition of orthogonality. -/
theorem of_size (hK : Kᴴ = K) (h : ∀ x, thermalNorm K β (Q x) ≤ w) (hw : 0 ≤ w) : Waves K β Q (Real.sqrt N*w) := fun c hc => by
  refine (norm_sum univ hK _).trans ((sum_le_sum (g:=fun _ => w) fun x _ => ?_).trans ?_)
  · rw [thermalNorm_smul K β (Q x) hK]
    exact (mul_le_of_le_one_left (thermalNorm_nonneg _ _ _) (hc x)).trans (h x)
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_right_comm,Real.mul_self_sqrt (Nat.cast_nonneg N)]

/-- An average of families satisfies the same bound. -/
theorem average (hK : Kᴴ = K) {J : Type} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) {f : J → Fin N → Matrix ι ι ℂ}
    (h : ∀ j, Waves K β (f j) w) : Waves K β (fun x => ∑ j, (p j : ℂ)•f j x) w := fun c hc => by
  have h₁ : ∑ x, c x•∑ j, (p j : ℂ)•f j x = ∑ j, (p j : ℂ)•∑ x, c x•f j x := by
    simp only [smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => smul_comm _ _ _
  rw [h₁]
  refine (norm_sum univ hK _).trans ((sum_le_sum (g:=fun j => p j*(w*Real.sqrt N)) fun j _ => ?_).trans ?_)
  · rw [thermalNorm_smul K β _ hK,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp j)]
    exact mul_le_mul_of_nonneg_left (h j c hc) (hp j)
  · rw [← sum_mul,hs,one_mul]

theorem count_near (g : ℕ) (x : Fin N) : (univ.filter fun y : Fin N => y.val < x.val+g ∧ x.val < y.val+g).card ≤ 2*g := by
  have h₁ : (univ.filter fun y : Fin N => y.val < x.val+g ∧ x.val < y.val+g).card ≤ (Finset.Ico (x.val+1-g) (x.val+g)).card := by
    refine card_le_card_of_injOn Fin.val (fun y hy => ?_) (fun _ _ _ _ h => Fin.ext h)
    rw [mem_coe,mem_filter] at hy
    rw [mem_coe,Finset.mem_Ico]
    omega
  refine h₁.trans ?_
  rw [Nat.card_Ico]
  omega

omit [Nonempty ι] in
theorem pair_flip (hK : Kᴴ = K) (A B : Matrix ι ι ℂ) : ‖gibbs K β (Aᴴ*B)‖ = ‖gibbs K β (Bᴴ*A)‖ := by
  have h₁ := gibbs_star K (Bᴴ*A) β hK
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at h₁
  rw [← h₁]
  exact norm_star _

omit [Nonempty ι] in
theorem pair_sum (c : Fin N → ℂ) (Q : Fin N → Matrix ι ι ℂ) : gibbs K β ((∑ x, c x•Q x)ᴴ*∑ x, c x•Q x) =
    ∑ x, ∑ y, star (c x)*c y*gibbs K β ((Q x)ᴴ*Q y) := by
  let f : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
    { toFun := gibbs K β, map_add' := fun X Y => gibbs_add K X Y β, map_smul' := fun z X => gibbs_smul K X β z }
  have hf (X : Matrix ι ι ℂ) : gibbs K β X = f X := rfl
  simp only [hf]
  rw [conjTranspose_sum,sum_mul,map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

/-- Operators at distant cuts are almost orthogonal. -/
theorem of_gap (hK : Kᴴ = K) {g : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (hw : 0 ≤ w) (h : ∀ x, thermalNorm K β (Q x) ≤ w)
    (h' : ∀ x y : Fin N, x.val+g ≤ y.val → ‖gibbs K β ((Q x)ᴴ*Q y)‖ ≤ κ) : Waves K β Q (Real.sqrt (2*g)*w+Real.sqrt (N*κ)) := by
  intro c hc
  have hs (x y : Fin N) : ‖gibbs K β ((Q x)ᴴ*Q y)‖ = ‖gibbs K β ((Q y)ᴴ*Q x)‖ := pair_flip hK _ _
  have h₁ (x y : Fin N) : ‖gibbs K β ((Q x)ᴴ*Q y)‖ ≤ (if y.val < x.val+g ∧ x.val < y.val+g then w^2 else 0)+κ := by
    split_ifs with hxy
    · refine ((thermalNorm_pair K β _ _ hK).trans ?_).trans (le_add_of_nonneg_right hκ)
      rw [sq]
      exact mul_le_mul (h x) (h y) (thermalNorm_nonneg _ _ _) hw
    · rw [zero_add]
      by_cases h₂ : x.val+g ≤ y.val
      · exact h' x y h₂
      · rw [hs]
        exact h' y x (by omega)
  have h₂ : thermalNorm K β (∑ x, c x•Q x)^2 ≤ N*(2*g*w^2+N*κ) := by
    rw [thermalNorm_sq K β _ hK,pair_sum]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => 2*g*w^2+N*κ) fun x _ => ?_).trans ?_))
    · refine (norm_sum_le _ _).trans ((sum_le_sum fun y _ => ?_).trans (?_ : ∑ y : Fin N,
        ((if y.val < x.val+g ∧ x.val < y.val+g then w^2 else 0)+κ) ≤ _))
      · rw [norm_mul,norm_mul,norm_star]
        refine le_trans ?_ (h₁ x y)
        exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul (hc x) (hc y) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      · rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg w)) le_rfl
        exact_mod_cast count_near g x
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h₃ : (Real.sqrt (2*g)*w+Real.sqrt (N*κ))*Real.sqrt N ≥ 0 := by positivity
  refine le_of_sq_le_sq (h₂.trans ?_) h₃
  rw [mul_pow,Real.sq_sqrt hN,mul_comm (N:ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ hN
  have k₁ : (Real.sqrt (2*g)*w)^2 = 2*g*w^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]
  have k₂ : Real.sqrt (N*κ)^2 = N*κ := Real.sq_sqrt (by positivity)
  have k₃ : 0 ≤ Real.sqrt (2*g)*w*Real.sqrt (N*κ) := by positivity
  nlinarith

end Waves
end Kpz.ThermalCorrected
