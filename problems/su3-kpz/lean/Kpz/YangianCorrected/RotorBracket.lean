import Kpz.YangianCorrected.RotorShift

/-!
# Double commutators

The exchange relation writes the commutator of two entries as a difference
of products divided by the distance of the rapidities. At a large distance
this gains a factor. Interpolation carries the gain to bounded rapidities.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Pencil
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Rotor
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {K δ : ℝ} (G : Rotor α K δ)

theorem lie_hs_add (F X Y : Mat α) :
    normalizedHS ⁅X+Y,F⁆ ≤ normalizedHS ⁅X,F⁆ + normalizedHS ⁅Y,F⁆ := by
  rw [add_lie]
  exact normalizedHS_add_le _ _

theorem lie_hs_smul (F : Mat α) (z : ℂ) (X : Mat α) :
    normalizedHS ⁅z•X,F⁆ = ‖z‖*normalizedHS ⁅X,F⁆ := by
  rw [smul_lie,hs_smul]

def lieSeminorm (F : Mat α) : Seminorm ℂ (Mat α) :=
  Seminorm.of (fun X => normalizedHS ⁅X,F⁆) (lie_hs_add F) (lie_hs_smul F)

theorem lie_hs_mul (F X Y : Mat α) :
    normalizedHS ⁅X*Y,F⁆ ≤ ‖X‖*normalizedHS ⁅Y,F⁆ + normalizedHS ⁅X,F⁆*‖Y‖ := by
  have h : ⁅X*Y,F⁆ = X*⁅Y,F⁆ + ⁅X,F⁆*Y := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h]
  exact (normalizedHS_add_le _ _).trans (add_le_add (hs_mul_left _ _) (hs_mul_right _ _))

theorem lie_hs_trivial (F X : Mat α) : normalizedHS ⁅X,F⁆ ≤ 2*(‖X‖*normalizedHS F) := by
  rw [Ring.lie_def,two_mul]
  exact (Kpz.Profile.Scatter.hs_sub _ _).trans
    (add_le_add (hs_mul_left _ _) ((hs_mul_right _ _).trans_eq (mul_comm _ _)))

theorem lie_norm (X Y : Mat α) : ‖⁅X,Y⁆‖ ≤ 2*(‖X‖*‖Y‖) := by
  rw [Ring.lie_def,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _)
    ((norm_mul_le _ _).trans_eq (mul_comm _ _)))

theorem block_norm (X : Block (Mat α)) (i j : Fin 2) : ‖X i j‖ ≤ ‖flatten X‖ :=
  norm_entry i j (flatten X)

theorem value_map {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (E : ℕ → V) (m : ℕ) (w : ℂ) :
    value (fun n => f (E n)) m w = f (value E m w) := by
  simp only [value,map_sum,map_smul]

/-- The commutator of two entries as a linear map of the first matrix. -/
def pairMap (Y : Mat α) (i j : Fin 2) : Block (Mat α) →ₗ[ℂ] Mat α where
  toFun X := ⁅X i j,Y⁆
  map_add' X X' := by rw [Matrix.add_apply,add_lie]
  map_smul' z X := by rw [Matrix.smul_apply,smul_lie]; rfl

/-- The commutator with a double commutator at distant rapidities. -/
theorem lie_far (hδ : 0 ≤ δ) (F : Mat α) (w : ℂ) (hw : δ*‖w‖ ≤ 1) (i j k l : Fin 2) :
    ‖w‖*normalizedHS ⁅⁅G.at' w i j,G.at' 0 k l⁆,F⁆ ≤
      12*(drift F (G.at' w) + drift F (G.at' 0)) := by
  have h := G.exchange w 0 i j k l
  rw [sub_zero] at h
  change w • ⁅G.at' w i j,G.at' 0 k l⁆ =
    Complex.I • (G.at' 0 k j*G.at' w i l - G.at' w k j*G.at' 0 i l) at h
  have h₀ (i j) : ‖G.at' 0 i j‖ ≤ 1 := (block_norm _ i j).trans (by simpa using G.at_norm hδ 0)
  have h₁ (i j) : ‖G.at' w i j‖ ≤ 3 := (block_norm _ i j).trans ((G.at_norm hδ w).trans
    ((Real.exp_le_exp.mpr hw).trans (by linarith [Real.exp_one_lt_d9])))
  have hd₀ := drift_nonneg F (G.at' 0)
  have hd₁ := drift_nonneg F (G.at' w)
  have hs (X Y : Mat α) : normalizedHS ⁅X-Y,F⁆ ≤ normalizedHS ⁅X,F⁆ + normalizedHS ⁅Y,F⁆ :=
    map_sub_le_add (lieSeminorm F) X Y
  rw [← lie_hs_smul,h,lie_hs_smul,Complex.norm_I,one_mul]
  refine (hs _ _).trans ((add_le_add (lie_hs_mul F _ _) (lie_hs_mul F _ _)).trans ?_)
  have e₀ (i j) := drift_entry F (G.at' 0) i j
  have e₁ (i j) := drift_entry F (G.at' w) i j
  have t₁ : ‖G.at' 0 k j‖*normalizedHS ⁅G.at' w i l,F⁆ ≤ 1*(2*drift F (G.at' w)) :=
    mul_le_mul (h₀ _ _) (e₁ _ _) (normalizedHS_nonneg _) zero_le_one
  have t₂ : normalizedHS ⁅G.at' 0 k j,F⁆*‖G.at' w i l‖ ≤ (2*drift F (G.at' 0))*3 :=
    mul_le_mul (e₀ _ _) (h₁ _ _) (norm_nonneg _) (by positivity)
  have t₃ : ‖G.at' w k j‖*normalizedHS ⁅G.at' 0 i l,F⁆ ≤ 3*(2*drift F (G.at' 0)) :=
    mul_le_mul (h₁ _ _) (e₀ _ _) (normalizedHS_nonneg _) (by norm_num)
  have t₄ : normalizedHS ⁅G.at' w k j,F⁆*‖G.at' 0 i l‖ ≤ (2*drift F (G.at' w))*1 :=
    mul_le_mul (e₁ _ _) (h₀ _ _) (norm_nonneg _) (by positivity)
  linarith

theorem lie_coarse (F : Mat α) (w : ℂ) (i j k l : Fin 2) {W ρ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hw : ‖w‖ ≤ W) (hρ₁ : 1 ≤ ρ) (h : ℕ) (hs : 1/2 ≤ ρ*Real.sqrt δ) :
    normalizedHS ⁅⁅G.at' w i j,G.at' 0 k l⁆,F⁆ ≤
      4*Real.exp W*(2*ρ*(4*ρ^2)^h)*Real.sqrt δ*(δ^h*normalizedHS F) := by
  have hF := normalizedHS_nonneg F
  have hq := Real.sqrt_nonneg δ
  have hq₂ := Real.sq_sqrt hδ.le
  have hg₀ : ‖G.at' 0 k l‖ ≤ 1 := (block_norm _ k l).trans (by simpa using G.at_norm hδ.le 0)
  have h₁ : 1 ≤ 2*ρ*Real.sqrt δ := by linarith
  have hs' : 1 ≤ 4*ρ^2*δ := by
    have h₂ := mul_self_le_mul_self (by norm_num) h₁
    nlinarith
  have hp : 1 ≤ (4*ρ^2)^h*δ^h := by rw [← mul_pow]; exact one_le_pow₀ hs'
  have hp' : 1 ≤ 2*ρ*Real.sqrt δ*((4*ρ^2)^h*δ^h) := one_le_mul_of_one_le_of_one_le h₁ hp
  have hnw : ‖G.at' w i j‖ ≤ Real.exp W := (block_norm _ i j).trans
    ((G.at_norm hδ.le w).trans (by
      gcongr
      exact (mul_le_of_le_one_left (norm_nonneg _) hδ₁).trans hw))
  have hb₂ : ‖⁅G.at' w i j,G.at' 0 k l⁆‖ ≤ 2*(Real.exp W*1) :=
    (lie_norm _ _).trans (by gcongr)
  refine (lie_hs_trivial F _).trans ?_
  calc _ ≤ 2*(2*(Real.exp W*1)*normalizedHS F)*1 := by rw [mul_one]; gcongr
    _ ≤ 2*(2*(Real.exp W*1)*normalizedHS F)*(2*ρ*Real.sqrt δ*((4*ρ^2)^h*δ^h)) := by gcongr
    _ = _ := by ring

/-- The commutator of two entries almost commutes with every operator that
almost commutes with the entries. -/
theorem lie_bracket (hK : 0 ≤ K) (W : ℝ) (h : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [Fintype α]
    [DecidableEq α] [Nonempty α] {δ : ℝ} (G : Rotor α K δ) (F : Mat α) (w : ℂ) (i j k l : Fin 2),
    0 < δ → δ ≤ 1 → ‖w‖ ≤ W → normalizedHS ⁅⁅G.at' w i j,G.at' 0 k l⁆,F⁆ ≤
      C*Real.sqrt δ*(drift F (G.at' 0) + δ^h*normalizedHS F) := by
  let ρ : ℝ := |W|+2*h+2
  have hρ₁ : 1 ≤ ρ := by
    have := abs_nonneg W
    have : (0:ℝ) ≤ h := by positivity
    simp only [ρ]
    linarith
  have hρ : 0 < ρ := by linarith
  let x (k : ℕ) := node (k+1)
  have hx : Function.Injective x := node_injective.comp (add_left_injective 1)
  have hb (k : ℕ) (hk : k < 2*h+1) : ‖x k‖ ≤ ρ := by
    simp only [x]
    rw [norm_node]
    have h₁ : ((k+1:ℕ):ℝ) ≤ 2*h+1 := by exact_mod_cast hk
    simp only [ρ]
    linarith [abs_nonneg W]
  obtain ⟨D,hD,hi⟩ := interpolation hx (2*h+1) hρ hb
  obtain ⟨D',hD',hw'⟩ := weight_bound x (2*h+1) ρ
  let A := 12*(Real.exp (K+4)+1)
  let C₁ := D'*(4*ρ*A)+4*D
  let C₂ := 4*Real.exp (|W|)*(2*ρ*(4*ρ^2)^h)
  refine ⟨C₁+C₂,by positivity,fun {α} _ _ _ {δ} G F w i j k l hδ hδ₁ hw => ?_⟩
  have hF := normalizedHS_nonneg F
  have h₀ := drift_nonneg F (G.at' 0)
  have hq := Real.sqrt_nonneg δ
  have hq₂ := Real.sq_sqrt hδ.le
  have hwW : ‖w‖ ≤ |W| := hw.trans (le_abs_self W)
  have hn : 0 ≤ Real.sqrt δ*(drift F (G.at' 0) + δ^h*normalizedHS F) := by positivity
  have hg₀ : ‖G.at' 0 k l‖ ≤ 1 := (block_norm _ k l).trans (by simpa using G.at_norm hδ.le 0)
  suffices hh : normalizedHS ⁅⁅G.at' w i j,G.at' 0 k l⁆,F⁆ ≤
        C₁*(Real.sqrt δ*(drift F (G.at' 0) + δ^h*normalizedHS F)) ∨
      normalizedHS ⁅⁅G.at' w i j,G.at' 0 k l⁆,F⁆ ≤
        C₂*(Real.sqrt δ*(drift F (G.at' 0) + δ^h*normalizedHS F)) by
    have hc₁ : 0 ≤ C₁ := by positivity
    have hc₂ : 0 ≤ C₂ := by positivity
    rw [mul_assoc,add_mul]
    rcases hh with hh | hh <;> nlinarith [mul_nonneg hc₁ hn,mul_nonneg hc₂ hn]
  by_cases hs : ρ*Real.sqrt δ ≤ 1/2
  · left
    obtain ⟨R,hR,hr₁,hr₂,hr₃,hr₄⟩ := exists_spacing hρ₁ hδ hs
    have hR₀ : (R:ℂ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
    have hR₁ : (1:ℝ) ≤ R := by exact_mod_cast hR
    have hz : ‖w/R‖ ≤ ρ := by
      rw [norm_div,Complex.norm_natCast]
      refine (div_le_self (norm_nonneg _) hR₁).trans (hwW.trans ?_)
      simp only [ρ]
      linarith [(by positivity : (0:ℝ) ≤ h)]
    let f := pairMap (G.at' 0 k l) i j
    let E (n : ℕ) : Mat α := f (G.coefficient n)
    have hE (z : ℂ) : value E G.degree z = ⁅G.at' z i j,G.at' 0 k l⁆ := value_map f _ _ _
    have he (n : ℕ) : lieSeminorm F (E n) ≤ 4*normalizedHS F*δ^n := by
      have h₁ : ‖G.coefficient n i j‖ ≤ δ^n := (block_norm _ i j).trans
        ((G.decay n).trans (div_le_self (by positivity) (by exact_mod_cast n.factorial_pos)))
      have h₂ : ‖E n‖ ≤ 2*(δ^n*1) := (lie_norm _ _).trans (by gcongr)
      refine (lie_hs_trivial F _).trans ?_
      nlinarith
    have hv := hi _ (lieSeminorm F) E G.degree R (4*normalizedHS F) δ (w/R)
      (by positivity) hδ.le (by positivity) hr₂ hz he
    rw [Complex.ofReal_natCast,mul_div_cancel₀ w hR₀] at hv
    have hc (n : ℕ) (hk : n < 2*h+1) :
        lieSeminorm F (value E G.degree ((R:ℂ)*x n)) ≤
          4*ρ*Real.sqrt δ*(A*drift F (G.at' 0)) := by
      have hn : (R:ℂ)*x n = node (R*(n+1)) := by simp only [x,node]; push_cast; ring
      have hk' : ((n+1:ℕ):ℝ) ≤ ρ := by simpa only [x,norm_node] using hb n hk
      have hnorm : ‖node (R*(n+1))‖ = R*((n+1:ℕ):ℝ) := by rw [norm_node]; push_cast; ring
      have hnR : (R:ℝ) ≤ ‖node (R*(n+1))‖ := by
        rw [hnorm]
        exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_pos n)
      have hj : δ*((R*(n+1):ℕ):ℝ)^2 ≤ 1/4 := by
        refine le_trans ?_ hr₃
        rw [← norm_node,hnorm,mul_comm ρ]
        gcongr
      have hj' : δ*‖node (R*(n+1))‖ ≤ 1 := by
        rw [hnorm]
        calc _ ≤ δ*(R*ρ) := by gcongr
          _ = ρ*R*δ := by ring
          _ ≤ 1 := by linarith
      rw [hn,hE]
      change normalizedHS _ ≤ _
      have hf := G.lie_far hδ.le F (node (R*(n+1))) hj' i j k l
      have hd : drift F (G.at' (node (R*(n+1)))) ≤ Real.exp (K+4)*drift F (G.at' 0) := by
        refine (G.drift_chain hδ.le hK F _ hj).trans ?_
        gcongr
        nlinarith
      have hA : 12*(drift F (G.at' (node (R*(n+1)))) + drift F (G.at' 0)) ≤
          A*drift F (G.at' 0) := by simp only [A]; linarith
      have hp := normalizedHS_nonneg ⁅⁅G.at' (node (R*(n+1))) i j,G.at' 0 k l⁆,F⁆
      have h₂ : (R:ℝ)*normalizedHS ⁅⁅G.at' (node (R*(n+1))) i j,G.at' 0 k l⁆,F⁆ ≤
          A*drift F (G.at' 0) :=
        (mul_le_mul_of_nonneg_right hnR hp).trans (hf.trans hA)
      have hA₀ : 0 ≤ A*drift F (G.at' 0) := by positivity
      calc _ = (R:ℝ)⁻¹*((R:ℝ)*normalizedHS ⁅⁅G.at' (node (R*(n+1))) i j,G.at' 0 k l⁆,F⁆) := by
            field_simp
        _ ≤ (R:ℝ)⁻¹*(A*drift F (G.at' 0)) := by gcongr
        _ ≤ _ := by gcongr
    have hsum : lieSeminorm F (∑ n ∈ range (2*h+1), weight x (2*h+1) n (w/R) •
        value E G.degree (R*x n)) ≤ D'*(4*ρ*Real.sqrt δ*(A*drift F (G.at' 0))) := by
      refine (map_sum_le_sum _ _ _).trans ((Finset.sum_le_sum fun k hk => ?_).trans
        (b:=∑ k ∈ range (2*h+1), ‖weight x (2*h+1) k (w/R)‖*
          (4*ρ*Real.sqrt δ*(A*drift F (G.at' 0)))) ?_)
      · rw [map_smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hc k (mem_range.mp hk)) (norm_nonneg _)
      · rw [← Finset.sum_mul]
        gcongr
        exact hw' _ hz
    have hrem : D*(4*normalizedHS F*(ρ*R*δ)^(2*h+1)) ≤
        4*D*(Real.sqrt δ*(δ^h*normalizedHS F)) := by
      have : (ρ*R*δ)^(2*h+1) ≤ δ^h*Real.sqrt δ := by
        calc _ ≤ (Real.sqrt δ)^(2*h+1) := by gcongr
          _ = _ := by rw [pow_succ,pow_mul,hq₂]
      calc _ ≤ D*(4*normalizedHS F*(δ^h*Real.sqrt δ)) := by gcongr
        _ = _ := by ring
    have ht : lieSeminorm F (value E G.degree w) ≤ 4*D*(Real.sqrt δ*(δ^h*normalizedHS F)) +
        D'*(4*ρ*Real.sqrt δ*(A*drift F (G.at' 0))) := by
      have := map_add_le_add (lieSeminorm F) (value E G.degree w -
        ∑ k ∈ range (2*h+1), weight x (2*h+1) k (w/R) • value E G.degree (R*x k))
        (∑ k ∈ range (2*h+1), weight x (2*h+1) k (w/R) • value E G.degree (R*x k))
      rw [sub_add_cancel] at this
      exact this.trans (add_le_add (hv.trans hrem) hsum)
    rw [hE] at ht
    refine ht.trans ?_
    have h₁ : 0 ≤ Real.sqrt δ*(δ^h*normalizedHS F) := by positivity
    have h₂ : 0 ≤ Real.sqrt δ*drift F (G.at' 0) := by positivity
    have h₃ : 0 ≤ D'*(4*ρ*A) := by positivity
    simp only [C₁]
    nlinarith [mul_nonneg hD.le h₂,mul_nonneg h₃ h₁]
  · right
    have hc := G.lie_coarse F w i j k l hδ hδ₁ hwW hρ₁ h (not_le.mp hs).le
    refine hc.trans ?_
    rw [mul_assoc]
    have : 0 ≤ C₂ := by positivity
    gcongr
    linarith

end Rotor
end Kpz.Yangian.Corrected
