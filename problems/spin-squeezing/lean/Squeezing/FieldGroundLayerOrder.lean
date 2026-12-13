module

public import Squeezing.FieldGroundLayerParity

@[expose] public section

/-!
# Planar order of a pair of mixing ferromagnets

The energy of the aligned product forces large planar fluctuations
within the layers whenever the axial terms and the interlayer bonds
are sufficiently weak. A reflected ground vector has nonnegative
interlayer correlations, so that these fluctuations also appear in
the total spin.
-/

noncomputable section
namespace Squeezing.FieldGround.Layers
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinTraces OAT
  HybridCasimir CollectiveTraces FieldRotation
open scoped InnerProductSpace

variable {n N : ℕ} {ι : Type*} [Fintype ι] {l r : ι → Fin n} {p d : ι → ℝ}
  {a b : Fin n → ℝ} {E : ℝ}

theorem planar_error (l r : ι → Fin n) (p d : ι → ℝ)
    {v : Space n} (hu : ‖v‖=1) :
    |expval (graph l r p d) v - expval (graph l r p (fun _ => 0)) v| ≤
      (∑ i, |d i|)/4 := by
  rw [graph,graph,expval,expval,sum_apply,sum_apply,inner_sum,inner_sum,Complex.re_sum,
    Complex.re_sum,←Finset.sum_sub_distrib,Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change |expval (bond (l i) (r i) (p i) (d i)) v - expval (bond (l i) (r i) (p i) 0) v|
    ≤ |d i| / 4
  rw [bond_energy,bond_energy,zero_div,zero_mul,add_zero,add_sub_cancel_left,
    abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_of_le_one_right (by positivity) (corr_bound z_pauli _ _ hu)

theorem vertical_error (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    {v : Space (n+n)} (hu : ‖v‖=1) :
    let A := ∑ i, bond (first i) (second i) (a i) (b i)
    expval A (plusX (n+n)) - expval A v ≤ (∑ i, (a i+b i))/4 := by
  dsimp only
  rw [expval,expval,sum_apply,sum_apply,inner_sum,inner_sum,Complex.re_sum,
    Complex.re_sum,←Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  change expval (bond (first i) (second i) (a i) (b i)) (plusX (n+n)) -
    expval (bond (first i) (second i) (a i) (b i)) v ≤ _
  rw [bond_product _ _ _ _ (disjoint i i)]
  linarith only [bond_cost (first i) (second i) (ha i) (hb i).le hu]

theorem Mixing.horizontal (w : Mixing l r p) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (hweak : 4*(∑ i, |d i|) + (∑ i, (a i+b i)) ≤ (n:ℝ)/2)
    {v : Space (n+n)} (g : Ground (model l r p d a b) E v) :
    expval (graph (first ∘ l) (first ∘ r) p (fun _ => 0)) v +
      expval (graph (second ∘ l) (second ∘ r) p (fun _ => 0)) v ≤ -3*(n:ℝ)/8 := by
  have ht := g.minimum (plusX _)
  have he := g.mean
  rw [plusX_norm,one_pow,mul_one,model_split,QuarticThermal.form_add,QuarticThermal.form_add] at ht
  rw [model_split,QuarticThermal.form_add,QuarticThermal.form_add] at he
  have h (t : Fin n → Fin (n+n)) :
      expval (graph (t ∘ l) (t ∘ r) p d) (plusX (n+n)) -
        expval (graph (t ∘ l) (t ∘ r) p d) v ≤
      -(n:ℝ)/4 - expval (graph (t ∘ l) (t ∘ r) p (fun _ => 0)) v +
        (∑ i, |d i|)/2 := by
    linarith only [w.product t,
      (abs_le.mp (planar_error (t ∘ l) (t ∘ r) p d (plusX_norm _))).2,
      (abs_le.mp (planar_error (t ∘ l) (t ∘ r) p d g.unit)).1]
  linarith only [ht,he,h first,h second,vertical_error ha hb g.unit,hweak]

theorem Mixing.moment (w : Mixing l r p) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (hweak : 4*(∑ i, |d i|) + (∑ i, (a i+b i)) ≤ (n:ℝ)/2)
    {κ : Type*} [Fintype κ] {s : κ → ℝ} (hs : ∀ i, 0 ≤ s i) (x : κ → Space n)
    (g : Ground (model l r p d a b) E ((halves n).packet s x x)) :
    let v := (halves n).packet s x x
    (n:ℝ)^2/8 ≤ ‖jx (n+n) v‖^2 + ‖jy (n+n) v‖^2 := by
  dsimp only
  rw [x_halfSpin,jy,y_halfSpin]
  have hx := paired_order x_pauli right_x hs x
  have hy := paired_order y_pauli right_y hs x
  dsimp only at hx hy
  have hm := mul_le_mul_of_nonneg_left (w.horizontal ha hb hweak g) (Nat.cast_nonneg n)
  linarith only [hm,hx,hy,w.planar first g.unit,w.planar second g.unit]

theorem quarter_order {H : Op N} (hc : Commute H (jz N))
    {v : Space N} (g : Ground H E v) {m : ℝ}
    (ht : 2*m ≤ ‖jx N v‖^2 + ‖jy N v‖^2) :
    ∃ u, Ground H E u ∧ m ≤ ‖jx N u‖^2 := by
  by_cases h : m ≤ ‖jx N v‖^2
  · exact ⟨v,g,h⟩
  refine ⟨rot (-(Real.pi/2)) v, ground_of_minimum g.symmetric g.minimum ?_ ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←norm_square,rot_inner,norm_square,g.unit]
  · rw [expval,charge_rotation hc,rot_inner]
    exact g.mean
  rw [x_quarter_turn,←norm_square,rot_inner,norm_square]
  linarith only [h,ht]

theorem Mixing.ground_order (w : Mixing l r p) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (hweak : 4*(∑ i, |d i|) + (∑ i, (a i+b i)) ≤ (n:ℝ)/2)
    {v : Space (n+n)} (g : Ground (model l r p d a b) E v) :
    ∃ u, Ground (model l r p d a b) E u ∧
      1/64 * ((n+n:ℕ):ℝ)^2 ≤ ‖jx (n+n) u‖^2 := by
  have hi := interface l r p d ha hb 0
  rw [show field (model l r p d a b) (jx (n+n)) 0 = model l r p d a b by simp [field]] at hi
  obtain ⟨s,x,hs,hg⟩ := selfcopy hi g
  refine quarter_order (conserved _ _ _ _ _ _) hg ?_
  rw [Nat.cast_add]
  refine le_trans (le_of_eq ?_) (w.moment ha hb hweak hs x hg)
  ring

end Squeezing.FieldGround.Layers
