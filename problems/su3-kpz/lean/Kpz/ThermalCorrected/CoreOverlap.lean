import Kpz.ThermalCorrected.CoreTest
import Kpz.ThermalCorrected.PairExpansion
import Kpz.ThermalCorrected.EndWeight

/-!
# Overlaps in infinite volume as sums over four cells

The overlap of a current with an extensive operator in a long chain
converges to a sum over the four cells around the current. The weight of
a group is its probability times the number of cells per site.
-/

noncomputable section

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window Kpz.ThermalState.Block Renewal
open Matrix Finset Filter
open scoped Kronecker Matrix.Norms.L2Operator Topology
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i m : ℕ} [NeZero d] {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Z η β)} {M : Obs d 2}

/-- The symmetrized product of two operators. -/
def symProduct {α : Type} [Fintype α] (J X : Matrix α α ℂ) : Matrix α α ℂ :=
  (2:ℂ)⁻¹ • (J*X + X*J)

lemma symTest_product {α : Type} [Fintype α] [DecidableEq α] (P J X : Matrix α α ℂ) :
    symTest P J X = ntr (P * symProduct J X) := by
  rw [symTest_eq,symProduct,Matrix.mul_smul,ntr_smul,Matrix.mul_add,ntr_add,div_eq_inv_mul]

lemma symProduct_norm {α : Type} [Fintype α] [DecidableEq α] (J X : Matrix α α ℂ) :
    ‖symProduct J X‖ ≤ ‖J‖*‖X‖ := by
  rw [symProduct,norm_smul,norm_inv,Complex.norm_ofNat]
  have h := (norm_add_le (J*X) (X*J)).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  linarith

/-- Constant for configurations without four separate cells around a current. -/
def _root_.Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates.frameCost
    {L : Law} (R : Cluster.Rates L m) : ℝ :=
  (L.c+L.K+R.excess)*R.innerCost + (L.c+L.K)*R.outerCost

/-- The state of a chain as a sum over the four cells around a site. -/
theorem framed_sum (R : Cluster.Rates (law η β Θ) m) (hi : 1 ≤ i) (hn : i < n) (V : Obs d n) :
    ‖ntr (free η β Θ n 0 n * V) - ∑ x ∈ Core.fit m (i-1) (n-i), (Core.mass (law η β Θ) x : ℂ) *
        ntr (framed Θ n (i-Core.site x) x * V)‖ ≤
      R.frameCost*((i+1:ℕ):ℝ)*(Real.exp (-(R.c*(i-1:ℕ)))+Real.exp (-(R.c*(n-i:ℕ))))*‖V‖ := by
  have hE := R.excess_nonneg
  have hI := R.innerCost_nonneg
  have hO := R.outerCost_nonneg
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hi₀ : (1:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ i+1)
  have hsel (y : ℕ) (hy : y ≤ n) :
      Weighted 0 y (Cell.cutMass (law η β Θ) m y) (selected η β Θ m n 0 y) := by
    have h := selected_weighted (m:=m) (n:=n) (a:=0) (k:=y) η β Θ (by omega)
    rwa [Nat.zero_add] at h
  have hcut (y : ℕ) : Cell.cutMass (law η β Θ) m y ≤ (law η β Θ).c+(law η β Θ).K :=
    (Cell.cutMass_le _ m y).trans ((law η β Θ).upper y)
  have hdec := core_decomposition (η:=η) (β:=β) (T:=Θ) (n:=n) (N:=n) m one_pos hi hn le_rfl
  have he : ntr (free η β Θ n 0 n * V) - ∑ x ∈ Core.fit m (i-1) (n-i),
      (Core.mass (law η β Θ) x : ℂ) * ntr (framed Θ n (i-Core.site x) x * V) =
      ntr ((selected η β Θ m n 0 0 * across η β Θ m n i n 0) * V) +
      ∑ y ∈ Ico 1 (i+1), ntr ((earlier η β Θ m n 0 y (y-1) * interior η β Θ m n i n y) * V) +
      ∑ y ∈ Ico 1 (i+1), ntr ((selected η β Θ m n 0 y * leftover η β Θ m n i n y) * V) := by
    rw [hdec]
    simp only [Matrix.add_mul,Finset.sum_mul,ntr_add,ntr_sum,range_one,sum_singleton]
    have hf : ∑ x ∈ Core.fit m (i-1) (n-i), ntr (Core.mass (law η β Θ) x •
        (selected η β Θ m n 0 (i-Core.site x) * (along (cellAt η β n) (i-Core.site x) (Core.cells x) *
          free η β Θ n (i-Core.site x+Core.size x) (n-(i-Core.site x+Core.size x)))) * V) =
        ∑ x ∈ Core.fit m (i-1) (n-i),
          (Core.mass (law η β Θ) x : ℂ) * ntr (framed Θ n (i-Core.site x) x * V) :=
      sum_congr rfl fun x _ => by
        rw [← Complex.coe_smul,Matrix.smul_mul,ntr_smul]
        rfl
    rw [hf]
    ring
  obtain ⟨X,hX⟩ : ∃ X, X = Real.exp (-(R.c*(i-1:ℕ))) := ⟨_,rfl⟩
  obtain ⟨Y,hY⟩ : ∃ Y, Y = Real.exp (-(R.c*(n-i:ℕ))) := ⟨_,rfl⟩
  have hX₀ : 0 < X := hX ▸ Real.exp_pos _
  have hY₀ : 0 < Y := hY ▸ Real.exp_pos _
  have hexp {a b : ℕ} (h : a ≤ b) : Real.exp (-(R.c*b)) ≤ Real.exp (-(R.c*a)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast h) R.tilt.le))
  have h₁ : ‖ntr ((selected η β Θ m n 0 0 * across η β Θ m n i n 0) * V)‖ ≤
      ((law η β Θ).c+(law η β Θ).K)*(R.innerCost*X)*‖V‖ := by
    obtain ⟨u,hu,hB⟩ := across_weighted (T:=Θ) (n:=n) (y:=0) (o:=i) (N:=n) R (Nat.zero_le _)
      hn.le le_rfl
    have hu₀ := hB.nonneg_mass
    refine (((hsel 0 (Nat.zero_le _)).mul hB le_rfl (Nat.zero_le _)).estimate V).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (hcut 0) (hu.trans ?_) hu₀ hc₀) (norm_nonneg _))
    rw [hX]
    exact mul_le_mul_of_nonneg_left (hexp (by omega)) hI
  have h₂ : ‖∑ y ∈ Ico 1 (i+1),
      ntr ((earlier η β Θ m n 0 y (y-1) * interior η β Θ m n i n y) * V)‖ ≤
      (i:ℝ)*(R.excess*(R.innerCost*X)*‖V‖) := by
    refine (norm_sum_le_of_le _ (n:=fun _ => R.excess*(R.innerCost*X)*‖V‖) fun y hy => ?_).trans ?_
    · have hy' := mem_Ico.mp hy
      obtain ⟨u,hu,hB⟩ := interior_weighted (T:=Θ) (n:=n) (y:=y) (i:=i) (N:=n) R (by omega)
        hn.le le_rfl
      obtain ⟨w,hw,hD⟩ := earlier_weighted (n:=n) (a:=0) (k:=y) (e:=y-1) η β Θ R (by omega)
      rw [Nat.zero_add] at hD
      have hu₀ := hB.nonneg_mass
      have hw₀ := hD.nonneg_mass
      refine ((hD.mul hB (Nat.zero_le _) (by omega)).estimate V).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hx : Real.exp (-(R.c*(y-1:ℕ)))*Real.exp (-(R.c*(i-y:ℕ))) = X := by
        rw [hX,← Real.exp_add]
        congr 1
        have h : ((i-1:ℕ):ℝ) = ((y-1:ℕ):ℝ)+((i-y:ℕ):ℝ) := by
          rw [← Nat.cast_add]
          congr 1
          omega
        rw [h]
        ring
      calc
        _ ≤ (R.excess*Real.exp (-(R.c*(y-1:ℕ))))*(R.innerCost*Real.exp (-(R.c*(i-y:ℕ)))) :=
          mul_le_mul hw hu hu₀ (by positivity)
        _ = _ := by rw [mul_mul_mul_comm,hx,mul_assoc]
    · rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.add_sub_cancel]
  have h₃ : ‖∑ y ∈ Ico 1 (i+1),
      ntr ((selected η β Θ m n 0 y * leftover η β Θ m n i n y) * V)‖ ≤
      (i:ℝ)*(((law η β Θ).c+(law η β Θ).K)*(R.outerCost*Y)*‖V‖) := by
    refine (norm_sum_le_of_le _
      (n:=fun _ => ((law η β Θ).c+(law η β Θ).K)*(R.outerCost*Y)*‖V‖) fun y hy => ?_).trans ?_
    · have hy' := mem_Ico.mp hy
      obtain ⟨u,hu,hB⟩ := leftover_weighted (T:=Θ) (n:=n) (y:=y) (i:=i) (N:=n) R (by omega)
        hn.le le_rfl
      change u ≤ R.outerCost*_ at hu
      have hu₀ := hB.nonneg_mass
      refine (((hsel y (by omega)).mul hB (Nat.zero_le _) (by omega)).estimate V).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (hcut y) (hu.trans ?_) hu₀ hc₀) (norm_nonneg _))
      rw [hY]
      exact mul_le_mul_of_nonneg_left (hexp (by omega)) hO
    · rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.add_sub_cancel]
  rw [he,← hX,← hY]
  refine (norm_add₃_le).trans ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_)
  have hV := norm_nonneg V
  have hi₁ : (i:ℝ) = ((i+1:ℕ):ℝ)-1 := by push_cast; ring
  obtain ⟨I,hI'⟩ : ∃ I : ℝ, I = ((i+1:ℕ):ℝ) := ⟨_,rfl⟩
  rw [hi₁,← hI']
  rw [← hI'] at hi₀
  unfold Cluster.Rates.frameCost
  obtain ⟨C,hC⟩ : ∃ C, C = (law η β Θ).c+(law η β Θ).K := ⟨_,rfl⟩
  rw [← hC] at hc₀ ⊢
  have a₁ : 0 ≤ (I-1)*(C*(R.innerCost*X)*‖V‖) := mul_nonneg (by linarith) (by positivity)
  have a₂ : 0 ≤ R.excess*(R.innerCost*X)*‖V‖ := by positivity
  have a₃ : 0 ≤ C*(R.outerCost*Y)*‖V‖ := by positivity
  have a₄ : 0 ≤ I*((C+R.excess)*R.innerCost)*Y*‖V‖ := by positivity
  have a₅ : 0 ≤ I*(C*R.outerCost)*X*‖V‖ := by positivity
  linarith

/-- An operator whose overlap with a current only involves the four cells
around the current. -/
structure Extensive (η : Bond d) (β : ℝ) (Θ : Scale (Z η β)) (m : ℕ) (M : Obs d 2)
    (X : ∀ n, Obs d n) (B : ℝ) : Prop where
  framed : ∀ {n y : ℕ} {x : Core m}, y+Core.size x ≤ n →
    symTest (framed Θ n y x) (padL d 0 n (y+Core.site x) 2 M) (X n) =
      ((Cell.cutMass (law η β Θ) m y * (law η β Θ).u (n-(y+Core.size x)) : ℝ) : ℂ) *
        coreTest η β M x (X (Core.size x))
  size : ∀ n, 1 ≤ n → ‖X n‖ ≤ B*(n:ℝ)^2

namespace Extensive
variable {X : ∀ n, Obs d n} {B : ℝ} (h : Extensive η β Θ m M X B)
include h

lemma test_norm (x : Core m) :
    ‖coreTest η β M x (X (Core.size x))‖ ≤ ‖M‖*B*(Core.size x:ℝ)^2 := by
  have hl := Core.lower x
  have hr := Core.right x
  have hw := string_weighted (η:=η) (β:=β) (n:=Core.size x) (a:=0) (l:=Core.cells x)
    (by rw [Nat.zero_add]; exact le_rfl)
  rw [coreTest,symTest_product]
  refine (hw.estimate _).trans ?_
  rw [one_mul,mul_assoc]
  exact (symProduct_norm _ _).trans (mul_le_mul (Kpz.Experiment.norm_padL_le (by omega) 0 M)
    (h.size _ (by omega)) (norm_nonneg _) (norm_nonneg _))

lemma summable (R : Cluster.Rates (law η β Θ) m) :
    Summable fun x : Core m => Core.mass (law η β Θ) x *
      (‖M‖*B*(Core.size x:ℝ)^2) := by
  have hi : Function.Injective (Margin.alone (m:=m)) := fun x y h => congrArg Prod.fst h
  have hB : 0 ≤ B := by
    have := h.size 1 le_rfl
    rw [Nat.cast_one,one_pow,mul_one] at this
    exact (norm_nonneg _).trans this
  have hs := ((R.marked 2).comp_injective hi).mul_left (‖M‖*B)
  refine hs.of_nonneg_of_le (fun x => mul_nonneg (Core.positive _ x) (by positivity)) fun x => ?_
  have hm : Margin.mass (law η β Θ) (Margin.alone x) = Core.mass (law η β Θ) x := by
    rw [Margin.mass_eq]
    simp [Margin.alone,Renewal.weight]
  have hl : Margin.links (Margin.alone x) = 0 := rfl
  have he : (1:ℝ) ≤ Real.exp (R.c/2*Core.size x) :=
    Real.one_le_exp (by have := R.tilt; positivity)
  have hp := Core.positive (law η β Θ) x
  change _ ≤ ‖M‖*B*(Margin.mass _ (Margin.alone x) * R.q^Margin.links (Margin.alone x) *
    Real.exp (R.c/2*Margin.size (Margin.alone x))*(Margin.size (Margin.alone x):ℝ)^2)
  rw [hm,hl,alone_size,pow_zero,mul_one]
  calc
    _ = ‖M‖*B*(Core.mass (law η β Θ) x*1*(Core.size x:ℝ)^2) := by ring
    _ ≤ _ := by gcongr

/-- The limit of the overlaps is the sum over the four cells. -/
theorem total (R : Cluster.Rates (law η β Θ) m) {Λ : ℂ}
    (hl : Tendsto (fun i : ℕ => symTest (free η β Θ (2*i+1) 0 (2*i+1))
      (padL d 0 (2*i+1) i 2 M) (X (2*i+1))) atTop (𝓝 Λ)) :
    HasSum (fun x : Core m => (Core.mass (law η β Θ) x : ℂ) *
      coreTest η β M x (X (Core.size x)))
      (Λ/((Cell.intensity (law η β Θ) m*(law η β Θ).c : ℝ) : ℂ)) := by
  classical
  let L := law η β Θ
  let T := fun x : Core m => coreTest η β M x (X (Core.size x))
  let a := fun (i : ℕ) (x : Core m) => if x ∈ Core.fit m (i-1) (2*i+1-i) then
    (Core.mass L x : ℂ) * (((Cell.cutMass L m (i-Core.site x) *
      L.u (2*i+1-(i-Core.site x+Core.size x)) : ℝ) : ℂ) * T x) else 0
  have hc₀ := add_nonneg L.cpos.le L.bound
  have hB : 0 ≤ B := by
    have := h.size 1 le_rfl
    rw [Nat.cast_one,one_pow,mul_one] at this
    exact (norm_nonneg _).trans this
  -- the sum over the groups that fit into the chain
  have hsum (i : ℕ) (hi : 1 ≤ i) : ∑ x ∈ Core.fit m (i-1) (2*i+1-i), (Core.mass L x : ℂ) *
      ntr (SpinMoment.framed Θ (2*i+1) (i-Core.site x) x *
        symProduct (padL d 0 (2*i+1) i 2 M) (X (2*i+1))) = ∑' x, a i x := by
    rw [tsum_eq_sum (s:=Core.fit m (i-1) (2*i+1-i)) fun x hx => ite_eq_right hx]
    refine sum_congr rfl fun x hx => ?_
    have hx' := Core.mem_fit.mp hx
    have hf := h.framed (n:=2*i+1) (y:=i-Core.site x) (x:=x) (by omega)
    rw [show i-Core.site x+Core.site x = i by omega,symTest_product] at hf
    rw [hf]
    exact (ite_eq_left hx).symm
  have hbound (x : Core m) : ‖T x‖ ≤ ‖M‖*B*(Core.size x:ℝ)^2 := h.test_norm x
  have hu (k : ℕ) : 0 ≤ L.u k := (L.upos k).le
  -- dominated convergence
  have ht : Tendsto (fun i => ∑' x, a i x) atTop
      (𝓝 (∑' x, (Core.mass L x : ℂ) * (((Cell.intensity L m*L.c : ℝ) : ℂ) * T x))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound:=fun x => (L.c+L.K)^2*(Core.mass L x*(‖M‖*B*(Core.size x:ℝ)^2)))
      ((h.summable R).mul_left _) (fun x => ?_) (.of_forall fun i x => ?_)
    · have h₁ : Tendsto (fun i : ℕ => Cell.cutMass L m (i-Core.site x)) atTop
          (𝓝 (Cell.intensity L m)) := by
        have hz : Tendsto (fun j : ℕ => 2*L.K*L.ρ^(j-m)) atTop (𝓝 (2*L.K*0)) :=
          ((tendsto_pow_atTop_nhds_zero_of_lt_one L.rate.le L.small).comp
            (tendsto_sub_atTop_nat m)).const_mul _
        rw [mul_zero] at hz
        have hj : Tendsto (Cell.cutMass L m) atTop (𝓝 (Cell.intensity L m)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz
          filter_upwards [eventually_ge_atTop (m+1)] with j hj
          exact Cell.cutMass_error L (by omega) (by omega)
        exact hj.comp (tendsto_sub_atTop_nat _)
      have h₂ : Tendsto (fun i : ℕ => L.u (2*i+1-(i-Core.site x+Core.size x))) atTop
          (𝓝 L.c) := by
        have hz : Tendsto (fun j : ℕ => L.K*L.ρ^j) atTop (𝓝 (L.K*0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one L.rate.le L.small).const_mul _
        rw [mul_zero] at hz
        have hj : Tendsto L.u atTop (𝓝 L.c) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          exact squeeze_zero (fun _ => norm_nonneg _) L.error hz
        refine hj.comp (tendsto_atTop_mono (f:=fun i => i-Core.size x) (fun i => ?_)
          (tendsto_sub_atTop_nat _))
        omega
      have h₃ := ((Complex.continuous_ofReal.tendsto _).comp (h₁.mul h₂)).mul_const (T x)
      refine ((h₃.const_mul (Core.mass L x : ℂ)).congr' ?_)
      filter_upwards [eventually_ge_atTop (Core.site x+Core.size x+1)] with i hi
      have hf : x ∈ Core.fit m (i-1) (2*i+1-i) := Core.mem_fit.mpr (by omega)
      exact (ite_eq_left hf).symm
    · have hm := Core.positive L x
      have hb₀ : 0 ≤ ‖M‖*B*(Core.size x:ℝ)^2 := by positivity
      by_cases hx : x ∈ Core.fit m (i-1) (2*i+1-i)
      · change ‖ite _ _ _‖ ≤ _
        rw [ite_eq_left hx,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
          Real.norm_of_nonneg hm,Real.norm_of_nonneg (mul_nonneg (Cell.cutMass_nonneg _ _ _) (hu _))]
        calc
          _ ≤ Core.mass L x*(((L.c+L.K)*(L.c+L.K))*(‖M‖*B*(Core.size x:ℝ)^2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
              ((Cell.cutMass_le _ _ _).trans (L.upper _)) (L.upper _) (hu _) hc₀) (hbound x)
              (norm_nonneg _) (by positivity)) hm
          _ = _ := by ring
      · change ‖ite _ _ _‖ ≤ _
        rw [ite_eq_right hx,norm_zero]
        positivity
  -- the remaining configurations vanish in the limit
  have hr : Tendsto (fun i : ℕ => symTest (free η β Θ (2*i+1) 0 (2*i+1))
      (padL d 0 (2*i+1) i 2 M) (X (2*i+1)) - ∑' x, a i x) atTop (𝓝 0) := by
    have hc := R.tilt
    have hF : 0 ≤ R.frameCost := by
      have := R.excess_nonneg
      have := R.innerCost_nonneg
      have := R.outerCost_nonneg
      unfold Cluster.Rates.frameCost
      positivity
    obtain ⟨r,hr⟩ : ∃ r, r = Real.exp (-R.c) := ⟨_,rfl⟩
    have hr₀ : 0 < r := hr ▸ Real.exp_pos _
    have hr₁ : r < 1 := by
      rw [hr,← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (neg_neg_of_pos hc)
    have hp (k : ℕ) : Real.exp (-(R.c*k)) = r^k := by
      rw [hr,← Real.exp_nat_mul]
      congr 1
      ring
    have hz : Tendsto (fun i : ℕ => R.frameCost*(‖M‖*B)*4*(r⁻¹^2+1)*
        (((i+1:ℕ):ℝ)^3*r^(i+1))) atTop (𝓝 (R.frameCost*(‖M‖*B)*4*(r⁻¹^2+1)*0)) :=
      ((tendsto_pow_const_mul_const_pow_of_lt_one 3 hr₀.le hr₁).comp
        (tendsto_add_atTop_nat 1)).const_mul _
    rw [mul_zero] at hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_ge_atTop 1] with i hi
    have hf := framed_sum (Θ:=Θ) R hi (show i < 2*i+1 by omega)
      (symProduct (padL d 0 (2*i+1) i 2 M) (X (2*i+1)))
    rw [hsum i hi,← symTest_product,hp,hp] at hf
    refine hf.trans ?_
    have hV : ‖symProduct (padL d 0 (2*i+1) i 2 M) (X (2*i+1))‖ ≤
        ‖M‖*(B*((2*i+1:ℕ):ℝ)^2) := (symProduct_norm _ _).trans
      (mul_le_mul (Kpz.Experiment.norm_padL_le (by omega) 0 M) (h.size _ (by omega))
        (norm_nonneg _) (norm_nonneg _))
    have hn : ((2*i+1:ℕ):ℝ)^2 ≤ 4*((i+1:ℕ):ℝ)^2 := by
      have : ((2*i+1:ℕ):ℝ) ≤ 2*((i+1:ℕ):ℝ) := by exact_mod_cast (by omega : 2*i+1 ≤ 2*(i+1))
      calc
        _ ≤ (2*((i+1:ℕ):ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
        _ = _ := by ring
    have h₁ : r^(i-1) = r⁻¹^2*r^(i+1) := by
      rw [show i+1 = (i-1)+2 by omega,pow_add]
      field_simp
    rw [show 2*i+1-i = i+1 by omega,h₁]
    calc
      _ ≤ R.frameCost*((i+1:ℕ):ℝ)*(r⁻¹^2*r^(i+1)+r^(i+1))*(‖M‖*(B*(4*((i+1:ℕ):ℝ)^2))) := by
        gcongr
        exact hV.trans (by gcongr)
      _ = _ := by ring
  have hlim := hl.sub hr
  simp only [sub_sub_cancel,sub_zero] at hlim
  have he := tendsto_nhds_unique ht hlim
  have hK : ((Cell.intensity L m*L.c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (Cell.intensity_pos L m) L.cpos).ne'
  have hs : Summable (fun x : Core m => (Core.mass L x : ℂ) * T x) := by
    refine Summable.of_norm_bounded (h.summable R) fun x => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Core.positive L x)]
    exact mul_le_mul_of_nonneg_left (hbound x) (Core.positive L x)
  have hf : (fun x : Core m => (Core.mass L x : ℂ) *
      (((Cell.intensity L m*L.c : ℝ) : ℂ) * T x)) =
      fun x => ((Cell.intensity L m*L.c : ℝ) : ℂ) * ((Core.mass L x : ℂ) * T x) :=
    funext fun x => mul_left_comm _ _ _
  rw [hf,tsum_mul_left] at he
  refine hs.hasSum_iff.mpr ?_
  rw [eq_div_iff hK,mul_comm]
  exact he

end Extensive

end Kpz.ThermalTransport.FiniteRow.SpinMoment
