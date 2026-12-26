import Kpz.YangianCorrected.RotorBracket

/-!
# Small operators on the registers

An operator F on the registers is tested against the entries of a rotor.
We call an operator small if both its norm and its commutator with F are
small compared with the commutators of F with these entries. The commutator
is measured either in norm, or in a pairing with operators that almost
commute with quadratic products of the entries. In the second case the gain is a full
power of the small number.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Pencil
open Rotor (drift)
attribute [local instance 100] LieRing.ofAssociativeRing

structure Probe (K : ℝ) (h : ℕ) where
  α : Type
  [fin : Fintype α]
  [deq : DecidableEq α]
  [ne : Nonempty α]
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1
  G : Rotor α K δ
  F : Mat α

attribute [instance] Probe.fin Probe.deq Probe.ne

namespace Probe
variable {K : ℝ} {h : ℕ} (x : Probe K h) (b : Bool)

def load : ℝ := drift x.F (x.G.at' 0) + x.δ^h*normalizedHS x.F

/-- The gain: a full power in a pairing with a regular operator, half a power in norm. -/
def rate : ℝ := if b then x.δ else Real.sqrt x.δ

def slope : ℝ := if b then x.δ else 2

theorem load_nonneg : 0 ≤ x.load :=
  add_nonneg (Rotor.drift_nonneg _ _) (mul_nonneg (pow_nonneg x.pos.le _) (normalizedHS_nonneg _))

theorem rate_pos : 0 < x.rate b := by
  cases b
  · exact Real.sqrt_pos.mpr x.pos
  · exact x.pos

theorem le_rate : x.δ ≤ x.rate b := by
  cases b
  · change x.δ ≤ Real.sqrt x.δ
    exact Real.le_sqrt_of_sq_le (by nlinarith [x.pos,x.small])
  · exact le_rfl

theorem rate_le : x.rate b ≤ 1 := by
  cases b
  · exact Real.sqrt_le_one.mpr x.small
  · exact x.small

theorem le_slope : x.δ ≤ x.slope b := by
  cases b
  · exact x.small.trans one_le_two
  · exact le_rfl

/-- The operators that enter a pairing. -/
structure Test (Q : Mat x.α) (q : ℝ) : Prop where
  size : normalizedHS Q ≤ q
  regular : ∀ i j k l, normalizedHS ⁅x.G.at' 0 i j*x.G.at' 0 k l,Q⁆ ≤ 4*(x.slope b*q)

structure Tame (c : ℝ) (A : Mat x.α) : Prop where
  norm : ‖A‖ ≤ c
  load : normalizedHS ⁅A,x.F⁆ ≤ c*x.load
  regular : ∀ i j, ‖⁅x.G.at' 0 i j,A⁆‖ ≤ c*x.δ

structure Small (c : ℝ) (E : Mat x.α) : Prop where
  norm : ‖E‖ ≤ c*x.rate b
  pairing : ∀ Q q, x.Test b Q q → ‖ntr (⁅E,x.F⁆*Q)‖ ≤ c*x.rate b*x.load*q

variable {x b} {a c e q : ℝ} {A B E Q : Mat x.α}

theorem Test.nonneg (h : x.Test b Q q) : 0 ≤ q := (normalizedHS_nonneg _).trans h.size

theorem Tame.nonneg (h : x.Tame a A) : 0 ≤ a := (norm_nonneg _).trans h.norm

theorem Small.nonneg (h : x.Small b e E) : 0 ≤ e :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h.norm) (x.rate_pos b)

theorem Tame.mono (h : x.Tame a A) (ha : a ≤ c) : x.Tame c A :=
  ⟨h.norm.trans ha,h.load.trans (mul_le_mul_of_nonneg_right ha x.load_nonneg),
    fun i j => (h.regular i j).trans (mul_le_mul_of_nonneg_right ha x.pos.le)⟩

theorem Small.mono (h : x.Small b e E) (he : e ≤ c) : x.Small b c E := by
  have hr := (x.rate_pos b).le
  have hl := x.load_nonneg
  refine ⟨h.norm.trans (by gcongr),fun Q q hq => (h.pairing Q q hq).trans ?_⟩
  have := hq.nonneg
  gcongr

theorem pairing_le (X Q : Mat x.α) : ‖ntr (X*Q)‖ ≤ normalizedHS X*normalizedHS Q :=
  norm_tauA_mul_le X Q

theorem Tame.add (h : x.Tame a A) (g : x.Tame c B) : x.Tame (a+c) (A+B) where
  norm := (norm_add_le _ _).trans (add_le_add h.norm g.norm)
  load := by
    rw [add_mul]
    exact (Rotor.lie_hs_add _ _ _).trans (add_le_add h.load g.load)
  regular i j := by
    rw [add_mul,lie_add]
    exact (norm_add_le _ _).trans (add_le_add (h.regular i j) (g.regular i j))

theorem Tame.mul (h : x.Tame a A) (g : x.Tame c B) : x.Tame (2*(a*c)) (A*B) where
  norm := by
    have := mul_nonneg h.nonneg g.nonneg
    exact (norm_mul_le _ _).trans ((mul_le_mul h.norm g.norm (norm_nonneg _) h.nonneg).trans
      (by linarith))
  load := by
    have h₁ := mul_le_mul h.norm g.load (normalizedHS_nonneg _) h.nonneg
    have h₂ := mul_le_mul h.load g.norm (norm_nonneg _) (mul_nonneg h.nonneg x.load_nonneg)
    refine (Rotor.lie_hs_mul _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring
  regular i j := by
    have he : ⁅x.G.at' 0 i j,A*B⁆ = ⁅x.G.at' 0 i j,A⁆*B + A*⁅x.G.at' 0 i j,B⁆ := by
      simp only [Ring.lie_def]
      noncomm_ring
    have h₁ := mul_le_mul (h.regular i j) g.norm (norm_nonneg _) (mul_nonneg h.nonneg x.pos.le)
    have h₂ := mul_le_mul h.norm (g.regular i j) (norm_nonneg _) h.nonneg
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans h₁)
      ((norm_mul_le _ _).trans h₂)).trans_eq ?_)
    ring

theorem Tame.scalar (z : ℂ) : x.Tame ‖z‖ (z • 1) where
  norm := by rw [norm_smul,norm_one,mul_one]
  load := by
    rw [smul_lie,Ring.lie_def,one_mul,mul_one,sub_self,smul_zero]
    simp only [normalizedHS,hn,map_zero,norm_zero,zero_div]
    exact mul_nonneg (norm_nonneg _) x.load_nonneg
  regular i j := by
    rw [lie_smul,Ring.lie_def,one_mul,mul_one,sub_self,smul_zero,norm_zero]
    exact mul_nonneg (norm_nonneg _) x.pos.le

theorem Small.add (h : x.Small b e E) (g : x.Small b c B) : x.Small b (e+c) (E+B) where
  norm := by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.norm g.norm)
  pairing Q q hq := by
    rw [add_lie,add_mul,ntr_add]
    refine (norm_add_le _ _).trans ((add_le_add (h.pairing Q q hq) (g.pairing Q q hq)).trans_eq ?_)
    ring

theorem aux_bound {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (X : Mat α) :
    ‖auxHom α β X‖ ≤ ‖X‖ := by
  let g : Mat α →⋆ₐ[ℂ] Mat (α × β) :=
    { auxHom α β with map_star' := fun x => (conjTranspose_auxHom x).symm }
  exact NonUnitalStarAlgHom.norm_apply_le g X

/-- The norm of a two by two matrix of operators is at most the sum over its entries. -/
theorem flatten_bound {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (X : Block (Mat α)) {r : ℝ}
    (hr : ∀ i j, ‖X i j‖ ≤ r) : ‖flatten X‖ ≤ 4*r := by
  have he : flatten X = ∑ i, ∑ j, auxHom α (Fin 2) (X i j) *
      siteHom α (Fin 2) (Matrix.single i j 1) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change X i j a b = _
    simp only [Matrix.sum_apply,auxHom_apply,siteHom_apply,← mul_kronecker_mul,mul_one,one_mul,
      kroneckerMap_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two,Matrix.single_apply]
  have hs (i j : Fin 2) : ‖auxHom α (Fin 2) (X i j)*siteHom α (Fin 2) (Matrix.single i j 1)‖ ≤ r := by
    have h₁ : ‖siteHom α (Fin 2) (Matrix.single i j 1)‖ ≤ 1 :=
      (norm_siteHom α _).trans (norm_eu_le i j)
    calc _ ≤ r*1 := (norm_mul_le _ _).trans (mul_le_mul ((aux_bound _).trans (hr i j)) h₁
          (norm_nonneg _) ((norm_nonneg _).trans (hr i j)))
      _ = r := mul_one r
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hs i j).trans_eq ?_))
  simp
  ring

theorem entry_one (x : Probe K h) (i j : Fin 2) : ‖x.G.at' 0 i j‖ ≤ 1 :=
  (Rotor.block_norm _ i j).trans (by simpa using x.G.at_norm x.pos.le 0)

/-- Control of individual entries implies the weaker test on their products. -/
theorem Test.of_drift (hs : normalizedHS Q ≤ q) (hd : drift Q (x.G.at' 0) ≤ x.slope b*q) :
    x.Test b Q q := by
  refine ⟨hs,fun i j k l => (Rotor.lie_hs_mul Q _ _).trans ?_⟩
  have h₁ (m n) := (Rotor.drift_entry Q (x.G.at' 0) m n).trans (mul_le_mul_of_nonneg_left hd zero_le_two)
  have ht := (normalizedHS_nonneg _).trans (h₁ i j)
  refine (add_le_add (mul_le_mul (x.entry_one i j) (h₁ k l) (normalizedHS_nonneg _) zero_le_one)
    (mul_le_mul (h₁ i j) (x.entry_one k l) (norm_nonneg _) ht)).trans_eq ?_
  ring

theorem Tame.pair_regular (h : x.Tame a A) (i j k l : Fin 2) :
    ‖⁅x.G.at' 0 i j*x.G.at' 0 k l,A⁆‖ ≤ 2*(a*x.δ) := by
  have he : ⁅x.G.at' 0 i j*x.G.at' 0 k l,A⁆ = x.G.at' 0 i j*⁅x.G.at' 0 k l,A⁆+
      ⁅x.G.at' 0 i j,A⁆*x.G.at' 0 k l := by simp only [Ring.lie_def]; noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul (x.entry_one i j) (h.regular k l) (norm_nonneg _) zero_le_one))
    ((norm_mul_le _ _).trans (mul_le_mul (h.regular i j) (x.entry_one k l) (norm_nonneg _)
      (mul_nonneg h.nonneg x.pos.le)))).trans_eq ?_)
  ring

/-- A regular operator changes a test by a bounded factor. -/
theorem Test.mul_right (hq : x.Test b Q q) (h : x.Tame a A) : x.Test b (Q*A) (5*a*q) := by
  have hq₀ := hq.nonneg
  have ha := h.nonneg
  have hs := x.le_slope b
  have hs₀ := x.pos.le.trans hs
  constructor
  · refine (hs_mul_right _ _).trans ((mul_le_mul hq.size h.norm (norm_nonneg _) hq₀).trans ?_)
    nlinarith [mul_nonneg ha hq₀]
  · intro i j k l
    let X := x.G.at' 0 i j*x.G.at' 0 k l
    have he : ⁅X,Q*A⁆ = ⁅X,Q⁆*A+Q*⁅X,A⁆ := by simp only [Ring.lie_def]; noncomm_ring
    rw [he]
    refine (normalizedHS_add_le _ _).trans ((add_le_add ((hs_mul_right _ _).trans
      (mul_le_mul (hq.regular i j k l) h.norm (norm_nonneg _) (by positivity))) ((hs_mul_right _ _).trans
      (mul_le_mul hq.size (h.pair_regular i j k l) (norm_nonneg _) hq₀))).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg ha hq₀) (sub_nonneg.mpr hs), mul_nonneg (mul_nonneg ha hq₀) hs₀]

theorem Test.mul_left (hq : x.Test b Q q) (h : x.Tame a A) : x.Test b (A*Q) (5*a*q) := by
  have hq₀ := hq.nonneg
  have ha := h.nonneg
  have hs := x.le_slope b
  have hs₀ := x.pos.le.trans hs
  constructor
  · refine (hs_mul_left _ _).trans ((mul_le_mul h.norm hq.size (normalizedHS_nonneg _) ha).trans ?_)
    nlinarith [mul_nonneg ha hq₀]
  · intro i j k l
    let X := x.G.at' 0 i j*x.G.at' 0 k l
    have he : ⁅X,A*Q⁆ = A*⁅X,Q⁆+⁅X,A⁆*Q := by simp only [Ring.lie_def]; noncomm_ring
    rw [he]
    refine (normalizedHS_add_le _ _).trans ((add_le_add ((hs_mul_left _ _).trans
      (mul_le_mul h.norm (hq.regular i j k l) (normalizedHS_nonneg _) ha)) ((hs_mul_left _ _).trans
      (mul_le_mul (h.pair_regular i j k l) hq.size (normalizedHS_nonneg _)
        (mul_nonneg zero_le_two (mul_nonneg ha x.pos.le))))).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg ha hq₀) (sub_nonneg.mpr hs), mul_nonneg (mul_nonneg ha hq₀) hs₀]

theorem Small.mul_left (h : x.Small b e E) (g : x.Tame a A) : x.Small b (6*a*e) (A*E) where
  norm := by
    have h₁ := mul_le_mul g.norm h.norm (norm_nonneg _) g.nonneg
    have h₂ := mul_nonneg (mul_nonneg g.nonneg h.nonneg) (x.rate_pos b).le
    exact (norm_mul_le _ _).trans (h₁.trans (by linarith))
  pairing Q q hq := by
    have he : ntr (⁅A*E,x.F⁆*Q) = ntr (⁅E,x.F⁆*(Q*A)) + ntr (⁅A,x.F⁆*(E*Q)) := by
      rw [← mul_assoc,ntr_mul_comm (⁅E,x.F⁆*Q),← ntr_add]
      congr 1
      simp only [Ring.lie_def]
      noncomm_ring
    have h₁ := h.pairing _ _ (hq.mul_right g)
    have h₂ : ‖ntr (⁅A,x.F⁆*(E*Q))‖ ≤ (a*x.load)*((e*x.rate b)*q) :=
      (pairing_le _ _).trans (mul_le_mul g.load ((hs_mul_left _ _).trans
        (mul_le_mul h.norm hq.size (normalizedHS_nonneg _)
          (mul_nonneg h.nonneg (x.rate_pos b).le))) (normalizedHS_nonneg _)
        (mul_nonneg g.nonneg x.load_nonneg))
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring

theorem Small.mul_right (h : x.Small b e E) (g : x.Tame a A) : x.Small b (6*a*e) (E*A) where
  norm := by
    have h₁ := mul_le_mul h.norm g.norm (norm_nonneg _) (mul_nonneg h.nonneg (x.rate_pos b).le)
    have h₂ := mul_nonneg (mul_nonneg g.nonneg h.nonneg) (x.rate_pos b).le
    exact (norm_mul_le _ _).trans (h₁.trans (by linarith))
  pairing Q q hq := by
    have he : ntr (⁅E*A,x.F⁆*Q) = ntr (⁅E,x.F⁆*(A*Q)) + ntr (⁅A,x.F⁆*(Q*E)) := by
      rw [← mul_assoc ⁅A,x.F⁆,ntr_mul_comm (⁅A,x.F⁆*Q),← ntr_add]
      congr 1
      simp only [Ring.lie_def]
      noncomm_ring
    have h₁ := h.pairing _ _ (hq.mul_left g)
    have h₂ : ‖ntr (⁅A,x.F⁆*(Q*E))‖ ≤ (a*x.load)*(q*(e*x.rate b)) :=
      (pairing_le _ _).trans (mul_le_mul g.load ((hs_mul_right _ _).trans
        (mul_le_mul hq.size h.norm (norm_nonneg _) hq.nonneg)) (normalizedHS_nonneg _)
        (mul_nonneg g.nonneg x.load_nonneg))
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring

/-- An operator below the accuracy of the estimate. -/
theorem Small.of_norm (he : ‖E‖ ≤ e*x.rate b*x.δ^h) : x.Small b (2*e) E := by
  have hr := x.rate_pos b
  have hd : 0 < x.δ^h := pow_pos x.pos h
  have he₀ : 0 ≤ e := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans he) hd) hr
  have hF := normalizedHS_nonneg x.F
  constructor
  · refine he.trans ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ x.pos.le x.small)).trans ?_)
    nlinarith [mul_nonneg he₀ hr.le]
  · intro Q q hq
    have hq₀ := hq.nonneg
    have hl : x.δ^h*normalizedHS x.F ≤ x.load := le_add_of_nonneg_left (Rotor.drift_nonneg _ _)
    calc _ ≤ normalizedHS ⁅E,x.F⁆*normalizedHS Q := pairing_le _ _
      _ ≤ (2*((e*x.rate b*x.δ^h)*normalizedHS x.F))*q := by
          refine mul_le_mul ((Rotor.lie_hs_trivial _ _).trans ?_) hq.size
            (normalizedHS_nonneg _) (by positivity)
          gcongr
      _ = 2*e*x.rate b*(x.δ^h*normalizedHS x.F)*q := by ring
      _ ≤ _ := by gcongr

theorem Small.scalar {z : ℂ} (hz : ‖z‖ ≤ e*x.rate b) : x.Small b e (z • 1) where
  norm := by rwa [norm_smul,norm_one,mul_one]
  pairing Q q hq := by
    rw [smul_lie,Ring.lie_def,one_mul,mul_one,sub_self,smul_zero,zero_mul,ntr_zero,norm_zero]
    exact mul_nonneg (mul_nonneg ((norm_nonneg _).trans hz) x.load_nonneg) hq.nonneg

end Probe
end Kpz.Yangian.Corrected
