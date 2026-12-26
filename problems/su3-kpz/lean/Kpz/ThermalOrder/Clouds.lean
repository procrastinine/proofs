import Kpz.ThermalOrder.Cells

/-!
# Families of products of three localized operators

Two triples of points are linked if every point of either triple is close to a point of the other one. Products at unlinked triples are nearly orthogonal. The mean square of a sum over a family is therefore
bounded by the number of links of a triple times the sum of the mean squares.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H : Obs d n} {β C κ g r r' a a' N N' T : ℝ} {p p' : Fin 3 → ℝ} {X X' : Obs d n}

namespace Cell

theorem norm (h : Cell H β r p a N X) : ‖X‖ ≤ N := by
  induction h with
  | zero => rw [norm_zero]
  | prod near mean size norm =>
    have hN (s : Fin 3) := (norm_nonneg _).trans (norm s)
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (norm 0) (norm 1) (norm_nonneg _) (hN 0))) (norm 2) (norm_nonneg _) (mul_nonneg (hN 0) (hN 1)))
  | add _ _ ih ih' => exact (norm_add_le _ _).trans (add_le_add ih ih')
  | smul z _ ih => rw [norm_smul]; exact mul_le_mul_of_nonneg_left ih (norm_nonneg z)
  | mono _ _ h₂ ih => exact ih.trans h₂

/-- The mean is exponentially small. -/
theorem mean (hR : Rates H β C κ) (hg : 0 < g) (hr : 0 ≤ r) (h : Cell H β r p a N X) (hs : ∀ s t, s ≠ t → r+r+g ≤ |p s-p t|) : ‖gibbs H β X‖ ≤ 2*C*Real.exp (-(κ*g))*N := by
  have hH := hR.herm
  have hC := hR.one_le
  let e := 2*C*Real.exp (-(κ*g))
  have he : 0 ≤ e := by positivity
  change _ ≤ e*_
  induction h with
  | zero => rw [gibbs,mul_zero,trace_zero,zero_div,norm_zero]; simp
  | add h h₁ ih ih' =>
    rw [gibbs_add]
    exact (norm_add_le _ _).trans ((add_le_add ih ih').trans_eq (by ring))
  | smul z h ih =>
    rw [gibbs_smul,norm_mul]
    exact (mul_le_mul_of_nonneg_left ih (norm_nonneg z)).trans_eq (by ring)
  | mono h h₁ h₂ ih => exact ih.trans (mul_le_mul_of_nonneg_left h₂ he)
  | @prod X a N near mean size norm =>
    have hN (s : Fin 3) := (norm_nonneg _).trans (norm s)
    have hu₁ (s : Fin 3) : Near r (p s) (unit (X s)) := (near s).smul _
    have hgr : 0 < g+r := by linarith
    have ap (s : Fin 3) (hst : s ≠ 0) : Apart (p 0) (g+r) (unit (X s)) := (hu₁ s).apart (unit_norm _) (by linarith [hs s 0 hst])
    have hz : gibbs H β (unit (X 0)) = 0 := by rw [unit,gibbs_smul,mean 0,mul_zero]
    have k := isolated β (by linarith : 0 ≤ C) hH hR.apart hr (by linarith) (hu₁ 0) (unit_norm (X 0)) hz ((ap 1 (by decide)).mul hgr (ap 2 (by decide)))
    rw [add_sub_cancel_right] at k
    have e₁ : X 0*X 1*X 2 = ((‖X 0‖*‖X 1‖*‖X 2‖:ℝ):ℂ)•(unit (X 0)*(unit (X 1)*unit (X 2))) := by
      conv_lhs => rw [unit_eq (X 0),unit_eq (X 1),unit_eq (X 2)]
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc]
      congr 1
      push_cast
      ring
    rw [e₁,gibbs_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_comm]
    refine mul_le_mul k ?_ (by positivity) he
    exact mul_le_mul (mul_le_mul (norm 0) (norm 1) (norm_nonneg _) (hN 0)) (norm 2) (norm_nonneg _) (mul_nonneg (hN 0) (hN 1))

end Cell

/-- Every point of either triple is at distance less than `T` from a point of the other one. -/
def Linked (T : ℝ) (p q : Fin 3 → ℝ) : Prop := (∀ t, ∃ s, |q s-p t| < T) ∧ ∀ t, ∃ s, |p s-q t| < T

theorem Linked.symm {q : Fin 3 → ℝ} (h : Linked T p q) : Linked T q p := ⟨h.2,h.1⟩

/-- One point of either triple is at distance at least `g` from all other points, after the radii have been subtracted. -/
def Loose (g : ℝ) (q q' : ℝ × (Fin 3 → ℝ)) : Prop := (∃ t, ∀ s, q.1+q'.1+g ≤ |q'.2 s-q.2 t|) ∨ ∃ t, ∀ s, q.1+q'.1+g ≤ |q.2 s-q'.2 t|

/-- Products with a loose point are nearly uncorrelated. -/
theorem Cell.loose (hR : Rates H β C κ) (hg : 0 < g) (hr : 0 ≤ r) (hr' : 0 ≤ r') (h : Cell H β r p a N X) (h' : Cell H β r' p' a' N' X') (hs : ∀ s t, s ≠ t → r+r+g ≤ |p s-p t|)
    (hs' : ∀ s t, s ≠ t → r'+r'+g ≤ |p' s-p' t|) (hl : Loose g (r,p) (r',p')) : ‖covariance H X X' β‖ ≤ 4*C*Real.exp (-(κ*g))*(N*N') := by
  have hH := hR.herm
  have hC := hR.one_le
  have hN := h.nonneg.2
  have hN' := h'.nonneg.2
  have he : 0 ≤ C*Real.exp (-(κ*g)) := by positivity
  have k₁ : ‖gibbs H β (Xᴴ*X')‖ ≤ 2*C*Real.exp (-(κ*g))*(N*N') := by
    rcases hl with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact h.orth hR hg hr h' hs t fun s => by linarith [ht s]
    · have := h'.orth hR hg hr' h hs' t fun s => by linarith [ht s]
      rw [← Complex.norm_conj,Kpz.ThermalTransport.gibbs_star _ _ _ hH,conjTranspose_mul,conjTranspose_conjTranspose] at this
      rwa [mul_comm N N']
  have k₂ : ‖gibbs H β Xᴴ*gibbs H β X'‖ ≤ N*(2*C*Real.exp (-(κ*g))*N') := by
    rw [norm_mul]
    refine mul_le_mul ?_ (h'.mean hR hg hr' hs') (norm_nonneg _) hN
    exact (norm_gibbs_le _ _ _ hH).trans ((Matrix.l2_opNorm_conjTranspose _).trans_le h.norm)
  rw [covariance,connected]
  refine (norm_sub_le _ _).trans ((add_le_add k₁ k₂).trans_eq ?_)
  ring

/-- Unlinked products are nearly uncorrelated. -/
theorem Cell.unlinked (hR : Rates H β C κ) (hg : 0 < g) (hr : 0 ≤ r) (hr' : 0 ≤ r') (h : Cell H β r p a N X) (h' : Cell H β r' p' a' N' X') (hT : r+r+g ≤ T) (hT' : r'+r'+g ≤ T)
    (hs : ∀ s t, s ≠ t → T ≤ |p s-p t|) (hs' : ∀ s t, s ≠ t → T ≤ |p' s-p' t|) (hl : ¬Linked T p p') : ‖covariance H X X' β‖ ≤ 4*C*Real.exp (-(κ*g))*(N*N') := by
  refine h.loose hR hg hr hr' h' (fun s t hst => hT.trans (hs s t hst)) (fun s t hst => hT'.trans (hs' s t hst)) ?_
  rw [Linked,not_and_or] at hl
  push Not at hl
  exact hl.imp (fun ⟨t,ht⟩ => ⟨t,fun s => by linarith [ht s]⟩) fun ⟨t,ht⟩ => ⟨t,fun s => by linarith [ht s]⟩

theorem covariance_bound (hH : Hᴴ = H) (X Y : Obs d n) : ‖covariance H X Y β‖ ≤ deviation H β X*deviation H β Y := by
  have h := gibbs_cauchy H (centered H β X) (centered H β Y) β hH
  rw [← centered_pair H X Y β hH,← centered_pair H X X β hH,← centered_pair H Y Y β hH] at h
  refine le_of_sq_le_sq (h.trans_eq ?_) (mul_nonneg (dev_nonneg _ _ _) (dev_nonneg _ _ _))
  rw [mul_pow,deviation,deviation,Real.sq_sqrt (covariance_nonneg _ _ _ hH),Real.sq_sqrt (covariance_nonneg _ _ _ hH)]

theorem dev_double (hH : Hᴴ = H) {I : Type*} (s : Finset I) (X : I → Obs d n) : deviation H β (∑ i ∈ s, X i)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, ‖covariance H (X i) (X j) β‖ := by
  rw [deviation,Real.sq_sqrt (covariance_nonneg _ _ _ hH)]
  have e : covariance H (∑ i ∈ s, X i) (∑ i ∈ s, X i) β = ∑ i ∈ s, ∑ j ∈ s, covariance H (X i) (X j) β := by
    simp only [covariance,connected,conjTranspose_sum,gibbs_sum,sum_mul_sum,sum_sub_distrib]
  rw [e]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _))

/-- The mean square of a sum over a family of triples. -/
theorem family_size (hR : Rates H β C κ) (hg : 0 < g) (hr : 0 ≤ r) {I : Type*} (s : Finset I) {p : I → Fin 3 → ℝ} {a N : I → ℝ} {X : I → Obs d n} (h : ∀ i ∈ s, Cell H β r (p i) (a i) (N i) (X i)) (hT : r+r+g ≤ T)
    (hs : ∀ i ∈ s, ∀ u v, u ≠ v → T ≤ |p i u-p i v|) {J : ℝ} (hJ : ∀ i ∈ s, ∃ t : Finset I, (t.card:ℝ) ≤ J ∧ ∀ j ∈ s, Linked T (p i) (p j) → j ∈ t) :
    deviation H β (∑ i ∈ s, X i)^2 ≤ J*∑ i ∈ s, (a i+√(2*(C*Real.exp (-(κ*g))))*N i)^2+4*C*Real.exp (-(κ*g))*(∑ i ∈ s, N i)^2 := by
  classical
  have hH := hR.herm
  have hC := hR.one_le
  let D (i : I) := a i+√(2*(C*Real.exp (-(κ*g))))*N i
  have hD (i : I) (hi : i ∈ s) : deviation H β (X i) ≤ D i := (h i hi).size hR hg fun u v huv => hT.trans (hs i hi u v huv)
  have hD₀ (i : I) (hi : i ∈ s) : 0 ≤ D i := (dev_nonneg _ _ _).trans (hD i hi)
  let e := 4*C*Real.exp (-(κ*g))
  have he : 0 ≤ e := by positivity
  have hpair (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) : ‖covariance H (X i) (X j) β‖ ≤ (if Linked T (p i) (p j) then D i^2/2 else 0)+(if Linked T (p j) (p i) then D j^2/2 else 0)+e*(N i*N j) := by
    have hN : 0 ≤ e*(N i*N j) := mul_nonneg he (mul_nonneg (h i hi).nonneg.2 (h j hj).nonneg.2)
    by_cases hl : Linked T (p i) (p j)
    · rw [ite_eq_left hl,ite_eq_left hl.symm]
      have h₁ := (covariance_bound hH (X i) (X j)).trans (mul_le_mul (hD i hi) (hD j hj) (dev_nonneg _ _ _) (hD₀ i hi))
      nlinarith [sq_nonneg (D i-D j)]
    · rw [ite_eq_right hl,ite_eq_right fun hc => hl hc.symm,zero_add,zero_add]
      exact (h i hi).unlinked hR hg hr hr (h j hj) hT hT (hs i hi) (hs j hj) hl
  have hrow (i : I) (hi : i ∈ s) : ∑ j ∈ s, (if Linked T (p i) (p j) then D i^2/2 else 0) ≤ J*(D i^2/2) := by
    obtain ⟨t,ht,ht'⟩ := hJ i hi
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ ht) (by positivity)
    exact_mod_cast card_le_card fun j hj => ht' j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  refine (dev_double hH s X).trans ((sum_le_sum fun i hi => sum_le_sum fun j hj => hpair i hi j hj).trans ?_)
  simp only [sum_add_distrib]
  have h₂ : ∑ i ∈ s, ∑ j ∈ s, (if Linked T (p j) (p i) then D j^2/2 else 0) = ∑ i ∈ s, ∑ j ∈ s, (if Linked T (p i) (p j) then D i^2/2 else 0) := sum_comm
  rw [h₂]
  have h₃ : ∑ i ∈ s, ∑ j ∈ s, e*(N i*N j) = e*(∑ i ∈ s, N i)^2 := by
    rw [sq,sum_mul_sum,mul_sum]
    exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
  rw [h₃]
  refine add_le_add ?_ le_rfl
  have h₄ := sum_le_sum hrow
  rw [← mul_sum,← sum_div] at h₄
  calc _ ≤ J*((∑ i ∈ s, D i^2)/2)+J*((∑ i ∈ s, D i^2)/2) := add_le_add h₄ h₄
    _ = _ := by ring

/-- Sums over triples in a given set, with a bound for the sum of the operator norms. The first entry is the radius of the factors. -/
inductive Cloud (H : Obs d n) (β : ℝ) (S : Set (ℝ × (Fin 3 → ℝ))) : ℝ → Obs d n → Prop
  | zero : Cloud H β S 0 0
  | cell {r a N : ℝ} {p : Fin 3 → ℝ} {X : Obs d n} (hp : (r,p) ∈ S) (h : Cell H β r p a N X) : Cloud H β S N X
  | add {N N' : ℝ} {X X' : Obs d n} : Cloud H β S N X → Cloud H β S N' X' → Cloud H β S (N+N') (X+X')
  | mono {N N' : ℝ} {X : Obs d n} : Cloud H β S N X → N ≤ N' → Cloud H β S N' X

namespace Cloud
variable {S S' : Set (ℝ × (Fin 3 → ℝ))}

theorem nonneg (h : Cloud H β S N X) : 0 ≤ N := by
  induction h with
  | zero => exact le_rfl
  | cell _ h => exact h.nonneg.2
  | add _ _ ih ih' => exact add_nonneg ih ih'
  | mono _ h ih => exact ih.trans h

theorem sum {I : Type*} (s : Finset I) {N : I → ℝ} {X : I → Obs d n} (h : ∀ i ∈ s, Cloud H β S (N i) (X i)) : Cloud H β S (∑ i ∈ s, N i) (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem smul (z : ℂ) (h : Cloud H β S N X) : Cloud H β S (‖z‖*N) (z•X) := by
  induction h with
  | zero => rw [mul_zero,smul_zero]; exact .zero
  | cell hp h => exact .cell hp (h.smul z)
  | add _ _ ih ih' => rw [mul_add,smul_add]; exact ih.add ih'
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_left h (norm_nonneg z))

theorem subset (h : Cloud H β S N X) (hS : S ⊆ S') : Cloud H β S' N X := by
  induction h with
  | zero => exact .zero
  | cell hp h => exact .cell (hS hp) h
  | add _ _ ih ih' => exact ih.add ih'
  | mono _ h ih => exact ih.mono h

/-- Sums over two sets of triples are nearly uncorrelated when every pair of triples has a loose point. -/
theorem orth (hR : Rates H β C κ) (hg : 0 < g) (h : Cloud H β S N X) (h' : Cloud H β S' N' X') (hS : ∀ q ∈ S, 0 ≤ q.1 ∧ ∀ s t, s ≠ t → q.1+q.1+g ≤ |q.2 s-q.2 t|)
    (hS' : ∀ q ∈ S', 0 ≤ q.1 ∧ ∀ s t, s ≠ t → q.1+q.1+g ≤ |q.2 s-q.2 t|) (hl : ∀ q ∈ S, ∀ q' ∈ S', Loose g q q') : ‖covariance H X X' β‖ ≤ 4*C*Real.exp (-(κ*g))*(N*N') := by
  have hC := hR.one_le
  have he : 0 ≤ 4*C*Real.exp (-(κ*g)) := by positivity
  have hN' := h'.nonneg
  induction h with
  | zero =>
    have e : covariance H (0 : Obs d n) X' β = 0 := by simp [covariance,connected,gibbs]
    rw [e]; simp
  | add h h₁ ih ih' =>
    rw [covariance_add]
    exact (norm_add_le _ _).trans ((add_le_add ih ih').trans_eq (by ring))
  | mono h h₂ ih => exact ih.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hN') he)
  | @cell r a N p X hp h =>
    have hN := h.nonneg.2
    induction h' with
    | zero =>
      have e : covariance H X (0 : Obs d n) β = 0 := by simp [covariance,connected,gibbs]
      rw [e]; simp
    | @add _ _ Y Y' h₁ h₂ ih ih' =>
      have e : covariance H X (Y+Y') β = covariance H X Y β+covariance H X Y' β := by
        simp only [covariance,connected,Matrix.mul_add,gibbs_add]
        ring
      rw [e]
      exact (norm_add_le _ _).trans ((add_le_add (ih h₁.nonneg) (ih' h₂.nonneg)).trans_eq (by ring))
    | mono h₁ h₂ ih => exact (ih h₁.nonneg).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hN) he)
    | cell hp' h' =>
      have q := hS _ hp
      have q' := hS' _ hp'
      exact h.loose hR hg q.1 q'.1 h' q.2 q'.2 (hl _ hp _ hp')

theorem norm_le (h : Cloud H β S N X) : ‖X‖ ≤ N := by
  induction h with
  | zero => rw [norm_zero]
  | cell _ h => exact h.norm
  | add _ _ ih ih' => exact (norm_add_le _ _).trans (add_le_add ih ih')
  | mono _ h ih => exact ih.trans h

end Cloud
end Kpz.ThermalOrder
