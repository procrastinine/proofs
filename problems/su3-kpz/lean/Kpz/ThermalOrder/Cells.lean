import Kpz.ThermalOrder.Products

/-!
# Products of three localized operators

An operator near three given points is a sum of products of three factors with mean zero, one near each point. Two numbers are kept for such a sum: a bound from the mean squares of the factors and a bound
from their operator norms. The second one enters only with an exponentially small coefficient. Two sums are nearly orthogonal if one of the points is isolated from the others.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H : Obs d n} {β C κ g r r' a a' N N' : ℝ} {p p' : Fin 3 → ℝ} {X X' : Obs d n}

/-- Sums of products of three operators with mean zero near three given points. -/
inductive Cell (H : Obs d n) (β r : ℝ) (p : Fin 3 → ℝ) : ℝ → ℝ → Obs d n → Prop
  | zero : Cell H β r p 0 0 0
  | prod {X : Fin 3 → Obs d n} {a N : Fin 3 → ℝ} (near : ∀ t, Near r (p t) (X t)) (mean : ∀ t, gibbs H β (X t) = 0) (size : ∀ t, deviation H β (X t) ≤ a t) (norm : ∀ t, ‖X t‖ ≤ N t) :
      Cell H β r p (a 0*a 1*a 2) (N 0*N 1*N 2) (X 0*X 1*X 2)
  | add {a a' N N' : ℝ} {X X' : Obs d n} : Cell H β r p a N X → Cell H β r p a' N' X' → Cell H β r p (a+a') (N+N') (X+X')
  | smul {a N : ℝ} {X : Obs d n} (z : ℂ) : Cell H β r p a N X → Cell H β r p (‖z‖*a) (‖z‖*N) (z•X)
  | mono {a a' N N' : ℝ} {X : Obs d n} : Cell H β r p a N X → a ≤ a' → N ≤ N' → Cell H β r p a' N' X

/-- The operator divided by its norm. -/
def unit (X : Obs d n) : Obs d n := ((‖X‖⁻¹:ℝ):ℂ)•X

omit [NeZero d] in
theorem unit_eq (X : Obs d n) : X = ((‖X‖:ℝ):ℂ)•unit X := by
  by_cases h : ‖X‖ = 0
  · rw [h,norm_eq_zero.mp h]
    simp
  · rw [unit,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ h,Complex.ofReal_one,one_smul]

omit [NeZero d] in
theorem unit_norm (X : Obs d n) : ‖unit X‖ ≤ 1 := by
  rw [unit,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact inv_mul_le_one

/-- Three factors at separated points commute, so any of them can be written first. -/
theorem three_first {X : Fin 3 → Obs d n} (hc : ∀ s t, s ≠ t → Commute (X s) (X t)) (t : Fin 3) : ∃ u v : Fin 3, u ≠ t ∧ v ≠ t ∧ u ≠ v ∧ X 0*X 1*X 2 = X t*(X u*X v) := by
  fin_cases t
  · exact ⟨1,2,by decide,by decide,by decide,Matrix.mul_assoc _ _ _⟩
  · refine ⟨0,2,by decide,by decide,by decide,?_⟩
    change X 0*X 1*X 2 = X 1*(X 0*X 2)
    rw [(hc 0 1 (by decide)).eq,Matrix.mul_assoc]
  · refine ⟨0,1,by decide,by decide,by decide,?_⟩
    change X 0*X 1*X 2 = X 2*(X 0*X 1)
    exact ((hc 0 2 (by decide)).mul_left (hc 1 2 (by decide))).eq

omit [NeZero d] in
theorem three_norm (a : Fin 3 → ℝ) {t u v : Fin 3} (h : u ≠ t) (h' : v ≠ t) (h'' : u ≠ v) : a 0*a 1*a 2 = a t*(a u*a v) := by
  have e : ∏ s, a s = a t*(a u*a v) := by
    have : (univ : Finset (Fin 3)) = {t,u,v} := by
      revert t u v
      decide
    rw [this,prod_insert (by simp [h.symm,h'.symm]),prod_insert (by simp [h'']),prod_singleton]
  rwa [Fin.prod_univ_three] at e

theorem near_commute {x y : ℝ} {A B : Obs d n} (hA : Near r x A) (hB : Near r' y B) (hg : 0 < g) (h : r+r'+g ≤ |x-y|) : Commute A B := by
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonpos (by linarith)] at h
    refine commute_real (a:=x+r) (b:=y-r') (by linarith) (hA.mono fun i hi => lt_of_lt_of_le (by linarith) (le_abs_self _)) (hB.mono fun i hi => ?_)
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · rw [abs_of_nonneg (by linarith)] at h
    refine (commute_real (a:=y+r') (b:=x-r) (by linarith) (hB.mono fun i hi => lt_of_lt_of_le (by linarith) (le_abs_self _)) (hA.mono fun i hi => ?_)).symm
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

namespace Cell

theorem nonneg (h : Cell H β r p a N X) : 0 ≤ a ∧ 0 ≤ N := by
  induction h with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | prod near mean size norm =>
    have h₁ (t) := (dev_nonneg H β _).trans (size t)
    have h₂ (t) := (norm_nonneg _).trans (norm t)
    exact ⟨mul_nonneg (mul_nonneg (h₁ 0) (h₁ 1)) (h₁ 2),mul_nonneg (mul_nonneg (h₂ 0) (h₂ 1)) (h₂ 2)⟩
  | add _ _ ih ih' => exact ⟨add_nonneg ih.1 ih'.1,add_nonneg ih.2 ih'.2⟩
  | smul z _ ih => exact ⟨mul_nonneg (norm_nonneg z) ih.1,mul_nonneg (norm_nonneg z) ih.2⟩
  | mono _ h₁ h₂ ih => exact ⟨ih.1.trans h₁,ih.2.trans h₂⟩

theorem sub (h : Cell H β r p a N X) (h' : Cell H β r p a' N' X') : Cell H β r p (a+a') (N+N') (X-X') := by
  have := h.add (h'.smul (-1))
  rwa [norm_neg,norm_one,one_mul,one_mul,neg_one_smul,← sub_eq_add_neg] at this

theorem neg (h : Cell H β r p a N X) : Cell H β r p a N (-X) := by
  have := h.smul (-1)
  rwa [norm_neg,norm_one,one_mul,one_mul,neg_one_smul] at this

theorem sum {I : Type*} (s : Finset I) {a N : I → ℝ} {X : I → Obs d n} (h : ∀ i ∈ s, Cell H β r p (a i) (N i) (X i)) : Cell H β r p (∑ i ∈ s, a i) (∑ i ∈ s, N i) (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The deviation is at most the first number, up to an exponentially small multiple of the second one. -/
theorem size (hR : Rates H β C κ) (hg : 0 < g) (hs : ∀ s t, s ≠ t → r+r+g ≤ |p s-p t|) (h : Cell H β r p a N X) : deviation H β X ≤ a+√(2*(C*Real.exp (-(κ*g))))*N := by
  have hH := hR.herm
  have hC := hR.one_le
  let e := C*Real.exp (-(κ*g))
  have he : 0 ≤ e := by positivity
  change _ ≤ _+√(2*e)*_
  induction h with
  | zero => rw [dev_zero hH]; simp
  | add h h' ih ih' => exact (deviation_sum _ _ _ _ hH).trans ((add_le_add ih ih').trans_eq (by ring))
  | smul z h ih =>
    rw [dev_smul hH]
    exact (mul_le_mul_of_nonneg_left ih (norm_nonneg z)).trans_eq (by ring)
  | mono h h₁ h₂ ih => exact ih.trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _)))
  | @prod X a N near mean size norm =>
    have hc (s t : Fin 3) (hst : s ≠ t) : Commute (X s) (X t) := near_commute (near s) (near t) hg (hs s t hst)
    obtain ⟨t,ht⟩ := Finite.exists_min p
    obtain ⟨u,v,hu,hv,huv,hX⟩ := three_first hc t
    rw [hX,three_norm a hu hv huv,three_norm N hu hv huv]
    have ha (s : Fin 3) := (dev_nonneg H β _).trans (size s)
    have hN (s : Fin 3) := (norm_nonneg _).trans (norm s)
    have right (s : Fin 3) : Avoid (fun i => p s+r < (i.val:ℝ)) (X s) := (near s).mono fun i hi => lt_of_lt_of_le (by linarith) (le_abs_self _)
    have left (s : Fin 3) : Avoid (fun i => (i.val:ℝ) < p s-r) (X s) := (near s).mono fun i hi => by
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have hpos (s : Fin 3) (hst : s ≠ t) : p t+r+g ≤ p s-r := by
      have := hs s t hst
      rw [abs_of_nonneg (by linarith [ht s])] at this
      linarith
    have k₁ : Alone g (X t) {X u*X v} := ⟨p t+r,p t+r+g,le_rfl,.inl ⟨right t,by
      rintro _ rfl
      exact ((left u).mono fun i hi => hi.trans_le (hpos u hu)).mul ((left v).mono fun i hi => hi.trans_le (hpos v hv))⟩⟩
    have k₂ : Alone g (X u) {X v} := by
      have := hs u v huv
      rcases le_total (p u) (p v) with h | h
      · rw [abs_of_nonpos (by linarith)] at this
        exact ⟨p u+r,p v-r,by linarith,.inl ⟨right u,by rintro _ rfl; exact left v⟩⟩
      · rw [abs_of_nonneg (by linarith)] at this
        exact ⟨p v+r,p u-r,by linarith,.inr ⟨left u,by rintro _ rfl; exact right v⟩⟩
    have hsq (s : Fin 3) : (gibbs H β ((X s)ᴴ*X s)).re ≤ min (a s) (N s)^2 := by
      rw [dev_sq hH (mean s)]
      exact pow_le_pow_left₀ (dev_nonneg _ _ _) (le_min (size s) ((dev_norm hH _).trans (norm s))) 2
    have q₁ := k₂.square hR hg (hsq u) (hsq v) (norm u) (norm v)
    have q₂ := k₁.square hR hg (hsq t) ((Complex.re_le_norm _).trans q₁) (norm t) ((norm_mul_le _ _).trans (mul_le_mul (norm u) (norm v) (norm_nonneg _) (hN u)))
    have m₀ (s : Fin 3) : 0 ≤ min (a s) (N s) := le_min (ha s) (hN s)
    refine (deviation_le _ _ _ hH).trans ?_
    have q₃ : (gibbs H β ((X t*(X u*X v))ᴴ*(X t*(X u*X v)))).re ≤ (a t*(a u*a v))^2+2*e*(N t*(N u*N v))^2 := by
      refine (Complex.re_le_norm _).trans (q₂.trans ?_)
      change min (a t) (N t)^2*(min (a u) (N u)^2*min (a v) (N v)^2+e*(N u^2*N v^2))+e*(N t^2*(N u*N v)^2) ≤ _
      have b₁ : min (a t) (N t)^2*(min (a u) (N u)^2*min (a v) (N v)^2) ≤ a t^2*(a u^2*a v^2) := by
        have c (s : Fin 3) : min (a s) (N s)^2 ≤ a s^2 := pow_le_pow_left₀ (m₀ s) (min_le_left _ _) 2
        exact mul_le_mul (c t) (mul_le_mul (c u) (c v) (sq_nonneg _) (sq_nonneg _)) (by positivity) (sq_nonneg _)
      have b₂ : min (a t) (N t)^2*(e*(N u^2*N v^2)) ≤ N t^2*(e*(N u^2*N v^2)) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (m₀ t) (min_le_right _ _) 2) (by positivity)
      calc _ = min (a t) (N t)^2*(min (a u) (N u)^2*min (a v) (N v)^2)+min (a t) (N t)^2*(e*(N u^2*N v^2))+e*(N t^2*(N u*N v)^2) := by ring
        _ ≤ a t^2*(a u^2*a v^2)+N t^2*(e*(N u^2*N v^2))+e*(N t^2*(N u*N v)^2) := by linarith
        _ = _ := by ring
    have h₀ : 0 ≤ a t*(a u*a v) := mul_nonneg (ha t) (mul_nonneg (ha u) (ha v))
    have h₁ : 0 ≤ N t*(N u*N v) := mul_nonneg (hN t) (mul_nonneg (hN u) (hN v))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,q₃.trans ?_⟩
    rw [add_sq,mul_pow (√(2*e)),Real.sq_sqrt (by positivity)]
    have : 0 ≤ 2*(a t*(a u*a v))*(√(2*e)*(N t*(N u*N v))) := by positivity
    linarith

/-- An isolated point makes the correlation of two sums exponentially small. -/
theorem orth (hR : Rates H β C κ) (hg : 0 < g) (hr : 0 ≤ r) (h : Cell H β r p a N X) (h' : Cell H β r' p' a' N' X') (hs : ∀ s t, s ≠ t → r+r+g ≤ |p s-p t|) (t : Fin 3) (ho : ∀ s, r+r'+g ≤ |p' s-p t|) :
    ‖gibbs H β (Xᴴ*X')‖ ≤ 2*C*Real.exp (-(κ*g))*(N*N') := by
  have hH := hR.herm
  have hC := hR.one_le
  let e := 2*C*Real.exp (-(κ*g))
  have he : 0 ≤ e := by positivity
  change _ ≤ e*_
  have hN' := h'.nonneg.2
  induction h with
  | zero => rw [conjTranspose_zero,Matrix.zero_mul,gibbs,mul_zero,trace_zero,zero_div,norm_zero]; simp
  | add h h₁ ih ih' =>
    rw [conjTranspose_add,Matrix.add_mul,gibbs_add]
    exact (norm_add_le _ _).trans ((add_le_add ih ih').trans_eq (by ring))
  | smul z h ih =>
    rw [conjTranspose_smul,Matrix.smul_mul,gibbs_smul,norm_mul,norm_star]
    exact (mul_le_mul_of_nonneg_left ih (norm_nonneg z)).trans_eq (by ring)
  | mono h h₁ h₂ ih => exact ih.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hN') he)
  | @prod X a N near mean size norm =>
    have hN (s : Fin 3) := (norm_nonneg _).trans (norm s)
    have hNN : 0 ≤ N 0*N 1*N 2 := mul_nonneg (mul_nonneg (hN 0) (hN 1)) (hN 2)
    induction h' with
    | zero => rw [Matrix.mul_zero,gibbs,mul_zero,trace_zero,zero_div,norm_zero]; simp
    | add h₁ h₂ ih ih' =>
      rw [Matrix.mul_add,gibbs_add]
      exact (norm_add_le _ _).trans ((add_le_add (ih h₁.nonneg.2) (ih' h₂.nonneg.2)).trans_eq (by ring))
    | smul z h₁ ih =>
      rw [Matrix.mul_smul,gibbs_smul,norm_mul]
      exact (mul_le_mul_of_nonneg_left (ih h₁.nonneg.2) (norm_nonneg z)).trans_eq (by ring)
    | mono h₁ _ h₂ ih => exact (ih h₁.nonneg.2).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hNN) he)
    | @prod X' a' N' near' mean' size' norm' =>
      have hN₁ (s : Fin 3) := (norm_nonneg _).trans (norm' s)
      have hc (s t : Fin 3) (hst : s ≠ t) : Commute (X s) (X t) := near_commute (near s) (near t) hg (hs s t hst)
      obtain ⟨u,v,hu,hv,huv,hX⟩ := three_first hc t
      have hu₁ (s : Fin 3) : Near r (p s) (unit (X s)) := (near s).smul _
      have hu₂ (s : Fin 3) : Near r' (p' s) (unit (X' s)) := (near' s).smul _
      have hgr : 0 < g+r := by linarith
      have ap (s : Fin 3) (hst : s ≠ t) : Apart (p t) (g+r) (unit (X s)) := (hu₁ s).apart (unit_norm _) (by linarith [hs s t hst])
      have ap' (s : Fin 3) : Apart (p t) (g+r) (unit (X' s)) := (hu₂ s).apart (unit_norm _) (by linarith [ho s])
      have hY := ((ap v hv).adjoint hgr).mul hgr ((ap u hu).adjoint hgr) |>.mul hgr (((ap' 0).mul hgr (ap' 1)).mul hgr (ap' 2))
      have hz : gibbs H β (unit (X t))ᴴ = 0 := by
        rw [← Kpz.ThermalTransport.gibbs_star _ _ _ hH,unit,gibbs_smul,mean t,mul_zero,map_zero]
      have k := isolated β (by linarith : 0 ≤ C) hH hR.apart hr (by linarith) (hu₁ t).adjoint ((Matrix.l2_opNorm_conjTranspose _).trans_le (unit_norm (X t))) hz hY
      rw [add_sub_cancel_right] at k
      have hcomm : Commute (X t) (X u*X v) := (hc t u hu.symm).mul_right (hc t v hv.symm)
      have e₁ : (X 0*X 1*X 2)ᴴ*(X' 0*X' 1*X' 2) = ((‖X t‖*(‖X u‖*‖X v‖)*(‖X' 0‖*‖X' 1‖*‖X' 2‖):ℝ):ℂ)•((unit (X t))ᴴ*((unit (X v))ᴴ*(unit (X u))ᴴ*(unit (X' 0)*unit (X' 1)*unit (X' 2)))) := by
        rw [hX,hcomm.eq,conjTranspose_mul,conjTranspose_mul]
        conv_lhs => rw [unit_eq (X t),unit_eq (X u),unit_eq (X v),unit_eq (X' 0),unit_eq (X' 1),unit_eq (X' 2)]
        simp only [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,Complex.conj_ofReal,Matrix.mul_assoc]
        congr 1
        push_cast
        ring
      rw [e₁,gibbs_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_comm]
      refine mul_le_mul k ?_ (by positivity) he
      rw [three_norm N hu hv huv]
      have := norm t
      have := norm u
      have := norm v
      have := norm' 0
      have := norm' 1
      have := norm' 2
      gcongr
      · exact mul_nonneg (hN t) (mul_nonneg (hN u) (hN v))
      · exact hN t
      · exact hN u
      · exact mul_nonneg (hN₁ 0) (hN₁ 1)
      · exact hN₁ 0

end Cell
end Kpz.ThermalOrder
