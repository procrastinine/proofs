import Kpz.ThermalOrder.Slow

/-!
# The current as a time derivative at one scale

The product of an ordered pair with a third charge has the total current as its time derivative, up to products of three separated operators and small errors.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {ι : Type} [Fintype ι]

/-- Charges and currents of one open chain with a conserved sum of ordered pairs. The ordered sum has a local correction, and the conservation law is stated in its local form away from the ends. -/
structure Pairing (H₀ H : Obs d (n+1)) (β : ℝ) (l : ℕ) (b : ℝ) (D j : ι → ℤ → Obs d (n+1)) (c : ι × ι → ℂ) (z u : ℤ → Obs d (n+1)) (m : ℕ) : Prop where
  spin : ∀ i, Field H β l b (D i)
  current : ∀ i, Field H β l b (j i)
  shifted : ∀ i, Field H β l b fun x => j i (x-1)
  spin_inside : ∀ i, Inside n (D i)
  current_inside : ∀ i, Inside n (j i)
  flow : ∀ i x, dot H₀ (D i x) = j i (x-1)-j i x
  coefficient : ∀ p, ‖c p‖ ≤ b
  skew : ∀ p, c p.swap = -c p
  correction : ∀ x : ℤ, Near l x (z x) ∧ ‖z x‖ ≤ b
  contact : ∀ x : ℤ, Near l x (u x) ∧ ‖u x‖ ≤ b
  order : ∀ x : ℤ, m ≤ x → x+m ≤ n → dot H₀ (z x)+∑ p, c p•(D p.1 x*j p.2 x-j p.1 x*D p.2 (x+1)) = u x-u (x+1)

/-- The means of the contractions with a third charge. -/
structure Balance (H : Obs d (n+1)) (β κ : ℝ) (l L R : ℕ) (D j : ι → ℤ → Obs d (n+1)) (s : ι → ι → ℂ) (K : ℝ) : Prop where
  neutral : ∀ i e, ∀ x : ℤ, R ≤ x → x+R ≤ n → ‖gibbs H β (merge L (j i) (D e) x)-0‖ ≤ K*tail κ l n L/(n+3)^2
  shifted : ∀ i e, ∀ x : ℤ, R ≤ x → x+R ≤ n → ‖gibbs H β (merge L (fun x => j i (x-1)) (D e) x)-0‖ ≤ K*tail κ l n L/(n+3)^2
  static : ∀ i e, ∀ x : ℤ, R ≤ x → x+R ≤ n → ‖gibbs H β (merge L (D i) (D e) x)-s i e‖ ≤ K*tail κ l n L/(n+3)^2
  bounded : ∀ i e, ‖s i e‖ ≤ K

variable {H₀ H : Obs d (n+1)} {β C κ : ℝ} {l L R m : ℕ} {b Φ Δ K : ℝ} {F : ℤ → ℂ} {D j : ι → ℤ → Obs d (n+1)} {c : ι × ι → ℂ} {z u : ℤ → Obs d (n+1)} {s : ι → ι → ℂ}

/-- The ordered pair with a cutoff, times a third charge near the pair. -/
def primitive (H : Obs d (n+1)) (β : ℝ) (R : ℕ) (F : ℤ → ℂ) (D : ι → ℤ → Obs d (n+1)) (c : ι × ι → ℂ) (z : ℤ → Obs d (n+1)) (e : ι) : Obs d (n+1) :=
  ∑ x ∈ box n, F x•sym (centered H β (mixed c z (positive (cutoff R R)) (fun p => D p.1) (fun p => D p.2) x)) (around (cutoff R (3*R)) (D e) x)

/-- The four kernels of the products of three separated operators. -/
def kernel (L R : ℕ) : Fin 3 → ℤ → ℤ → ℂ := ![fun r s => drop (cutoff R R) (r-1)*cutoff R (3*R) s,fun r s => drop (cutoff R R) r*cutoff R (3*R) s,
  fun r s => longPart (18*L) (positive (cutoff R R)) r*change (cutoff R (3*R)) s]

/-- The products of three separated operators in the time derivative. -/
def cubics (L : ℕ) (F : ℤ → ℂ) (k : Fin 3 → ℤ → ℤ → ℂ) (D j : ι → ℤ → Obs d (n+1)) (c : ι × ι → ℂ) (e : ι) : Obs d (n+1) :=
  ∑ p, c p•(cubic L F (k 0) (j p.1) (D p.2) (D e)-cubic L F (k 1) (D p.1) (j p.2) (D e)+cubic L F (k 2) (fun x => j p.1 (x-1)) (D p.2) (D e)-cubic L F (k 2) (D p.1) (D p.2) (j e))

omit [NeZero d] [Fintype ι] in
theorem positive_cutoff (hR : 0 < R) : cutoff R R 0 = 1 ∧ cutoff R R 1 = 1 := ⟨cutoff_one hR (by simp),cutoff_one hR (by rw [abs_one]; exact_mod_cast hR)⟩

/-- The flux of a truncated pair whose conservation law contains the source `g`. -/
theorem mixed_source (hin : ∀ i, Inside n (j i)) (hd : ∀ i x, dot H₀ (D i x) = j i (x-1)-j i x) {f : ℤ → ℂ} (h₀ : f 0 = 1) (h₁ : f 1 = 1) {x : ℤ} (hx : 0 ≤ x ∧ x ≤ n) {g : Obs d (n+1)}
    (ho : dot H₀ (z x)+∑ p, c p•(D p.1 x*j p.2 x-j p.1 x*D p.2 (x+1)) = u x-u (x+1)+g) :
    dot H₀ (mixed c z (positive f) (fun p => D p.1) (fun p => D p.2) x) =
      mixed c u (positive f) (fun p x => j p.1 (x-1)) (fun p => D p.2) x-mixed c u (positive f) (fun p x => j p.1 (x-1)) (fun p => D p.2) (x+1)+
      ∑ p, c p•(row (fun r => drop f (r-1)) (j p.1) (D p.2) x-row (drop f) (D p.1) (j p.2) x)+g := by
  have h (p : ι × ι) := row_dot (hin p.2) (hd p.1) (hd p.2) h₀ h₁ (x:=x) hx
  unfold mixed
  rw [map_add,map_sum]
  simp only [map_smul,h,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib] at ho ⊢
  rw [← eq_sub_iff_add_eq] at ho
  rw [ho]
  abel

/-- The flux of a truncated pair. -/
theorem mixed_flow (hP : Pairing H₀ H β l b D j c z u m) {f : ℤ → ℂ} (h₀ : f 0 = 1) (h₁ : f 1 = 1) {x : ℤ} (hx : m ≤ x) (hx' : x+m ≤ n) :
    dot H₀ (mixed c z (positive f) (fun p => D p.1) (fun p => D p.2) x) =
      mixed c u (positive f) (fun p x => j p.1 (x-1)) (fun p => D p.2) x-mixed c u (positive f) (fun p x => j p.1 (x-1)) (fun p => D p.2) (x+1)+
      ∑ p, c p•(row (fun r => drop f (r-1)) (j p.1) (D p.2) x-row (drop f) (D p.1) (j p.2) x) := by
  have h := mixed_source hP.current_inside hP.flow h₀ h₁ (x:=x) ⟨by omega,by omega⟩ (g:=0) (by rw [add_zero]; exact hP.order x hx hx')
  rwa [add_zero] at h

theorem dot_mean (h : Commute H H₀) (X : Obs d (n+1)) (β : ℝ) : gibbs H β (dot H₀ X) = 0 := gibbs_spinDeriv H H₀ X β h

theorem dot_centered (H₀ H X : Obs d (n+1)) (β : ℝ) : dot H₀ (centered H β X) = dot H₀ X := by
  rw [centered,map_sub,map_smul,dot_one,smul_zero,sub_zero]

/-- The centred flux of a truncated pair. -/
theorem centered_flow (hc : Commute H H₀) (hP : Pairing H₀ H β l b D j c z u m) (hR : 0 < R) {x : ℤ} (hx : m ≤ x) (hx' : x+m ≤ n) :
    dot H₀ (centered H β (mixed c z (positive (cutoff R R)) (fun p => D p.1) (fun p => D p.2) x)) =
      centered H β (mixed c u (positive (cutoff R R)) (fun p x => j p.1 (x-1)) (fun p => D p.2) x)-centered H β (mixed c u (positive (cutoff R R)) (fun p x => j p.1 (x-1)) (fun p => D p.2) (x+1))+
      ∑ p, c p•((row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x-gibbs H β (row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x)•1)-
        (row (drop (cutoff R R)) (D p.1) (j p.2) x-gibbs H β (row (drop (cutoff R R)) (D p.1) (j p.2) x)•1)) := by
  have h := mixed_flow hP (positive_cutoff hR).1 (positive_cutoff hR).2 hx hx'
  have hg := congrArg (gibbs H β) h
  rw [dot_mean hc,gibbs_add,gibbs_sub,gibbs_sum] at hg
  simp only [gibbs_smul,gibbs_sub] at hg
  rw [dot_centered,h,centered]
  have e : ∑ p, c p•((row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x-gibbs H β (row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x)•1)-
        (row (drop (cutoff R R)) (D p.1) (j p.2) x-gibbs H β (row (drop (cutoff R R)) (D p.1) (j p.2) x)•1)) =
      ∑ p, c p•(row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x-row (drop (cutoff R R)) (D p.1) (j p.2) x)-
      (∑ p, c p*(gibbs H β (row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x)-gibbs H β (row (drop (cutoff R R)) (D p.1) (j p.2) x)))•(1:Obs d (n+1)) := by
    rw [sum_smul,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← smul_smul,← smul_sub]
    refine congrArg _ ?_
    rw [sub_smul]
    abel
  rw [e]
  have k := congrArg (·•(1:Obs d (n+1))) hg
  simp only [zero_smul,add_smul,sub_smul] at k
  generalize mixed c u (positive (cutoff R R)) (fun p x => j p.1 (x-1)) (fun p => D p.2) x = P at k ⊢
  generalize mixed c u (positive (cutoff R R)) (fun p x => j p.1 (x-1)) (fun p => D p.2) (x+1) = Q at k ⊢
  generalize (∑ p, c p*(gibbs H β (row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x)-gibbs H β (row (drop (cutoff R R)) (D p.1) (j p.2) x)))•(1:Obs d (n+1)) = t at k ⊢
  rw [centered]
  calc _ = P-Q+∑ p, c p•(row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x-row (drop (cutoff R R)) (D p.1) (j p.2) x)-(gibbs H β P•1-gibbs H β Q•1+t) := by rw [← k,sub_zero]
    _ = _ := by abel

/-- The contracted terms add up to a current. -/
theorem skew_sum (hs : ∀ p, c p.swap = -c p) (e : ι) (Y : ι → Obs d (n+1)) :
    ∑ p, c p•(s p.2 e•Y p.1-s p.1 e•Y p.2) = ∑ p : ι × ι, (2*c p*s p.2 e)•Y p.1 := by
  have h : ∑ p : ι × ι, c p•(s p.1 e•Y p.2) = -∑ p : ι × ι, c p•(s p.2 e•Y p.1) := by
    rw [← sum_neg_distrib,← (Equiv.prodComm ι ι).sum_comp]
    refine sum_congr rfl fun p _ => ?_
    rw [Equiv.prodComm_apply,hs,neg_smul]
    rfl
  simp only [smul_sub,sum_sub_distrib]
  rw [h,sub_neg_eq_add,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← two_smul ℂ,smul_smul,smul_smul]

/-- A constant for one ordered product. -/
def pairCost (C b K : ℝ) : ℝ := 2*(500*C*b^3+2*K*b)+K*(40*C*b)

/-- The difference between a current averaged over the cutoff and the current. -/
def smeared (R : ℕ) (F : ℤ → ℂ) (A : ℤ → Obs d (n+1)) : Obs d (n+1) := ∑ x ∈ box n, ∑ y ∈ box n, (F x*drop (cutoff R R) (y-x))•A y-∑ x ∈ box n, F x•A x

/-- The term with the gradient of the weights. -/
def gradient (H : Obs d (n+1)) (β : ℝ) (R : ℕ) (F : ℤ → ℂ) (D j : ι → ℤ → Obs d (n+1)) (c : ι × ι → ℂ) (u : ℤ → Obs d (n+1)) (e : ι) : Obs d (n+1) :=
  ∑ x ∈ box n, (F x-F (x-1))•sym (centered H β (mixed c u (positive (cutoff R R)) (fun p x => j p.1 (x-1)) (fun p => D p.2) x)) (around (cutoff R (3*R)) (D e) (x-1))

/-- A constant for the time derivative without the terms that contain differences of the weights. -/
def flowCost (C b K : ℝ) (N : ℕ) : ℝ := N*(b*(2*(500*C*b^3+2*K*b)))+2*(2400*C*(2+74*N)*b^4+N*(C*b^4))

/-- A constant for the whole time derivative. -/
def totalCost (C b K : ℝ) (N : ℕ) : ℝ := N*(b*pairCost C b K)+2*(2400*C*(2+74*N)*b^4+N*(C*b^4))+432*C*(1+5*N)*b^4

namespace Window
variable (w : Window H β C κ l L R F Φ Δ)
include w

omit [NeZero d] in
theorem size_parts : L^3*√(Φ/R)+tail κ l n L ≤ error κ l n L R Φ Δ ∧ R^3*Δ ≤ error κ l n L R Φ Δ ∧ 0 ≤ error κ l n L R Φ Δ := by
  have h₁ := (tail_pos κ l n L).le
  have h₂ := w.nonneg
  have h₃ : 0 ≤ L^3*√(Φ/R) := by positivity
  have h₄ : 0 ≤ R^3*Δ := by positivity
  unfold error
  exact ⟨by linarith,by linarith,by linarith⟩

/-- The part in which the cutoff of the pair has been differentiated. The last term compares the current with its average over the cutoff. -/
theorem inner (hP : Pairing H₀ H β l b D j c z u m) (hB : Balance H β κ l L R D j s K) (hb : 1 ≤ b) (hK : 0 ≤ K) (e : ι) (p : ι × ι) :
    deviation H β (∑ x ∈ box n, F x•sym (row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x-gibbs H β (row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x)•1) (around (cutoff R (3*R)) (D e) x)-
      ∑ x ∈ box n, F x•sym (row (drop (cutoff R R)) (D p.1) (j p.2) x-gibbs H β (row (drop (cutoff R R)) (D p.1) (j p.2) x)•1) (around (cutoff R (3*R)) (D e) x)-
      (cubic L F (kernel L R 0) (j p.1) (D p.2) (D e)-cubic L F (kernel L R 1) (D p.1) (j p.2) (D e))-
      (s p.2 e•∑ x ∈ box n, F x•j p.1 x-s p.1 e•∑ x ∈ box n, F x•j p.2 x)+s p.1 e•smeared R F (j p.2)) ≤ 2*(500*C*b^3+2*K*b)*(L^3*√(Φ/R)+tail κ l n L) := by
  have hH := w.rates.herm
  have hR := w.R_pos
  have k₁ := w.middle (hP.current p.1) (hP.spin p.2) (hP.spin e) hb (fun r => drop (cutoff R R) (r-1)) (fun r => drop_norm R R _) (fun r h => by have := drop_support hR h; omega) hK (u:=0) (v:=s p.2 e)
    (hB.neutral p.1 e) (hB.static p.2 e)
  have k₂ := w.middle (hP.spin p.1) (hP.current p.2) (hP.spin e) hb (drop (cutoff R R)) (drop_norm R R) (fun r h => by have := drop_support hR h; omega) hK (u:=s p.1 e) (v:=0)
    (hB.static p.1 e) (hB.neutral p.2 e)
  have e₁ : ∑ x ∈ box n, ∑ y ∈ box n, (F x*drop (cutoff R R) (y-x-1))•((0:ℂ)•D p.2 y+s p.2 e•j p.1 x) = s p.2 e•∑ x ∈ box n, F x•j p.1 x := by
    rw [smul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [zero_smul,zero_add]
    rw [← sum_smul,← mul_sum]
    by_cases hx : F x = 0
    · simp [hx]
    · have := w.room x hx
      have h := drop_sum (R:=R) (t:=R) hR (n:=n) (x:=x+1) (by omega) (by omega)
      simp only [← sub_sub] at h
      rw [h,mul_one,smul_comm]
  have e₂ : ∑ x ∈ box n, ∑ y ∈ box n, (F x*drop (cutoff R R) (y-x))•(s p.1 e•j p.2 y+(0:ℂ)•D p.1 x) = s p.1 e•∑ x ∈ box n, ∑ y ∈ box n, (F x*drop (cutoff R R) (y-x))•j p.2 y := by
    simp only [zero_smul,add_zero,smul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => smul_comm _ _ _
  rw [e₁] at k₁
  rw [e₂] at k₂
  unfold smeared
  generalize ∑ x ∈ box n, F x•sym (row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x-gibbs H β (row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x)•1) (around (cutoff R (3*R)) (D e) x) = X₁ at k₁ ⊢
  generalize ∑ x ∈ box n, F x•sym (row (drop (cutoff R R)) (D p.1) (j p.2) x-gibbs H β (row (drop (cutoff R R)) (D p.1) (j p.2) x)•1) (around (cutoff R (3*R)) (D e) x) = X₂ at k₂ ⊢
  generalize ∑ x ∈ box n, ∑ y ∈ box n, (F x*drop (cutoff R R) (y-x))•j p.2 y = Y at k₂ ⊢
  change deviation H β (X₁-cubic L F (kernel L R 0) (j p.1) (D p.2) (D e)-_) ≤ _ at k₁
  change deviation H β (X₂-cubic L F (kernel L R 1) (D p.1) (j p.2) (D e)-_) ≤ _ at k₂
  generalize cubic L F (kernel L R 0) (j p.1) (D p.2) (D e) = Z₁ at k₁ ⊢
  generalize cubic L F (kernel L R 1) (D p.1) (j p.2) (D e) = Z₂ at k₂ ⊢
  have he : X₁-X₂-(Z₁-Z₂)-(s p.2 e•∑ x ∈ box n, F x•j p.1 x-s p.1 e•∑ x ∈ box n, F x•j p.2 x)+s p.1 e•(Y-∑ x ∈ box n, F x•j p.2 x) =
      (X₁-Z₁-s p.2 e•∑ x ∈ box n, F x•j p.1 x)-(X₂-Z₂-s p.1 e•Y) := by
    rw [smul_sub]
    abel
  rw [he]
  refine (dev_sub hH _ _).trans ((add_le_add k₁ k₂).trans_eq (by ring))

/-- At one scale the total current is a time derivative, up to products of three separated operators, a term with the gradient of the weights, the change of the current by an average, and small errors. -/
theorem flow (hc : Commute H H₀) (hP : Pairing H₀ H β l b D j c z u m) (hB : Balance H β κ l L R D j s K) (hb : 1 ≤ b) (hK : 0 ≤ K) (hm : m ≤ 5*R) (e : ι) :
    deviation H β (dot H₀ (primitive H β R F D c z e)-∑ p : ι × ι, (2*c p*s p.2 e)•∑ x ∈ box n, F x•j p.1 x-cubics L F (kernel L R) D j c e+∑ p : ι × ι, (c p*s p.1 e)•smeared R F (j p.2)-gradient H β R F D j c u e) ≤
      flowCost C b K (Fintype.card (ι × ι))*(L^3*√(Φ/R)+tail κ l n L) := by
  have hH := w.rates.herm
  have hC := w.rates.one_le
  have hR := w.R_pos
  have hb₀ : 0 < b := by linarith
  let P := centered H β ∘ mixed c z (positive (cutoff R R)) (fun p => D p.1) (fun p => D p.2)
  let V := centered H β ∘ mixed c u (positive (cutoff R R)) (fun p x => j p.1 (x-1)) (fun p => D p.2)
  let T₁ (p : ι × ι) (x : ℤ) := row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x-gibbs H β (row (fun r => drop (cutoff R R) (r-1)) (j p.1) (D p.2) x)•1
  let T₂ (p : ι × ι) (x : ℤ) := row (drop (cutoff R R)) (D p.1) (j p.2) x-gibbs H β (row (drop (cutoff R R)) (D p.1) (j p.2) x)•1
  let G := around (cutoff R (3*R)) (D e)
  have hd := product_dot (H:=H₀) (F:=F) (fun x hx => by have := w.room x hx; omega) P V (fun x => ∑ p, c p•(T₁ p x-T₂ p x)) G (around (change (cutoff R (3*R))) (j e))
    (fun x hx => by have := w.room x hx; exact centered_flow hc hP hR (by omega) (by omega)) (fun x _ => around_dot (hP.current_inside e) (hP.flow e) _ x)
  have hG (x : ℤ) : G x-G (x-1) = around (change (cutoff R (3*R))) (D e) x := around_shift (hP.spin_inside e) _ x
  simp only [hG] at hd
  have hT : ∑ x ∈ box n, F x•sym (∑ p, c p•(T₁ p x-T₂ p x)) (G x) = ∑ p, c p•(∑ x ∈ box n, F x•sym (T₁ p x) (G x)-∑ x ∈ box n, F x•sym (T₂ p x) (G x)) := by
    simp only [map_sum,map_smul,map_sub,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,smul_sum,smul_sub,← sum_sub_distrib]
    rw [sum_comm]
    simp only [smul_comm (F _) (c _)]
  rw [hT] at hd
  have k₁ (p : ι × ι) := w.inner hP hB hb hK e p
  have k₂ := w.outer hb hP.coefficient (fun x => (hP.contact x).1) (fun x => (hP.contact x).2) (fun p => hP.shifted p.1) (fun p => hP.spin p.2) (hP.spin e)
  have k₃ := w.outer hb hP.coefficient (fun x => (hP.correction x).1) (fun x => (hP.correction x).2) (fun p => hP.spin p.1) (fun p => hP.spin p.2) (hP.current e)
  have hs := skew_sum (s:=s) hP.skew e fun i => ∑ x ∈ box n, F x•j i x
  let E₁ (p : ι × ι) := ∑ x ∈ box n, F x•sym (T₁ p x) (G x)-∑ x ∈ box n, F x•sym (T₂ p x) (G x)-(cubic L F (kernel L R 0) (j p.1) (D p.2) (D e)-cubic L F (kernel L R 1) (D p.1) (j p.2) (D e))-
      (s p.2 e•∑ x ∈ box n, F x•j p.1 x-s p.1 e•∑ x ∈ box n, F x•j p.2 x)+s p.1 e•smeared R F (j p.2)
  let E₂ := ∑ x ∈ box n, F x•sym (V x) (around (change (cutoff R (3*R))) (D e) x)-∑ p, c p•cubic L F (kernel L R 2) (fun x => j p.1 (x-1)) (D p.2) (D e)
  let E₃ := ∑ x ∈ box n, F x•sym (P x) (around (change (cutoff R (3*R))) (j e) x)-∑ p, c p•cubic L F (kernel L R 2) (D p.1) (D p.2) (j e)
  have he : dot H₀ (primitive H β R F D c z e)-∑ p : ι × ι, (2*c p*s p.2 e)•∑ x ∈ box n, F x•j p.1 x-cubics L F (kernel L R) D j c e+∑ p : ι × ι, (c p*s p.1 e)•smeared R F (j p.2)-gradient H β R F D j c u e =
      ∑ p, c p•E₁ p+E₂-E₃ := by
    rw [show dot H₀ (primitive H β R F D c z e) = dot H₀ (∑ x ∈ box n, F x•sym (P x) (G x)) from rfl,hd,← hs]
    rw [show gradient H β R F D j c u e = ∑ x ∈ box n, (F x-F (x-1))•sym (V x) (G (x-1)) from rfl]
    simp only [cubics,E₁,E₂,E₃,smul_sub,smul_add,sum_sub_distrib,sum_add_distrib,mul_smul]
    abel
  rw [he]
  have h₁ : deviation H β (∑ p, c p•E₁ p) ≤ ∑ _p : ι × ι, b*(2*(500*C*b^3+2*K*b)*(L^3*√(Φ/R)+tail κ l n L)) := (dev_sum hH _ _).trans (sum_le_sum fun p _ => by
    rw [dev_smul hH]
    exact mul_le_mul (hP.coefficient p) (k₁ p) (dev_nonneg _ _ _) hb₀.le)
  refine (dev_sub hH _ _).trans ((add_le_add ((deviation_sum _ _ _ _ hH).trans (add_le_add h₁ k₂)) k₃).trans (le_of_eq ?_))
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold flowCost
  ring

/-- At one scale the total current is a time derivative, up to products of three separated operators and small errors. -/
theorem derivative (hc : Commute H H₀) (hP : Pairing H₀ H β l b D j c z u m) (hB : Balance H β κ l L R D j s K) (hb : 1 ≤ b) (hK : 0 ≤ K) (hm : m ≤ 5*R) (e : ι) :
    deviation H β (dot H₀ (primitive H β R F D c z e)-∑ p : ι × ι, (2*c p*s p.2 e)•∑ x ∈ box n, F x•j p.1 x-cubics L F (kernel L R) D j c e) ≤
      totalCost C b K (Fintype.card (ι × ι))*error κ l n L R Φ Δ := by
  have hH := w.rates.herm
  have hC := w.rates.one_le
  have hb₀ : 0 < b := by linarith
  have k₁ := w.flow hc hP hB hb hK hm e
  have k₂ : deviation H β (∑ p : ι × ι, (c p*s p.1 e)•smeared R F (j p.2)) ≤ ∑ _p : ι × ι, b*K*(40*C*b*(R^3*Δ)) := (dev_sum hH _ _).trans (sum_le_sum fun p _ => by
    rw [dev_smul hH,norm_mul]
    exact mul_le_mul (mul_le_mul (hP.coefficient p) (hB.bounded p.1 e) (norm_nonneg _) hb₀.le) (w.smear (hP.current p.2) hb₀) (dev_nonneg _ _ _) (by positivity))
  have k₃ := w.crude hb hP.coefficient (fun x => (hP.contact x).1) (fun x => (hP.contact x).2) (fun p => hP.shifted p.1) (fun p => hP.spin p.2) (hP.spin e) (fun x => F x-F (x-1)) (s:=1) (by norm_num)
  have h₂ : √(∑ x ∈ box n, ‖F x-F (x-1)‖^2) ≤ Δ := Real.sqrt_le_iff.mpr ⟨w.nonneg,w.slow _⟩
  have h₃ : deviation H β (gradient H β R F D j c u e) ≤ 432*C*(1+5*Fintype.card (ι × ι))*b^4*(R^3*Δ) := k₃.trans (by gcongr)
  have hE := w.size_parts
  generalize gradient H β R F D j c u e = E₄ at k₁ h₃
  generalize ∑ p : ι × ι, (c p*s p.1 e)•smeared R F (j p.2) = S at k₁ k₂
  generalize dot H₀ (primitive H β R F D c z e)-∑ p : ι × ι, (2*c p*s p.2 e)•∑ x ∈ box n, F x•j p.1 x-cubics L F (kernel L R) D j c e = Y at k₁ ⊢
  rw [show Y = (Y+S-E₄)-S+E₄ by abel]
  refine (deviation_sum _ _ _ _ hH).trans ((add_le_add ((dev_sub hH _ _).trans (add_le_add k₁ k₂)) h₃).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have h₄ : 0 ≤ flowCost C b K (Fintype.card (ι × ι)) := by unfold flowCost; positivity
  have h₅ : 0 ≤ 432*C*(1+5*Fintype.card (ι × ι))*b^4 := by positivity
  have h₈ : 0 ≤ Fintype.card (ι × ι)*(b*K*(40*C*b)) := by positivity
  have h₆ := mul_le_mul_of_nonneg_left hE.1 h₄
  have h₇ := mul_le_mul_of_nonneg_left hE.2.1 h₅
  have h₉ := mul_le_mul_of_nonneg_left hE.2.1 h₈
  unfold totalCost pairCost
  unfold flowCost at h₆ ⊢
  linarith

/-- The size of the primitive. -/
theorem primitive_size (hP : Pairing H₀ H β l b D j c z u m) (hb : 1 ≤ b) (e : ι) :
    deviation H β (primitive H β R F D c z e) ≤ 432*C*(1+5*Fintype.card (ι × ι))*b^4*(R^3*√Φ) := by
  have k := w.crude hb hP.coefficient (fun x => (hP.correction x).1) (fun x => (hP.correction x).2) (fun p => hP.spin p.1) (fun p => hP.spin p.2) (hP.spin e) F (s:=0) (by norm_num)
  simp only [sub_zero] at k
  have hC := w.rates.one_le
  exact k.trans (by gcongr; exact w.total)

end Window
end Kpz.ThermalOrder
