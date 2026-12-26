import Kpz.ThermalOrder.Cubics
import Kpz.ThermalOrder.Ramp

/-!
# The time derivative averaged over the size of the cutoff

After an average over the size of the cutoff, the total current is a time derivative up to five kinds of products of three separated operators, averages of the current over short distances, and small errors.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

section avg
variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] {r : ℕ}

theorem avg_add (f g : ℕ → M) : avg r (fun R => f R+g R) = avg r f+avg r g := by
  unfold avg
  rw [sum_add_distrib,smul_add]

theorem avg_sub' (f g : ℕ → M) : avg r (fun R => f R-g R) = avg r f-avg r g := by
  unfold avg
  rw [sum_sub_distrib,smul_sub]

theorem avg_smul (z : ℂ) (f : ℕ → M) : avg r (fun R => z•f R) = z•avg r f := by
  unfold avg
  rw [← smul_sum,smul_comm]

theorem avg_smul_right (f : ℕ → ℂ) (X : M) : avg r (fun R => f R•X) = avg r f•X := by
  unfold avg
  rw [← sum_smul,smul_assoc]

theorem avg_sum {I : Type*} (s : Finset I) (f : I → ℕ → M) : avg r (fun R => ∑ i ∈ s, f i R) = ∑ i ∈ s, avg r (f i) := by
  unfold avg
  rw [sum_comm,smul_sum]

theorem avg_map (T : M →ₗ[ℂ] M') (f : ℕ → M) : T (avg r f) = avg r fun R => T (f R) := by
  unfold avg
  rw [map_smul,map_sum]

theorem avg_same (hr : 0 < r) (X : M) : avg r (fun _ => X) = X := by
  have : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [avg,sum_const,Nat.card_Ico,show 2*r-r = r by omega,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ this,one_smul]

theorem avg_congr {f g : ℕ → M} (h : ∀ R, r ≤ R → R < 2*r → f R = g R) : avg r f = avg r g :=
  congrArg ((r:ℂ)⁻¹•·) (sum_congr rfl fun R hR => h R (mem_Ico.mp hR).1 (mem_Ico.mp hR).2)
end avg

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d (n+1)} {β : ℝ} {r : ℕ}

theorem avg_dev (hH : Hᴴ = H) (hr : 0 < r) (f : ℕ → Obs d (n+1)) {t : ℝ} (h : ∀ R, r ≤ R → R < 2*r → deviation H β (f R) ≤ t) : deviation H β (avg r f) ≤ t := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [avg,dev_smul hH,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hr']
  refine (dev_sum hH _ _).trans ((sum_le_sum fun R hR => h R (mem_Ico.mp hR).1 (mem_Ico.mp hR).2).trans_eq ?_)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 2*r-r = r by omega]

omit [NeZero d] in
theorem cubic_avg (L : ℕ) (F : ℤ → ℂ) (k : ℕ → ℤ → ℤ → ℂ) (A B D : ℤ → Obs d (n+1)) : cubic L F (fun x y => avg r fun R => k R x y) A B D = avg r fun R => cubic L F (k R) A B D := by
  unfold cubic
  rw [avg_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [avg_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [avg_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [avg_smul_right]
  congr 1
  exact (avg_smul (F x) fun R => k R (y-x) (z-x)).symm

variable {ι : Type} [Fintype ι]

/-- The five kinds of products of three operators. -/
def fields (D j : ι → ℤ → Obs d (n+1)) (p : ι × ι) (e : ι) (i : Fin 5) : Fin 3 → ℤ → Obs d (n+1) :=
  match i with
  | 0 => ![j p.1,D p.2,D e]
  | 1 => ![D p.1,j p.2,D e]
  | 2 => ![fun x => j p.1 (x-1),D p.2,D e]
  | 3 => ![D p.1,D p.2,j e]
  | 4 => ![fun x => j p.1 (x-1),D p.2,D e]

/-- The currents of the three factors. -/
def currents (j : ι → ℤ → Obs d (n+1)) (p : ι × ι) (e : ι) (i : Fin 5) : Fin 3 → ℤ → Obs d (n+1) :=
  match i with
  | 0 => ![j p.1,j p.2,j e]
  | 1 => ![j p.1,j p.2,j e]
  | 2 => ![fun x => j p.1 (x-1),j p.2,j e]
  | 3 => ![j p.1,j p.2,j e]
  | 4 => ![fun x => j p.1 (x-1),j p.2,j e]

/-- The factor that is a current. -/
def place : Fin 5 → Fin 3 := ![0,1,0,2,0]

/-- The kernel of a product. -/
def kind : Fin 5 → Fin 4 := ![0,1,2,2,3]

/-- The sign of a product. -/
def sign : Fin 5 → ℂ := ![1,-1,1,-1,1]

/-- The weights of a product: the last kind has the gradient. -/
def load (F : ℤ → ℂ) (i : Fin 5) : ℤ → ℂ := if i = 4 then fun x => F x-F (x-1) else F

theorem sign_norm (i : Fin 5) : ‖sign i‖ = 1 := by fin_cases i <;> simp [sign]

variable {l L m : ℕ} {b C κ Φ Φ' Δ Δ' K : ℝ} {F : ℤ → ℂ} {D j : ι → ℤ → Obs d (n+1)} {c : ι × ι → ℂ} {z u : ℤ → Obs d (n+1)} {s : ι → ι → ℂ}

section
variable {A B E A' B' E' : ℤ → Obs d (n+1)}

theorem three_fields (h₀ : Field H β l b A) (h₁ : Field H β l b B) (h₂ : Field H β l b E) (s : Fin 3) : Field H β l b ((![A,B,E] : Fin 3 → ℤ → Obs d (n+1)) s) := by
  fin_cases s
  · exact h₀
  · exact h₁
  · exact h₂

theorem trio_first (h₀ : Field H β l b A) (h₁ : Field H β l b B) (h₂ : Field H β l b E) (k₁ : Field H β l b B') (k₂ : Field H β l b E') (f₁ : ∀ x, dot H₀ (B x) = B' (x-1)-B' x) (f₂ : ∀ x, dot H₀ (E x) = E' (x-1)-E' x) :
    Trio H₀ H β l b 0 ![A,B,E] ![A,B',E'] := by
  refine ⟨three_fields h₀ h₁ h₂,three_fields h₀ k₁ k₂,rfl,fun s hs x => ?_⟩
  fin_cases s
  · exact (hs rfl).elim
  · exact f₁ x
  · exact f₂ x

theorem trio_second (h₀ : Field H β l b A) (h₁ : Field H β l b B) (h₂ : Field H β l b E) (k₁ : Field H β l b A') (k₂ : Field H β l b E') (f₁ : ∀ x, dot H₀ (A x) = A' (x-1)-A' x) (f₂ : ∀ x, dot H₀ (E x) = E' (x-1)-E' x) :
    Trio H₀ H β l b 1 ![A,B,E] ![A',B,E'] := by
  refine ⟨three_fields h₀ h₁ h₂,three_fields k₁ h₁ k₂,rfl,fun s hs x => ?_⟩
  fin_cases s
  · exact f₁ x
  · exact (hs rfl).elim
  · exact f₂ x

theorem trio_third (h₀ : Field H β l b A) (h₁ : Field H β l b B) (h₂ : Field H β l b E) (k₁ : Field H β l b A') (k₂ : Field H β l b B') (f₁ : ∀ x, dot H₀ (A x) = A' (x-1)-A' x) (f₂ : ∀ x, dot H₀ (B x) = B' (x-1)-B' x) :
    Trio H₀ H β l b 2 ![A,B,E] ![A',B',E] := by
  refine ⟨three_fields h₀ h₁ h₂,three_fields k₁ k₂ h₂,rfl,fun s hs x => ?_⟩
  fin_cases s
  · exact f₁ x
  · exact f₂ x
  · exact (hs rfl).elim
end

theorem Pairing.trio (hP : Pairing H₀ H β l b D j c z u m) (p : ι × ι) (e : ι) (i : Fin 5) : Trio H₀ H β l b (place i) (fields D j p e i) (currents j p e i) :=
  match i with
  | 0 => trio_first (hP.current _) (hP.spin _) (hP.spin _) (hP.current _) (hP.current _) (hP.flow _) (hP.flow _)
  | 1 => trio_second (hP.spin _) (hP.current _) (hP.spin _) (hP.current _) (hP.current _) (hP.flow _) (hP.flow _)
  | 2 => trio_first (hP.shifted _) (hP.spin _) (hP.spin _) (hP.current _) (hP.current _) (hP.flow _) (hP.flow _)
  | 3 => trio_third (hP.spin _) (hP.spin _) (hP.current _) (hP.current _) (hP.current _) (hP.flow _) (hP.flow _)
  | 4 => trio_first (hP.shifted _) (hP.spin _) (hP.spin _) (hP.current _) (hP.current _) (hP.flow _) (hP.flow _)

/-- One of the products of three operators with an averaged kernel. -/
def product₃ (L r : ℕ) (F : ℤ → ℂ) (D j : ι → ℤ → Obs d (n+1)) (p : ι × ι) (e : ι) (i : Fin 5) : Obs d (n+1) :=
  cubic L (load F i) (smoothKernel L r (kind i)) (fields D j p e i 0) (fields D j p e i 1) (fields D j p e i 2)

omit [NeZero d] in
/-- The five products together. -/
theorem products_avg (L : ℕ) (F : ℤ → ℂ) (D j : ι → ℤ → Obs d (n+1)) (c : ι × ι → ℂ) (e : ι) :
    ∑ p, c p•∑ i, sign i•product₃ L r F D j p e i = avg r (fun R => cubics L F (kernel L R) D j c e)+avg r fun R => edges₃ L R F D j c e := by
  rw [← avg_add]
  unfold cubics edges₃
  simp only [← sum_add_distrib,← smul_add]
  rw [avg_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [avg_smul]
  congr 1
  rw [Fin.sum_univ_five,avg_add,avg_sub',avg_add,avg_sub']
  change (1:ℂ)•cubic L F (fun x y => avg r fun R => drop (cutoff R R) (x-1)*cutoff R (3*R) y) (j p.1) (D p.2) (D e)+(-1:ℂ)•cubic L F (fun x y => avg r fun R => drop (cutoff R R) x*cutoff R (3*R) y) (D p.1) (j p.2) (D e)+
    (1:ℂ)•cubic L F (fun x y => avg r fun R => long L R x*change (cutoff R (3*R)) y) (fun x => j p.1 (x-1)) (D p.2) (D e)+(-1:ℂ)•cubic L F (fun x y => avg r fun R => long L R x*change (cutoff R (3*R)) y) (D p.1) (D p.2) (j e)+
    (1:ℂ)•cubic L (fun x => F x-F (x-1)) (fun x y => avg r fun R => long L R x*cutoff R (3*R) (y+1)) (fun x => j p.1 (x-1)) (D p.2) (D e) = _
  rw [cubic_avg,cubic_avg,cubic_avg,cubic_avg,cubic_avg,one_smul,one_smul,one_smul,neg_one_smul,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg]
  rfl

/-- **The averaged time derivative.** -/
theorem flow_average (hc : Commute H H₀) (hr : 0 < r) (w : ∀ R, r ≤ R → R < 2*r → Window H β C κ l L R F Φ Δ) (w' : ∀ R, r ≤ R → R < 2*r → Window H β C κ l L R (fun x => F x-F (x-1)) Φ' Δ') (hP : Pairing H₀ H β l b D j c z u m)
    (hB : ∀ R, r ≤ R → R < 2*r → Balance H β κ l L R D j s K) (hb : 1 ≤ b) (hK : 0 ≤ K) (hm : m ≤ 5*r) (e : ι) :
    deviation H β (dot H₀ (avg r fun R => primitive H β R F D c z e)-∑ p : ι × ι, (2*c p*s p.2 e)•∑ x ∈ box n, F x•j p.1 x-∑ p, c p•∑ i, sign i•product₃ L r F D j p e i+
      ∑ p : ι × ι, (c p*s p.1 e)•avg r (fun R => smeared R F (j p.2))-∑ p : ι × ι, (c p*(s p.2 e*avg r (mass L)))•∑ x ∈ box n, (F x-F (x-1))•j p.1 (x-1)) ≤
      flowCost C b K (Fintype.card (ι × ι))*(L^3*√(Φ/r)+tail κ l n L)+nearCost C b K (Fintype.card (ι × ι))*(L^3*√(Φ'*(2*r))+tail κ l n L) := by
  have w₀ := w r le_rfl (by omega)
  have hH := w₀.rates.herm
  have hC := w₀.rates.one_le
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hb₀ : 0 < b := by linarith
  have hΦ : 0 ≤ Φ := (sum_nonneg fun _ _ => sq_nonneg _).trans w₀.total
  have hΦ' : 0 ≤ Φ' := (sum_nonneg fun _ _ => sq_nonneg _).trans (w' r le_rfl (by omega)).total
  have e₁ : ∑ p : ι × ι, (c p*s p.1 e)•avg r (fun R => smeared R F (j p.2)) = avg r fun R => ∑ p : ι × ι, (c p*s p.1 e)•smeared R F (j p.2) := by
    rw [avg_sum]
    exact sum_congr rfl fun p _ => (avg_smul _ _).symm
  have e₂ : ∑ p : ι × ι, (c p*(s p.2 e*avg r (mass L)))•∑ x ∈ box n, (F x-F (x-1))•j p.1 (x-1) = avg r fun R => ∑ p : ι × ι, (c p*(s p.2 e*mass L R))•∑ x ∈ box n, (F x-F (x-1))•j p.1 (x-1) := by
    rw [avg_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [avg_smul_right]
    congr 1
    rw [← mul_assoc]
    simp only [← mul_assoc]
    exact (avg_smul (c p*s p.2 e) (mass L)).symm
  rw [products_avg,e₁,e₂,avg_map]
  have e₃ := avg_same hr (∑ p : ι × ι, (2*c p*s p.2 e)•∑ x ∈ box n, F x•j p.1 x)
  rw [← e₃,← avg_add,← avg_sub',← avg_sub',← avg_add,← avg_sub']
  refine avg_dev hH hr _ fun R h₁ h₂ => ?_
  have h₁' : (r:ℝ) ≤ R := by exact_mod_cast h₁
  have h₂' : (R:ℝ) ≤ 2*r := by exact_mod_cast h₂.le
  have k₁ := (w R h₁ h₂).flow hc hP (hB R h₁ h₂) hb hK (by omega) e
  have k₂ := (w' R h₁ h₂).gradient_form hP (hB R h₁ h₂) hb hK e
  generalize gradient H β R F D j c u e = E₄ at k₁ k₂
  generalize dot H₀ (primitive H β R F D c z e) = Y₁ at k₁ ⊢
  generalize ∑ p : ι × ι, (2*c p*s p.2 e)•∑ x ∈ box n, F x•j p.1 x = Y₂ at k₁ ⊢
  generalize cubics L F (kernel L R) D j c e = Y₃ at k₁ ⊢
  generalize ∑ p : ι × ι, (c p*s p.1 e)•smeared R F (j p.2) = Y₄ at k₁ ⊢
  generalize edges₃ L R F D j c e = Y₅ at k₂ ⊢
  generalize ∑ p : ι × ι, (c p*(s p.2 e*mass L R))•∑ x ∈ box n, (F x-F (x-1))•j p.1 (x-1) = Y₆ at k₂ ⊢
  rw [show Y₁-Y₂-(Y₃+Y₅)+Y₄-Y₆ = (Y₁-Y₂-Y₃+Y₄-E₄)+(E₄-Y₅-Y₆) by abel]
  refine (deviation_sum _ _ _ _ hH).trans (add_le_add (k₁.trans ?_) (k₂.trans ?_))
  · refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hΦ hr' h₁')) (by positivity)) le_rfl) ?_
    unfold flowCost
    positivity
  · refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₂' hΦ')) (by positivity)) le_rfl) ?_
    unfold nearCost
    positivity

end Kpz.ThermalOrder
