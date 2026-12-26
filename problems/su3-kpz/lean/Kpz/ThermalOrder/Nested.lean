import Kpz.ThermalOrder.Nodes
import Kpz.ThermalOrder.Region

/-!
# Products of a current and two charges with a smooth kernel

A kernel that changes slowly is expanded on a sequence of finer and finer grids. The coefficients on the finer grids decrease geometrically, and the errors of the approximate primitives grow at a slower rate.
The sum of all errors is therefore bounded by the error on the coarsest grid. The part of the kernel that is not resolved on the finest grid is small.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d (n+1)} {β C κ Λ N b k ν e ϑ : ℝ} {f j : Fin 3 → ℤ → Obs d (n+1)} {ε : ℕ → ℕ → ℝ} {l m P I : ℕ} {ρ w : ℕ → ℕ} {lo hi : ℤ} {t : Fin 3} {X : Finset ℤ} {K : (Fin 3 → ℤ) → ℂ}
  {x₀ : ℤ} {a s R q : ℕ}

/-- A sequence of grids, with approximate primitives of the currents on all grids. The number `e` bounds the errors on the first grid. -/
structure Grids (H₀ H : Obs d (n+1)) (β C κ : ℝ) (j : Fin 3 → ℤ → Obs d (n+1)) (Λ : ℝ) (ε : ℕ → ℕ → ℝ) (N : ℝ) (m P I : ℕ) (ρ : ℕ → ℕ) (lo hi : ℤ) (l : ℕ) (e ϑ : ℝ) : Prop where
  levels : ∀ i ≤ I, ∀ s, Levels H₀ H β C κ (j s) Λ (ε i) N m P (ρ i) lo hi
  factor : 6*Λ ≤ m
  mono : ∀ i q r, q ≤ r → ε i q ≤ ε i r
  two : ∀ i q, ε i (q+1) ≤ 2*ε i q
  scale : ∀ i ≤ I, ρ i*m^i = ρ 0
  wide : 2*l ≤ ρ I
  first : ∀ i ≤ I, ε i 1 ≤ 2^i*e
  remainder : (2*(Λ/m))^P ≤ ϑ

/-- A kernel in a tube with separated points, bounded by `k` and with slope `ν`. -/
structure Smooth3 (K : (Fin 3 → ℤ) → ℂ) (k ν : ℝ) (x₀ : ℤ) (a s R q : ℕ) : Prop where
  norm : ∀ p, ‖K p‖ ≤ k
  slope : ∀ p p', ‖K p-K p'‖ ≤ ν*∑ s, |((p s-p' s:ℤ):ℝ)|
  region : ∀ p, K p ≠ 0 → Region x₀ a s R p
  separate : ∀ p, K p ≠ 0 → ∀ u v, u ≠ v → (q:ℤ) ≤ |p u-p v|
  nonneg : 0 ≤ ν

/-- The volume of the support, up to a constant. -/
def volume (a s R : ℕ) : ℝ := 1458*(a*s*R)

/-- The exponentially small part of the estimate for a kernel. -/
def rest (C κ N b k : ℝ) (m P I : ℕ) (ρ : ℕ → ℕ) (V : ℝ) : ℝ := (I+1)*(192*V*(4*k*cellNorm N b m P (ρ 0))*√(2*(C*Real.exp (-(κ*ρ I)))))

/-- The configurations that occur in the expansion of a kernel. -/
def Around (K : (Fin 3 → ℤ) → ℂ) (ρ : ℕ → ℕ) (I : ℕ) : Set (ℝ × (Fin 3 → ℝ)) :=
  {q | (0 ≤ q.1 ∧ q.1 ≤ 2*ρ 0) ∧ (∀ u v, u ≠ v → q.1+q.1+ρ I ≤ |q.2 u-q.2 v|) ∧ ∃ p, K p ≠ 0 ∧ ∀ s, |q.2 s-p s| ≤ ρ 0}

theorem detail_support {ρ : ℕ → ℕ} (hρ : ∀ i ≤ I, 0 < ρ i ∧ ρ i ≤ ρ 0) {i : ℕ} (hi : i ≤ I) {c : Fin 3 → ℤ} (h : detail t ρ K i c ≠ 0) : ∃ p, K p ≠ 0 ∧ ∀ s, |ρ i*c s-p s| ≤ ρ 0 := by
  cases i with
  | zero => exact ⟨_,h,fun s => by simp⟩
  | succ i =>
    by_cases h₀ : K (fun s => ρ (i+1)*c s) = 0
    · have h₁ : interpolate t (ρ i) K (fun s => ρ (i+1)*c s) ≠ 0 := fun hc => h (by rw [detail,h₀,hc,sub_zero])
      obtain ⟨b,hb,hK⟩ := interpolate_support h₁
      refine ⟨_,hK,fun s => ?_⟩
      have h₂ := corners_close (hρ i (by omega)).1 hb s
      rw [abs_sub_comm]
      exact h₂.trans (by exact_mod_cast (hρ i (by omega)).2)
    · exact ⟨_,h₀,fun s => by simp⟩

/-- **A sum of products of a current and two charges with a smooth kernel** is a time derivative up to an error proportional to the errors on short blocks, and up to a part that is not resolved by the grids. -/
theorem nested (hR : Rates H β C κ) (ht : Trio H₀ H β l b t f j) (hG : Grids H₀ H β C κ j Λ ε N m P I ρ lo hi l e ϑ) (hb : 1 ≤ b) (hK : Smooth3 K k ν x₀ a s R q) (hq : 10*ρ 0 ≤ q) (hqs : q ≤ s) (hsR : s ≤ R) (hqa : q ≤ a)
    (hν : 3*ρ 0*ν ≤ k) (hlo : lo+R+3*ρ 0 ≤ x₀) (hhi : x₀+a+R+3*ρ 0 ≤ hi) (hX : Icc lo hi ⊆ X) (hsmall : volume a s R*Real.exp (-(κ*ρ I)) ≤ 1) :
    ∃ W F Q : Obs d (n+1), dot H₀ W = ∑ p ∈ Fintype.piFinset fun _ : Fin 3 => X, K p•triple (fun s => f s (p s))+F-Q ∧
      ((∃ M, Cloud H β (Around K ρ I) M W ∧ M ≤ (I+1)*(volume a s R*(4*k*cellNorm N b m P (ρ 0)))) ∧ ∃ M, Cloud H β (Around K ρ I) M F ∧ M ≤ (I+1)*(volume a s R*(4*k*cellNorm N b m P (ρ 0)))) ∧
      deviation H β W ≤ 6080*slotCost C b l^3*√(volume a s R)*k*(ρ 0*(Λ/m))+rest C κ N b k m P I ρ (volume a s R) ∧
      deviation H β F ≤ 6080*slotCost C b l^3*√(volume a s R)*k*(e+ϑ)+rest C κ N b k m P I ρ (volume a s R) ∧
      deviation H β Q ≤ 2*C*(l+1)^3*b^3*√(volume a s R)*(3*ρ I*ν) := by
  classical
  have hC := hR.one_le
  have hκ := hR.pos
  have hb₀ : 0 < b := by linarith
  have hk : 0 ≤ k := (norm_nonneg _).trans (hK.norm 0)
  have hν₀ := hK.nonneg
  have hΛ := (hG.levels 0 (Nat.zero_le I) t).one_le
  have hm₀ : (6:ℝ) ≤ m := by linarith [hG.factor]
  have hm₁ : 6 ≤ m := by exact_mod_cast hm₀
  have hN := (hG.levels 0 (Nat.zero_le I) t).norm
  have hρ (i : ℕ) (hi : i ≤ I) : 0 < ρ i ∧ ρ i ≤ ρ 0 := by
    refine ⟨(hG.levels i hi t).width,?_⟩
    rw [← hG.scale i hi]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hρI (i : ℕ) (hi : i ≤ I) : ρ I ≤ ρ i := by
    have h₁ := hG.scale i hi
    have h₂ := hG.scale I le_rfl
    have h₃ : m^i ≤ m^I := Nat.pow_le_pow_right (by omega) hi
    by_contra hc
    have : ρ i*m^i < ρ I*m^I := Nat.mul_lt_mul_of_lt_of_le (by omega) h₃ (Nat.pow_pos (by omega))
    omega
  have hρ₀ := (hρ 0 (Nat.zero_le I)).1
  let r : ℕ → ℕ := fun i => if i ≤ I then ρ i else ρ I
  let κ' : ℕ → ℕ := fun i => if i < I then m else 1
  have hr (i : ℕ) (hi : i ≤ I) : r i = ρ i := ite_eq_left hi
  have hr₀ (i : ℕ) : 0 < r i := by
    simp only [r]
    split
    · exact (hρ i (by assumption)).1
    · exact (hρ I le_rfl).1
  have hr₁ (i : ℕ) : 0 < κ' i := by
    simp only [κ']
    split <;> omega
  have hr₂ (i : ℕ) : r i = r (i+1)*κ' i := by
    by_cases h : i < I
    · simp only [r,κ',ite_eq_left h.le,ite_eq_left h,ite_eq_left (show i+1 ≤ I by omega)]
      have h₁ := hG.scale i h.le
      have h₂ := hG.scale (i+1) h
      rw [pow_succ,mul_comm (m^i) m,← mul_assoc,← h₁] at h₂
      exact (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h₂).symm
    · simp only [r,κ',ite_eq_right h,ite_eq_right (show ¬i+1 ≤ I by omega),mul_one]
      split
      · rw [show i = I by omega]
      · rfl
  have hdr (i : ℕ) (hi : i ≤ I) (c : Fin 3 → ℤ) : detail t r K i c = detail t ρ K i c := by
    cases i with
    | zero => simp only [detail,hr 0 hi]
    | succ i => simp only [detail,hr (i+1) hi,hr i (by omega)]
  have hsup (i : ℕ) (hi : i ≤ I) (c : Fin 3 → ℤ) (h : detail t ρ K i c ≠ 0) := detail_support (K:=K) (t:=t) hρ hi h
  have hreg (i : ℕ) (hi : i ≤ I) (c : Fin 3 → ℤ) (h : detail t ρ K i c ≠ 0) : Region (x₀-ρ 0) (a+2*ρ 0) (s+2*ρ 0) (R+2*ρ 0) fun u => ρ i*c u := by
    obtain ⟨p,hp,hc⟩ := hsup i hi c h
    exact (hK.region p hp).move hc
  have hV₀ : 0 ≤ volume a s R := by unfold volume; positivity
  have hcount {r' : ℕ} {T : Finset (Fin 3 → ℤ)} (hT : T.card*r'^3 ≤ 54*((a+2*ρ 0)*(s+2*ρ 0)*(R+2*ρ 0))) : (T.card:ℝ)*(r':ℝ)^3 ≤ volume a s R := by
    have h₁ : (a+2*ρ 0)*(s+2*ρ 0)*(R+2*ρ 0) ≤ 3*a*(3*s)*(3*R) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h₂ : T.card*r'^3 ≤ 1458*(a*s*R) := by
      refine hT.trans ((Nat.mul_le_mul_left 54 h₁).trans_eq ?_)
      ring
    unfold volume
    exact_mod_cast h₂
  have hexT (i : ℕ) : ∃ T : Finset (Fin 3 → ℤ), i ≤ I → (∀ c, c ∈ T ↔ detail t ρ K i c ≠ 0) ∧ (T.card:ℝ)*(ρ i:ℝ)^3 ≤ volume a s R := by
    by_cases hi : i ≤ I
    · have h₀ := hρ i hi
      obtain ⟨T,h₁,h₂⟩ := region_card (ρ:=ρ i) (a:=a+2*ρ 0) (e:=s+2*ρ 0) (R:=R+2*ρ 0) h₀.1 (by omega) (by omega) (by omega) (x₀-ρ 0)
      refine ⟨T.filter fun c => detail t ρ K i c ≠ 0,fun _ => ⟨fun c => by rw [mem_filter]; exact ⟨And.right,fun h => ⟨h₁ c (hreg i hi c h),h⟩⟩,?_⟩⟩
      exact hcount ((Nat.mul_le_mul_right _ (card_filter_le _ _)).trans h₂)
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose T hT using hexT
  let g : ℕ → ℝ := fun i => 4*k*(1/4)^i
  have hg₀ (i : ℕ) : 0 ≤ g i := by positivity
  have hρr (i : ℕ) (hi : i ≤ I) : (ρ i:ℝ)*(m:ℝ)^i = ρ 0 := by exact_mod_cast hG.scale i hi
  have hquarter (i : ℕ) (hi : i ≤ I) : (ρ i:ℝ) ≤ ρ 0*(1/4)^i := by
    have h₁ : (4:ℝ)^i ≤ (m:ℝ)^i := pow_le_pow_left₀ (by norm_num) (by linarith) i
    have h₂ : (ρ i:ℝ)*4^i ≤ ρ 0 := (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans_eq (hρr i hi)
    rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact h₂
  have hdet (i : ℕ) (hi : i ≤ I) (c : Fin 3 → ℤ) : ‖detail t ρ K i c‖ ≤ g i := by
    cases i with
    | zero => exact (hK.norm _).trans (by simp only [g,pow_zero]; linarith)
    | succ i =>
      refine (interpolate_close (hρ i (by omega)).1 hν₀ hK.slope _).trans ?_
      calc _ ≤ 3*(ρ 0*(1/4)^i)*ν := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hquarter i (by omega)) (by norm_num)) hν₀
        _ = 3*ρ 0*ν*(1/4)^i := by ring
        _ ≤ k*(1/4)^i := mul_le_mul_of_nonneg_right hν (by positivity)
        _ = _ := by simp only [g]; ring
  have hsepc (i : ℕ) (hi : i ≤ I) (c : Fin 3 → ℤ) (h : detail t ρ K i c ≠ 0) (u v : Fin 3) (huv : u ≠ v) : 8*(ρ 0:ℤ) ≤ |ρ i*c u-ρ i*c v| := by
    obtain ⟨p,hp,hc⟩ := hsup i hi c h
    have h₁ := hK.separate p hp u v huv
    have h₂ := hc u
    have h₃ := hc v
    have h₄ : |p u-p v| ≤ |p u-ρ i*c u|+|ρ i*c u-ρ i*c v|+|ρ i*c v-p v| := by
      calc _ = |(p u-ρ i*c u)+(ρ i*c u-ρ i*c v)+(ρ i*c v-p v)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_sub_comm (p u) (ρ i*c u)] at h₄
    have : 10*(ρ 0:ℤ) ≤ q := by exact_mod_cast hq
    linarith
  have hin (i : ℕ) (hi' : i ≤ I) (c : Fin 3 → ℤ) (h : detail t ρ K i c ≠ 0) (u : Fin 3) : lo+2*(ρ 0:ℤ) ≤ (ρ i:ℤ)*c u ∧ (ρ i:ℤ)*c u+2*(ρ 0:ℤ) ≤ hi := by
    obtain ⟨p,hp,hc⟩ := hsup i hi' c h
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄,-⟩ := hK.region p hp
    have h₅ := abs_le.mp (hc u)
    have h₆ := abs_le.mp h₃
    have h₇ := abs_le.mp h₄
    have h₈ : x₀-R ≤ p u ∧ p u ≤ x₀+a+R := by fin_cases u <;> constructor <;> simp <;> linarith
    constructor <;> linarith
  have hex (i : ℕ) : ∃ W F : Obs d (n+1), i ≤ I → dot H₀ W = ∑ p ∈ Fintype.piFinset fun _ : Fin 3 => X, (∑ c ∈ T i, detail t ρ K i c*weights t (ρ i) c p)•triple (fun s => f s (p s))+F ∧
      (Cloud H β (configurations (ρ i) (T i)) ((T i).card*(g i*cellNorm N b m P (ρ i))) W ∧ Cloud H β (configurations (ρ i) (T i)) ((T i).card*(g i*cellNorm N b m P (ρ i))) F) ∧
      deviation H β W ≤ 380*√(T i).card*(g i*cellSize C b l (ρ i))*(ρ i*(Λ/m))+residue C κ N b (g i) m P (ρ i) (T i).card ∧
      deviation H β F ≤ 190*√(T i).card*(g i*cellSize C b l (ρ i))*(4*ε i 1+(2*(Λ/m))^P)+residue C κ N b (g i) m P (ρ i) (T i).card := by
    by_cases hi : i ≤ I
    · have h₀ := hρ i hi
      have hmem := (hT i hi).1
      have hw := hG.wide
      have hle := hρI i hi
      obtain ⟨W,F,h⟩ := grid_sum (X:=X) hR ht (hG.levels i hi) hG.factor hb (by omega) (hG.mono i) (hG.two i) (T i) (fun c hc u => by have := (hin i hi c ((hmem c).mp hc) u).1; have h' := h₀.2; omega)
        (fun c hc u => by have := (hin i hi c ((hmem c).mp hc) u).2; have h' := h₀.2; omega) (fun c hc u => fun y hy => by
          have h₁ := hin i hi c ((hmem c).mp hc) u
          have h' := h₀.2
          have hy' := mem_Ico.mp hy
          exact hX (mem_Icc.mpr ⟨by omega,by omega⟩)) (fun c hc u v huv => by
          have := hsepc i hi c ((hmem c).mp hc) u v huv
          have h' := h₀.2
          omega) (detail t ρ K i) (fun c _ => hdet i hi c) (hg₀ i)
      exact ⟨W,F,fun _ => h⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose W F hW using hex
  let c₀ := slotCost C b l
  have hc₀ : 0 ≤ c₀ := by linarith [(slotCost_large (l:=l) hC hb).1]
  let V := volume a s R
  let Nc := cellNorm N b m P (ρ 0)
  have hNc : 0 ≤ Nc := ((hG.levels 0 (Nat.zero_le I) t).positive (l:=l) hR hb₀.le).2
  have hNi (i : ℕ) (hi : i ≤ I) : 0 ≤ cellNorm N b m P (ρ i) ∧ cellNorm N b m P (ρ i) ≤ Nc := by
    refine ⟨((hG.levels i hi t).positive (l:=l) hR hb₀.le).2,?_⟩
    have h₁ : (ρ i:ℝ) ≤ ρ 0 := by exact_mod_cast (hρ i hi).2
    simp only [Nc]
    unfold cellNorm slotNorm
    gcongr
  have hcard (i : ℕ) (hi : i ≤ I) : ((T i).card:ℝ) ≤ V := by
    refine le_trans ?_ (hT i hi).2
    have : (1:ℝ) ≤ (ρ i:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (hρ i hi).1)
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) this
  have hg₁ (i : ℕ) : g i ≤ 4*k := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hcell (i : ℕ) (hi : i ≤ I) : √((T i).card:ℝ)*cellSize C b l (ρ i) ≤ c₀^3*√V := by
    have h₁ : (0:ℝ) ≤ ρ i := Nat.cast_nonneg _
    have h₂ : √((T i).card:ℝ)*(ρ i*√(ρ i)) = √((T i).card*(ρ i:ℝ)^3) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _),show (ρ i:ℝ)^3 = ρ i^2*ρ i by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h₁]
    calc _ = c₀^3*(√((T i).card:ℝ)*(ρ i*√(ρ i))) := by unfold cellSize; ring
      _ ≤ _ := by rw [h₂]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hT i hi).2) (by positivity)
  let τ := 192*V*(4*k*Nc)*√(2*(C*Real.exp (-(κ*ρ I))))
  have hτ : 0 ≤ τ := by positivity
  have hres (i : ℕ) (hi : i ≤ I) : residue C κ N b (g i) m P (ρ i) (T i).card ≤ τ := by
    have h₁ : (ρ I:ℝ) ≤ ρ i := by exact_mod_cast hρI i hi
    obtain ⟨h₂,h₂'⟩ := hNi i hi
    have h₃ : √(2*(C*Real.exp (-(κ*ρ i)))) ≤ √(2*(C*Real.exp (-(κ*ρ I)))) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h₁ hκ.le))) (by linarith)) (by norm_num))
    have h₄ := hcard i hi
    have h₅ := hg₁ i
    have h₆ := hg₀ i
    unfold residue
    simp only [τ]
    gcongr
  have hgeo {v : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hv : ∀ i ≤ I, v i ≤ A*(1/2)^i+τ) : ∑ i ∈ range (I+1), v i ≤ 2*A+(I+1)*τ := by
    have h₁ : ∑ i ∈ range (I+1), (1/2:ℝ)^i ≤ 2 := by
      rw [geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
      have : (0:ℝ) ≤ (1/2)^(I+1) := by positivity
      linarith
    calc _ ≤ ∑ i ∈ range (I+1), (A*(1/2)^i+τ) := sum_le_sum fun i hi => hv i (Nat.lt_succ_iff.mp (mem_range.mp hi))
      _ = A*∑ i ∈ range (I+1), (1/2:ℝ)^i+(I+1)*τ := by rw [sum_add_distrib,mul_sum,sum_const,card_range,nsmul_eq_mul]; push_cast; rfl
      _ ≤ _ := by nlinarith
  have hhalf (i : ℕ) : (1/4:ℝ)^i ≤ (1/2)^i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
  have hϑ : 0 ≤ ϑ := le_trans (by positivity) hG.remainder
  have he : 0 ≤ e := by
    have h₁ := (hG.levels 0 (Nat.zero_le I) t).nonneg 1
    have h₂ := hG.first 0 (Nat.zero_le I)
    rw [pow_zero,one_mul] at h₂
    exact h₁.trans h₂
  have hB : 0 ≤ c₀^3*√V*k := by positivity
  have hcloud {i : ℕ} (hi : i ≤ I) : configurations (ρ i) (T i) ⊆ Around K ρ I := by
    rintro _ ⟨c,hc,rfl⟩
    have h := ((hT i hi).1 c).mp hc
    have h₁ : (ρ i:ℝ) ≤ ρ 0 := by exact_mod_cast (hρ i hi).2
    have h₂ : (ρ I:ℝ) ≤ ρ i := by exact_mod_cast hρI i hi
    refine ⟨⟨by positivity,by simp only; linarith⟩,fun u v huv => ?_,?_⟩
    · have h₃ : 8*(ρ 0:ℝ) ≤ |((ρ i*c u:ℤ):ℝ)-((ρ i*c v:ℤ):ℝ)| := by exact_mod_cast hsepc i hi c h u v huv
      simp only
      have : (0:ℝ) ≤ ρ i := Nat.cast_nonneg _
      linarith
    · obtain ⟨p,hp,hq⟩ := hsup i hi c h
      exact ⟨p,hp,fun s => by
        change |((ρ i*c s:ℤ):ℝ)-p s| ≤ ρ 0
        exact_mod_cast hq s⟩
  have hclouds {Z : ℕ → Obs d (n+1)} (hZ : ∀ i ≤ I, Cloud H β (configurations (ρ i) (T i)) ((T i).card*(g i*cellNorm N b m P (ρ i))) (Z i)) :
      ∃ M, Cloud H β (Around K ρ I) M (∑ i ∈ range (I+1), Z i) ∧ M ≤ (I+1)*(V*(4*k*Nc)) := by
    refine ⟨_,Cloud.sum _ fun i hi => (hZ i (Nat.lt_succ_iff.mp (mem_range.mp hi))).subset (hcloud (Nat.lt_succ_iff.mp (mem_range.mp hi))),?_⟩
    calc _ ≤ ∑ _i ∈ range (I+1), V*(4*k*Nc) := sum_le_sum fun i hi => by
            have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
            exact mul_le_mul (hcard i hi') (mul_le_mul (hg₁ i) (hNi i hi').2 (hNi i hi').1 (by positivity)) (mul_nonneg (hg₀ i) (hNi i hi').1) hV₀
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; rfl
  let Q := ∑ p ∈ Fintype.piFinset fun _ : Fin 3 => X, (K p-interpolate t (ρ I) K p)•triple fun s => f s (p s)
  have hdw := dev_sum hR.herm (β:=β) (range (I+1)) W
  have hdf := dev_sum hR.herm (β:=β) (range (I+1)) F
  refine ⟨∑ i ∈ range (I+1), W i,∑ i ∈ range (I+1), F i,Q,?_,⟨hclouds fun i hi => (hW i hi).2.1.1,hclouds fun i hi => (hW i hi).2.1.2⟩,?_,?_,?_⟩
  · have h₁ : ∀ p, ∑ i ∈ range (I+1), ∑ c ∈ T i, detail t ρ K i c*weights t (ρ i) c p = interpolate t (ρ I) K p := fun p => by
      have h₂ := expansion (t:=t) (K:=K) hr₀ hr₁ hr₂ T I (fun i hi c hc => ((hT i hi).1 c).mpr (by rwa [hdr i hi] at hc)) p
      rw [hr I le_rfl] at h₂
      rw [← h₂]
      refine sum_congr rfl fun i hi => sum_congr rfl fun c _ => ?_
      have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [hdr i hi',hr i hi']
    rw [map_sum,sum_congr rfl fun i hi => (hW i (Nat.lt_succ_iff.mp (mem_range.mp hi))).1,sum_add_distrib,sum_comm,add_sub_right_comm]
    congr 1
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_smul,h₁,← sub_smul,sub_sub_cancel]
  · refine hdw.trans ((hgeo (A:=1520*(c₀^3*√V*k)*(ρ 0*(Λ/m))) (by positivity) fun i hi => ?_).trans ?_)
    · refine (hW i hi).2.2.1.trans (add_le_add ?_ (hres i hi))
      have h₁ : (ρ i:ℝ) ≤ ρ 0 := by exact_mod_cast (hρ i hi).2
      calc _ = 380*(√((T i).card:ℝ)*cellSize C b l (ρ i))*(g i*(ρ i*(Λ/m))) := by ring
        _ ≤ 380*(c₀^3*√V)*(4*k*(1/2)^i*(ρ 0*(Λ/m))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hcell i hi) (by norm_num)) ?_ (mul_nonneg (hg₀ i) (by positivity)) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hhalf i) (by positivity)) (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    · unfold rest
      have h₁ : 0 ≤ c₀^3*√V*k*(ρ 0*(Λ/m)) := by positivity
      change _ ≤ 6080*c₀^3*√V*k*(ρ 0*(Λ/m))+(I+1)*τ
      linarith
  · refine hdf.trans ((hgeo (A:=3040*(c₀^3*√V*k)*(e+ϑ)) (by positivity) fun i hi => ?_).trans ?_)
    · refine (hW i hi).2.2.2.trans (add_le_add ?_ (hres i hi))
      have h₁ : 4*ε i 1+(2*(Λ/m))^P ≤ 4*2^i*(e+ϑ) := by
        have h₂ := hG.first i hi
        have h₃ := hG.remainder
        have h₄ : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
        nlinarith
      have h₀ := (hG.levels i hi t).nonneg 1
      have h₂ : (1/4:ℝ)^i*2^i = (1/2)^i := by rw [← mul_pow]; norm_num
      calc _ = 190*(√((T i).card:ℝ)*cellSize C b l (ρ i))*(g i*(4*ε i 1+(2*(Λ/m))^P)) := by ring
        _ ≤ 190*(c₀^3*√V)*(g i*(4*2^i*(e+ϑ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hcell i hi) (by norm_num)) (mul_le_mul_of_nonneg_left h₁ (hg₀ i)) (mul_nonneg (hg₀ i) (by positivity)) (by positivity)
        _ = 3040*(c₀^3*√V*k)*(e+ϑ)*((1/4)^i*2^i) := by simp only [g]; ring
        _ = _ := by rw [h₂]
    · unfold rest
      have h₁ : 0 ≤ c₀^3*√V*k*(e+ϑ) := by positivity
      change _ ≤ 6080*c₀^3*√V*k*(e+ϑ)+(I+1)*τ
      linarith
  · have hρ₁ := (hρ I le_rfl).2
    let D (p : Fin 3 → ℤ) := K p-interpolate t (ρ I) K p
    have hD₁ (p : Fin 3 → ℤ) (h : D p ≠ 0) : ∃ p', K p' ≠ 0 ∧ ∀ s, |p s-p' s| ≤ ρ 0 := by
      by_cases h₀ : K p = 0
      · obtain ⟨c,hc,hK'⟩ := interpolate_support fun hc => h (by simp only [D]; rw [h₀,hc,sub_zero])
        refine ⟨_,hK',fun s => ?_⟩
        rw [abs_sub_comm]
        exact (corners_close (hρ I le_rfl).1 hc s).trans (by exact_mod_cast hρ₁)
      · exact ⟨p,h₀,fun s => by simp⟩
    obtain ⟨T',h₁,h₂⟩ := region_card (ρ:=1) (a:=a+2*ρ 0) (e:=s+2*ρ 0) (R:=R+2*ρ 0) one_pos (by omega) (by omega) (by omega) (x₀-ρ 0)
    have hcT := hcount h₂
    rw [Nat.cast_one,one_pow,mul_one] at hcT
    let E : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ := ⟨fun p => (p 0,p 1,p 2),fun q => ![q.1,q.2.1,q.2.2],fun p => by ext i; fin_cases i <;> rfl,fun q => rfl⟩
    let S := ((Fintype.piFinset fun _ : Fin 3 => X).filter fun p => D p ≠ 0).map E.toEmbedding
    have hS : (S.card:ℝ) ≤ V := by
      refine le_trans ?_ hcT
      rw [card_map]
      refine Nat.cast_le.mpr (card_le_card fun p hp => h₁ p ?_)
      obtain ⟨p',hp',hc⟩ := hD₁ p (mem_filter.mp hp).2
      have := (hK.region p' hp').move hc
      simpa using this
    have hQ : Q = ∑ p ∈ S, D (E.symm p)•(f 0 p.1*f 1 p.2.1*f 2 p.2.2) := by
      rw [sum_map]
      simp only [Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
      rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      split
      · rfl
      · rename_i h
        change D p•_ = 0
        rw [not_not.mp h,zero_smul]
    have hwide : 2*(l:ℝ) ≤ ρ I := by exact_mod_cast hG.wide
    have hρ₂ : (ρ I:ℝ) ≤ ρ 0 := by exact_mod_cast hρ₁
    have hρ₃ : (0:ℝ) < ρ 0 := by exact_mod_cast hρ₀
    have hl₀ : (0:ℝ) ≤ l := Nat.cast_nonneg l
    have ht' := hR.triple (ht.field 0) (ht.field 1) (ht.field 2) hb₀ (S:=8*ρ 0) (by linarith) S (fun p => D (E.symm p)) (fun p _ hne => by
      obtain ⟨p',hp',hc⟩ := hD₁ _ hne
      have hsep (u v : Fin 3) (huv : u ≠ v) : 8*(ρ 0:ℝ) ≤ |(((E.symm p) u-(E.symm p) v:ℤ):ℝ)| := by
        have h₁ := hK.separate p' hp' u v huv
        have h₂ := hc u
        have h₃ := hc v
        generalize (E.symm p) u = y at h₂ ⊢
        generalize (E.symm p) v = z at h₃ ⊢
        have h₄ : |p' u-p' v| ≤ |p' u-y|+|y-z|+|z-p' v| := by
          calc _ = |(p' u-y)+(y-z)+(z-p' v)| := by congr 1; ring
            _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        rw [abs_sub_comm (p' u) y] at h₄
        have h₅ : 10*(ρ 0:ℤ) ≤ q := by exact_mod_cast hq
        have : 8*(ρ 0:ℤ) ≤ |y-z| := by linarith
        exact_mod_cast this
      exact ⟨hsep 0 1 (by decide),hsep 0 2 (by decide),hsep 1 2 (by decide)⟩) (by
      refine le_trans (mul_le_mul hS (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hκ.le))) (Real.exp_pos _).le hV₀) hsmall
      linarith)
    change deviation H β Q ≤ _
    rw [hQ]
    refine ht'.trans ?_
    have hD₂ (p : Fin 3 → ℤ) : ‖D p‖ ≤ 3*ρ I*ν := interpolate_close (hρ I le_rfl).1 hν₀ hK.slope p
    have h₃ : 0 ≤ 3*(ρ I:ℝ)*ν := by positivity
    have h₄ : √(∑ p ∈ S, ‖D (E.symm p)‖^2) ≤ √V*(3*ρ I*ν) := by
      rw [← Real.sqrt_sq h₃,← Real.sqrt_mul hV₀]
      refine Real.sqrt_le_sqrt ((sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hD₂ _) 2).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hS (sq_nonneg _)
    calc _ ≤ 2*C*(l+1)^3*b^3*(√V*(3*ρ I*ν)) := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ = _ := by ring

end Kpz.ThermalOrder
