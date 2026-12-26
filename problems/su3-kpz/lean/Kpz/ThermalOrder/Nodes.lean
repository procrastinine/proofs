import Kpz.ThermalOrder.Grid
import Kpz.ThermalOrder.Hats

/-!
# Products of a current and two charges on one grid

A combination of products of one block of a current and two hat functions of charges, at separated points of a grid, is a time derivative up to an error. The error is small because the current on shorter
blocks has approximate primitives.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d (n+1)} {β C κ Λ N b g : ℝ} {f j : Fin 3 → ℤ → Obs d (n+1)} {ε : ℕ → ℝ} {l m P ρ : ℕ} {lo hi : ℤ} {t : Fin 3} {X : Finset ℤ}

/-- Three families of local operators. The family `t` consists of currents and the others consist of charges. -/
structure Trio (H₀ H : Obs d (n+1)) (β : ℝ) (l : ℕ) (b : ℝ) (t : Fin 3) (f j : Fin 3 → ℤ → Obs d (n+1)) : Prop where
  field : ∀ s, Field H β l b (f s)
  current : ∀ s, Field H β l b (j s)
  same : f t = j t
  flow : ∀ s, s ≠ t → ∀ x, dot H₀ (f s x) = j s (x-1)-j s x

/-- A sum with the weights of one grid point. -/
def patch (f : ℤ → Obs d (n+1)) (u : Bool) (ρ : ℕ) (X : Finset ℤ) (a : ℤ) : Obs d (n+1) := ∑ x ∈ X, (node u ρ a x:ℂ)•f x

omit [NeZero d] in
theorem patch_block (f : ℤ → Obs d (n+1)) (hρ : 0 < ρ) {a : ℤ} (hX : Ico (ρ*a) (ρ*a+ρ) ⊆ X) : patch f true ρ X a = ∑ y ∈ Ico (ρ*a) (ρ*a+ρ), f y := by
  have h (x : ℤ) : a = x/ρ ↔ x ∈ Ico (ρ*a) (ρ*a+ρ) := by
    rw [eq_comm,Int.ediv_eq_iff_of_pos (by omega),mem_Ico,mul_comm a]
  rw [patch,← sum_subset hX fun x _ hx => by rw [node,part,ite_eq_left rfl,ite_eq_right (mt (h x).mp hx)]; simp]
  exact sum_congr rfl fun x hx => by rw [node,part,ite_eq_left rfl,ite_eq_left ((h x).mpr hx)]; simp

omit [NeZero d] in
theorem patch_hat (f : ℤ → Obs d (n+1)) (hρ : 0 < ρ) {a : ℤ} (hX : Ico (ρ*a-ρ) (ρ*a+ρ) ⊆ X) : patch f false ρ X a = hat f ρ (ρ*a) := by
  rw [patch,hat,← sum_subset hX fun x _ hx => ?_]
  · refine sum_congr rfl fun x hx => ?_
    have hx' := mem_Ico.mp hx
    congr 1
    have hr : |x-ρ*a| ≤ ρ := abs_le.mpr ⟨by omega,by omega⟩
    rw [hat_value hr hρ]
    by_cases h : ρ*a ≤ x
    · have := node_at (u:=false) hρ a (x-ρ*a) (by omega) (.inl (by omega)) a
      rw [add_sub_cancel] at this
      have h₁ : ¬a = a+1 := by omega
      rw [this,abs_of_nonneg (by omega)]
      simp [h₁]
    · have := node_at (u:=false) hρ (a-1) (x-ρ*a+ρ) (by omega) (.inl (by omega)) a
      rw [show (ρ:ℤ)*(a-1)+(x-ρ*a+ρ) = x by ring] at this
      have hρ' : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      rw [this,abs_of_neg (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
      push_cast
      simp only [zero_add]
      field_simp
      ring
  · have : node false ρ a x = 0 := by
      by_contra h
      have h₁ := node_mem h
      have h₂ := Int.emod_nonneg x (by omega : (ρ:ℤ) ≠ 0)
      have h₃ := Int.emod_lt_of_pos x (by omega : 0 < (ρ:ℤ))
      have h₄ := Int.emod_add_mul_ediv x ρ
      simp only [ends,mem_insert,mem_singleton] at h₁
      refine hx (mem_Ico.mpr ?_)
      rcases h₁ with rfl | rfl
      · constructor <;> linarith
      · rw [mul_add]
        constructor <;> linarith
    rw [this,Complex.ofReal_zero,zero_smul]

omit [NeZero d] in
/-- A sum over all triples of positions with the weights of the grid. -/
theorem triple_patch (f : Fin 3 → ℤ → Obs d (n+1)) (t : Fin 3) (ρ : ℕ) (X : Finset ℤ) (b : Fin 3 → ℤ) :
    triple (fun s => patch (f s) (decide (s = t)) ρ X (b s)) = ∑ p ∈ Fintype.piFinset fun _ : Fin 3 => X, weights t ρ b p•triple fun s => f s (p s) := by
  let F := MultilinearMap.mkPiAlgebraFin ℂ 3 (Obs d (n+1))
  have hF (v : Fin 3 → Obs d (n+1)) : triple v = F v := by
    simp [F,triple,MultilinearMap.mkPiAlgebraFin_apply,List.ofFn_succ,Matrix.mul_assoc]
  rw [hF]
  unfold patch
  rw [F.map_sum_finset]
  refine sum_congr rfl fun p _ => ?_
  rw [F.map_smul_univ,hF]
  rfl

/-- The size of the primitives in one cell. -/
def cellSize (C b : ℝ) (l ρ : ℕ) : ℝ := slotCost C b l^3*(ρ*√ρ)

/-- A bound for the operator norms in one cell. -/
def cellNorm (N b : ℝ) (m P ρ : ℕ) : ℝ := 4*3^P*slotNorm N b m P ρ^3

theorem Levels.positive (hR : Rates H β C κ) {j : ℤ → Obs d (n+1)} (h : Levels H₀ H β C κ j Λ ε N m P ρ lo hi) (hb : 0 ≤ b) : 0 ≤ cellSize C b l ρ ∧ 0 ≤ cellNorm N b m P ρ := by
  have := hR.one_le
  have := h.norm
  unfold cellSize cellNorm slotCost slotNorm
  constructor <;> positivity

/-- One cell. -/
theorem node_cell (hR : Rates H β C κ) (ht : Trio H₀ H β l b t f j) (hL : ∀ s, Levels H₀ H β C κ (j s) Λ ε N m P ρ lo hi) (hm : 6*Λ ≤ m) (hb : 1 ≤ b) (hl : l ≤ ρ) (hmono : ∀ i k, i ≤ k → ε i ≤ ε k) (htwo : ∀ k, ε (k+1) ≤ 2*ε k)
    (a : Fin 3 → ℤ) (hlo : ∀ s, lo+ρ ≤ ρ*a s) (hhi : ∀ s, ρ*a s+ρ ≤ hi) (hX : ∀ s, Ico (ρ*a s-ρ) (ρ*a s+ρ) ⊆ X) :
    ∃ W F : Obs d (n+1), dot H₀ W = triple (fun s => patch (f s) (decide (s = t)) ρ X (a s))+F ∧ Cell H β (2*ρ) (fun s => ((ρ*a s:ℤ):ℝ)) (2*cellSize C b l ρ*(ρ*(Λ/m))) (cellNorm N b m P ρ) W ∧
      Cell H β (2*ρ) (fun s => ((ρ*a s:ℤ):ℝ)) (cellSize C b l ρ*(4*ε 1+(2*(Λ/m))^P)) (cellNorm N b m P ρ) F := by
  have hC := hR.one_le
  have h₀ := hL t
  have hΛ := h₀.one_le
  have hρ : (0:ℝ) < ρ := by exact_mod_cast h₀.width
  have hm₀ : (0:ℝ) < m := by linarith
  have hm₂ : (1:ℝ) ≤ m := by linarith
  let c := slotCost C b l
  have hc : 0 ≤ c := by linarith [(slotCost_large (l:=l) hC hb).1]
  let v : Fin 3 → ℝ := fun s => if s = t then c*√ρ else c*√ρ/ρ
  have hv (s : Fin 3) : 0 ≤ v s := by
    simp only [v]
    split <;> positivity
  have hex (s : Fin 3) : ∃ (S : Obs d (n+1)) (V E : ℕ → Obs d (n+1)), Slot H₀ H β (2*ρ) ((ρ*a s:ℤ):ℝ) (v s) ρ (lam Λ m) ε (slotNorm N b m P ρ) P S V E ∧ (if s = t then S else V 0) = patch (f s) (decide (s = t)) ρ X (a s) := by
    by_cases hs : s = t
    · have hX' : Ico (ρ*a s) (ρ*a s+ρ) ⊆ X := (Ico_subset_Ico (by omega) le_rfl).trans (hX s)
      obtain ⟨V,E,h⟩ := (hL s).block hR (by linarith) hb (ht.current s) hl (ρ*a s) (by linarith [hlo s]) (hhi s)
      refine ⟨_,V,E,by simpa only [v,ite_eq_left hs] using h,?_⟩
      rw [ite_eq_left hs,decide_eq_true hs,patch_block _ h₀.width hX',hs,ht.same]
    · obtain ⟨S,V,E,h,hV⟩ := (hL s).hat hR (by linarith) hb (ht.current s) (ht.field s) (ht.flow s hs) hl (ρ*a s) (by linarith [hlo s]) (hhi s)
      refine ⟨S,V,E,by simpa only [v,ite_eq_right hs] using h,?_⟩
      rw [ite_eq_right hs,decide_eq_false hs,patch_hat _ h₀.width (hX s),hV]
  choose S V E hS hp using hex
  have hlam (q : ℕ) : 0 ≤ lam Λ m q := by
    unfold lam
    split <;> positivity
  have hstep (i k : ℕ) (hik : i < k) : lam Λ m k ≤ Λ/m*lam Λ m i := by
    rw [lam,ite_eq_right (by omega)]
    have h₁ : (m:ℝ)^(i+1) ≤ (m:ℝ)^k := pow_le_pow_right₀ hm₂ hik
    have h₂ : Λ/(m:ℝ)^k ≤ Λ/(m:ℝ)^(i+1) := div_le_div_of_nonneg_left (by linarith) (by positivity) h₁
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [lam,ite_eq_left rfl,mul_one]
      simpa using h₂
    · rw [lam,ite_eq_right (by omega)]
      refine h₂.trans ?_
      calc _ = Λ/m*(1/(m:ℝ)^i) := by rw [pow_succ]; field_simp
        _ ≤ _ := by gcongr
  obtain ⟨W,F,h₁,h₂,h₃⟩ := slots hS hρ.le hv hlam (μ:=Λ/m) (by positivity) (by rw [div_le_div_iff₀ hm₀ (by norm_num)]; linarith) hstep h₀.nonneg hmono htwo t (by rw [lam,ite_eq_left rfl])
  have hprod : v 0*v 1*v 2*(ρ:ℝ)^2 = cellSize C b l ρ := by
    obtain ⟨u,w,hu,hw,huw,he⟩ := others t
    rw [prod_others v he hu hw huw]
    simp only [v,ite_eq_right hu,ite_eq_right hw,ite_true,cellSize]
    have := Real.sq_sqrt hρ.le
    calc _ = c^3*(√ρ^2*√ρ) := by field_simp
      _ = _ := by rw [this]
  refine ⟨W,F,?_,h₂.mono (le_of_eq ?_) (le_of_eq rfl),h₃.mono (le_of_eq (by rw [hprod])) (le_of_eq rfl)⟩
  · rw [h₁,state]
    congr 2
    funext s
    rw [← hp s]
    by_cases hs : s = t
    · subst hs
      rw [Function.update_self,ite_eq_left rfl]
    · rw [Function.update_of_ne hs,ite_eq_right hs]
  · rw [lam,ite_eq_right one_ne_zero,pow_one,← hprod]
    ring

/-- The configurations of a set of grid points. -/
def configurations (ρ : ℕ) (T : Finset (Fin 3 → ℤ)) : Set (ℝ × (Fin 3 → ℝ)) := {q | ∃ a ∈ T, q = (2*(ρ:ℝ),fun s => ((ρ*a s:ℤ):ℝ))}

/-- The number of triples linked to a given triple. -/
theorem linked_card (hρ : 0 < ρ) (T : Finset (Fin 3 → ℤ)) (a : Fin 3 → ℤ) :
    ∃ s : Finset (Fin 3 → ℤ), (s.card:ℝ) ≤ 190^2 ∧ ∀ c ∈ T, Linked (6*(ρ:ℝ)) (fun s => ((ρ*a s:ℤ):ℝ)) (fun s => ((ρ*c s:ℤ):ℝ)) → c ∈ s := by
  let Z := univ.biUnion fun s : Fin 3 => Icc (a s-5) (a s+5)
  have hZ : Z.card ≤ 33 := by
    refine card_biUnion_le.trans ((sum_le_sum fun s _ => (show (Icc (a s-5) (a s+5)).card ≤ 11 by rw [Int.card_Icc]; omega)).trans ?_)
    simp
  refine ⟨Fintype.piFinset fun _ => Z,?_,fun c _ hc => ?_⟩
  · rw [Fintype.card_piFinset]
    simp only [prod_const,card_univ,Fintype.card_fin]
    push_cast
    calc _ ≤ (33:ℝ)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hZ) 3
      _ ≤ _ := by norm_num
  · refine Fintype.mem_piFinset.mpr fun u => ?_
    obtain ⟨s,hs⟩ := hc.2 u
    refine mem_biUnion.mpr ⟨s,mem_univ s,mem_Icc.mpr ?_⟩
    have h₁ : |(ρ:ℤ)*a s-ρ*c u| < 6*ρ := by
      change |((ρ*a s:ℤ):ℝ)-((ρ*c u:ℤ):ℝ)| < 6*(ρ:ℝ) at hs
      exact_mod_cast hs
    rw [← mul_sub,abs_mul,Nat.abs_cast,mul_comm (6:ℤ)] at h₁
    have h₂ := abs_lt.mp (lt_of_mul_lt_mul_left h₁ (by omega))
    omega

/-- The exponentially small part of the estimate. -/
def residue (C κ N b g : ℝ) (m P ρ Y : ℕ) : ℝ := 192*Y*(g*cellNorm N b m P ρ)*√(2*(C*Real.exp (-(κ*ρ))))

/-- The mean square of a sum over cells. -/
theorem cells_size (hR : Rates H β C κ) (hρ : 0 < ρ) {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (T : Finset (Fin 3 → ℤ)) (Z : (Fin 3 → ℤ) → Obs d (n+1)) (hZ : ∀ a ∈ T, Cell H β (2*ρ) (fun s => ((ρ*a s:ℤ):ℝ)) A M (Z a))
    (hs : ∀ a ∈ T, ∀ u v, u ≠ v → 6*(ρ:ℤ) ≤ |ρ*a u-ρ*a v|) : deviation H β (∑ a ∈ T, Z a) ≤ 190*√T.card*A+192*T.card*M*√(2*(C*Real.exp (-(κ*ρ)))) := by
  have hC := hR.one_le
  have hρ' : (0:ℝ) < ρ := by exact_mod_cast hρ
  let η := √(2*(C*Real.exp (-(κ*ρ))))
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hη₂ : η^2 = 2*(C*Real.exp (-(κ*ρ))) := Real.sq_sqrt (by positivity)
  have k := family_size (T:=6*(ρ:ℝ)) (J:=190^2) hR hρ' (by positivity) T (p:=fun a s => ((ρ*a s:ℤ):ℝ)) hZ (by linarith) (fun a ha u v huv => by exact_mod_cast hs a ha u v huv) fun a _ => linked_card hρ T a
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at k
  change _ ≤ 190^2*((T.card:ℝ)*(A+η*M)^2)+4*C*Real.exp (-(κ*ρ))*((T.card:ℝ)*M)^2 at k
  have hY : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
  have hY₁ : √(T.card:ℝ) ≤ T.card := by
    rw [Real.sqrt_le_left hY]
    rcases Nat.eq_zero_or_pos T.card with h | h
    · rw [h]; norm_num
    · have : (1:ℝ) ≤ T.card := by exact_mod_cast h
      nlinarith
  have hq := Real.sq_sqrt hY
  have hq₀ := Real.sqrt_nonneg (T.card:ℝ)
  refine le_of_sq_le_sq (k.trans ?_) (by positivity)
  have e₁ : 190^2*((T.card:ℝ)*(A+η*M)^2)+4*C*Real.exp (-(κ*ρ))*((T.card:ℝ)*M)^2 ≤ (190*√T.card*(A+η*M)+2*(η*(T.card*M)))^2 := by
    have : 4*C*Real.exp (-(κ*ρ)) = 2*η^2 := by rw [hη₂]; ring
    rw [this]
    have h₁ : 0 ≤ 190*√(T.card:ℝ)*(A+η*M)*(2*(η*(T.card*M))) := by positivity
    have h₂ : 0 ≤ (η*(T.card*M))^2 := sq_nonneg _
    calc _ = (190*(A+η*M))^2*√(T.card:ℝ)^2+2*(η*(T.card*M))^2 := by rw [hq]; ring
      _ ≤ _ := by nlinarith
  refine e₁.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have h₃ : √(T.card:ℝ)*(η*M) ≤ T.card*(η*M) := mul_le_mul_of_nonneg_right hY₁ (by positivity)
  change _ ≤ 190*√(T.card:ℝ)*A+192*T.card*M*η
  linarith

/-- **A combination of cells of one grid.** -/
theorem grid_sum (hR : Rates H β C κ) (ht : Trio H₀ H β l b t f j) (hL : ∀ s, Levels H₀ H β C κ (j s) Λ ε N m P ρ lo hi) (hm : 6*Λ ≤ m) (hb : 1 ≤ b) (hl : l ≤ ρ) (hmono : ∀ i k, i ≤ k → ε i ≤ ε k) (htwo : ∀ k, ε (k+1) ≤ 2*ε k)
    (T : Finset (Fin 3 → ℤ)) (hlo : ∀ a ∈ T, ∀ s, lo+ρ ≤ ρ*a s) (hhi : ∀ a ∈ T, ∀ s, ρ*a s+ρ ≤ hi) (hX : ∀ a ∈ T, ∀ s, Ico (ρ*a s-ρ) (ρ*a s+ρ) ⊆ X) (hs : ∀ a ∈ T, ∀ u v, u ≠ v → 6*(ρ:ℤ) ≤ |ρ*a u-ρ*a v|)
    (G : (Fin 3 → ℤ) → ℂ) (hG : ∀ a ∈ T, ‖G a‖ ≤ g) (hg : 0 ≤ g) :
    ∃ W F : Obs d (n+1), dot H₀ W = ∑ p ∈ Fintype.piFinset fun _ : Fin 3 => X, (∑ a ∈ T, G a*weights t ρ a p)•triple (fun s => f s (p s))+F ∧
      (Cloud H β (configurations ρ T) (T.card*(g*cellNorm N b m P ρ)) W ∧ Cloud H β (configurations ρ T) (T.card*(g*cellNorm N b m P ρ)) F) ∧
      deviation H β W ≤ 380*√T.card*(g*cellSize C b l ρ)*(ρ*(Λ/m))+residue C κ N b g m P ρ T.card ∧
      deviation H β F ≤ 190*√T.card*(g*cellSize C b l ρ)*(4*ε 1+(2*(Λ/m))^P)+residue C κ N b g m P ρ T.card := by
  classical
  have hρ := (hL t).width
  have hΛ := (hL t).one_le
  have hε := (hL t).nonneg 1
  obtain ⟨hs₀,hn₀⟩ := (hL t).positive (l:=l) hR (b:=b) (by linarith)
  have hex (a : Fin 3 → ℤ) : ∃ W F : Obs d (n+1), a ∈ T → dot H₀ W = triple (fun s => patch (f s) (decide (s = t)) ρ X (a s))+F ∧ Cell H β (2*ρ) (fun s => ((ρ*a s:ℤ):ℝ)) (2*cellSize C b l ρ*(ρ*(Λ/m))) (cellNorm N b m P ρ) W ∧
      Cell H β (2*ρ) (fun s => ((ρ*a s:ℤ):ℝ)) (cellSize C b l ρ*(4*ε 1+(2*(Λ/m))^P)) (cellNorm N b m P ρ) F := by
    by_cases ha : a ∈ T
    · obtain ⟨W,F,h⟩ := node_cell hR ht hL hm hb hl hmono htwo a (hlo a ha) (hhi a ha) (hX a ha)
      exact ⟨W,F,fun _ => h⟩
    · exact ⟨0,0,fun h => (ha h).elim⟩
  choose W F hW using hex
  have hm₀ : (0:ℝ) < m := by linarith
  have cells {Z : (Fin 3 → ℤ) → Obs d (n+1)} {A : ℝ} (hA : 0 ≤ A) (hZ : ∀ a ∈ T, Cell H β (2*ρ) (fun s => ((ρ*a s:ℤ):ℝ)) A (cellNorm N b m P ρ) (Z a)) (a : Fin 3 → ℤ) (ha : a ∈ T) :
      Cell H β (2*ρ) (fun s => ((ρ*a s:ℤ):ℝ)) (g*A) (g*cellNorm N b m P ρ) (G a•Z a) :=
    ((hZ a ha).smul (G a)).mono (mul_le_mul_of_nonneg_right (hG a ha) hA) (mul_le_mul_of_nonneg_right (hG a ha) hn₀)
  have cloud {Z : (Fin 3 → ℤ) → Obs d (n+1)} {A : ℝ} (hA : 0 ≤ A) (hZ : ∀ a ∈ T, Cell H β (2*ρ) (fun s => ((ρ*a s:ℤ):ℝ)) A (cellNorm N b m P ρ) (Z a)) : Cloud H β (configurations ρ T) (T.card*(g*cellNorm N b m P ρ)) (∑ a ∈ T, G a•Z a) := by
    have := Cloud.sum T (S:=configurations ρ T) (N:=fun _ => g*cellNorm N b m P ρ) (X:=fun a => G a•Z a) (H:=H) (β:=β) fun a ha => .cell ⟨a,ha,rfl⟩ (cells hA hZ a ha)
    rwa [sum_const,nsmul_eq_mul] at this
  have hA₁ : 0 ≤ 2*cellSize C b l ρ*(ρ*(Λ/m)) := by positivity
  have hA₂ : 0 ≤ cellSize C b l ρ*(4*ε 1+(2*(Λ/m))^P) := by positivity
  have c₁ := fun a ha => (hW a ha).2.1
  have c₂ := fun a ha => (hW a ha).2.2
  refine ⟨∑ a ∈ T, G a•W a,∑ a ∈ T, G a•F a,?_,⟨cloud hA₁ c₁,cloud hA₂ c₂⟩,?_,?_⟩
  · simp only [sum_smul,map_sum,map_smul]
    rw [sum_comm,← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [(hW a ha).1,smul_add,triple_patch,smul_sum]
    simp only [smul_smul]
  · refine (cells_size hR hρ (by positivity) (by positivity) T _ (cells hA₁ c₁) hs).trans (le_of_eq ?_)
    unfold residue
    ring
  · refine (cells_size hR hρ (by positivity) (by positivity) T _ (cells hA₂ c₂) hs).trans (le_of_eq ?_)
    unfold residue
    ring

end Kpz.ThermalOrder
