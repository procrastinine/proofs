import Kpz.ThermalOrder.Clouds
import Kpz.ThermalOrder.Scale

/-!
# A current times two charges at separated points

Three operators act near separated points. Each of them has approximate primitives at several scales: the time derivative of a primitive is a fixed source plus an error. The product of one source with two
primitives is itself a time derivative up to a small error. To see this, replace the source by a primitive at a smaller scale. The product rule then gives products in which the source is at another point and the
coefficient is smaller, and the step can be repeated.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d n} {β r τ μ N : ℝ} {P : ℕ}

/-- An operator near a point with approximate primitives at the levels `0, …, P`. -/
structure Slot (H₀ H : Obs d n) (β r x s τ : ℝ) (lam ε : ℕ → ℝ) (N : ℝ) (P : ℕ) (S : Obs d n) (V E : ℕ → Obs d n) : Prop where
  flow : ∀ q ≤ P, dot H₀ (V q) = S+E q
  near : Near r x S ∧ ∀ q ≤ P, Near r x (V q) ∧ Near r x (E q)
  mean : gibbs H β S = 0 ∧ ∀ q ≤ P, gibbs H β (V q) = 0 ∧ gibbs H β (E q) = 0
  size : deviation H β S ≤ s ∧ ∀ q ≤ P, deviation H β (V q) ≤ s*(τ*lam q) ∧ deviation H β (E q) ≤ s*ε q
  norm : ‖S‖ ≤ N ∧ ∀ q ≤ P, ‖V q‖ ≤ N ∧ ‖E q‖ ≤ N

/-- The ordered product of three factors. -/
def triple (f : Fin 3 → Obs d n) : Obs d n := f 0*f 1*f 2

theorem dot_triple (f : Fin 3 → Obs d n) : dot H (triple f) = ∑ t, triple (Function.update f t (dot H (f t))) := by
  rw [Fin.sum_univ_three]
  simp only [triple,Function.update]
  simp only [Fin.isValue,eq_rec_constant,dite_eq_ite,Fin.reduceEq,↓reduceIte]
  rw [dot_mul,dot_mul,Matrix.add_mul]

omit [NeZero d] in
theorem triple_add (f : Fin 3 → Obs d n) (t : Fin 3) (A B : Obs d n) : triple (Function.update f t (A+B)) = triple (Function.update f t A)+triple (Function.update f t B) := by
  fin_cases t <;> simp [triple,Function.update,Matrix.add_mul,Matrix.mul_add]

/-- Two other indices. -/
theorem others (t : Fin 3) : ∃ u v : Fin 3, u ≠ t ∧ v ≠ t ∧ u ≠ v ∧ (univ : Finset (Fin 3)) = {t,u,v} := by
  revert t
  decide

variable {p s : Fin 3 → ℝ} {lam ε : ℕ → ℝ} {S : Fin 3 → Obs d n} {V E : Fin 3 → ℕ → Obs d n}

/-- A source at one point and primitives at the others. -/
def state (S : Fin 3 → Obs d n) (V : Fin 3 → ℕ → Obs d n) (t : Fin 3) (q : Fin 3 → ℕ) : Obs d n := triple (Function.update (fun u => V u (q u)) t (S t))

/-- The product of an error and two primitives. -/
def mistake (V E : Fin 3 → ℕ → Obs d n) (t : Fin 3) (q : Fin 3 → ℕ) : Obs d n := triple (Function.update (fun u => V u (q u)) t (E t (q t)))

omit [NeZero d] in
theorem state_update (t : Fin 3) (q : Fin 3 → ℕ) (k : ℕ) : state S V t (Function.update q t k) = state S V t q := by
  unfold state
  congr 1
  funext u
  by_cases h : u = t
  · subst h
    simp
  · simp [Function.update_of_ne h]

theorem prod_others (a : Fin 3 → ℝ) {t u v : Fin 3} (h : (univ : Finset (Fin 3)) = {t,u,v}) (h₁ : u ≠ t) (h₂ : v ≠ t) (h₃ : u ≠ v) : a 0*a 1*a 2 = a t*(a u*a v) := by
  have e : ∏ s, a s = a t*(a u*a v) := by rw [h,prod_insert (by simp [h₁.symm,h₂.symm]),prod_insert (by simp [h₃]),prod_singleton]
  rwa [Fin.prod_univ_three] at e

section
variable (h : ∀ t, Slot H₀ H β r (p t) (s t) τ lam ε N P (S t) (V t) (E t)) (hτ : 0 ≤ τ) (hs : ∀ t, 0 ≤ s t) (hl : ∀ q, 0 ≤ lam q) (hμ₀ : 0 ≤ μ) (hμ : μ ≤ 1/6) (hstep : ∀ j k, j < k → lam k ≤ μ*lam j)
  (hε : ∀ q, 0 ≤ ε q) (hmono : ∀ j k, j ≤ k → ε j ≤ ε k) (htwo : ∀ k, ε (k+1) ≤ 2*ε k)
include h

theorem slot_flow {q : Fin 3 → ℕ} (hq : ∀ u, q u ≤ P) : dot H₀ (triple fun u => V u (q u)) = ∑ t, (state S V t q+mistake V E t q) := by
  rw [dot_triple]
  refine sum_congr rfl fun t _ => ?_
  rw [(h t).flow _ (hq t),triple_add]
  rfl

theorem state_cell {q : Fin 3 → ℕ} (t : Fin 3) (hq : ∀ u, u ≠ t → q u ≤ P) {u v : Fin 3} (hu : u ≠ t) (hv : v ≠ t) (huv : u ≠ v) (he : (univ : Finset (Fin 3)) = {t,u,v}) :
    Cell H β r p (s 0*s 1*s 2*τ^2*(lam (q u)*lam (q v))) (N^3) (state S V t q) := by
  let f := Function.update (fun u => V u (q u)) t (S t)
  let a := Function.update (fun u => s u*(τ*lam (q u))) t (s t)
  have hf (w : Fin 3) : Near r (p w) (f w) ∧ gibbs H β (f w) = 0 ∧ deviation H β (f w) ≤ a w ∧ ‖f w‖ ≤ N := by
    by_cases hw : w = t
    · subst hw
      simp only [f,a,Function.update_self]
      exact ⟨(h w).near.1,(h w).mean.1,(h w).size.1,(h w).norm.1⟩
    · simp only [f,a,Function.update_of_ne hw]
      have := hq w hw
      exact ⟨((h w).near.2 _ this).1,((h w).mean.2 _ this).1,((h w).size.2 _ this).1,((h w).norm.2 _ this).1⟩
  refine (Cell.prod (fun w => (hf w).1) (fun w => (hf w).2.1) (fun w => (hf w).2.2.1) (N:=fun _ => N) fun w => (hf w).2.2.2).mono (le_of_eq ?_) (le_of_eq (by ring))
  rw [prod_others a he hu hv huv,prod_others s he hu hv huv]
  simp only [a,Function.update_self,Function.update_of_ne hu,Function.update_of_ne hv]
  ring

theorem mistake_cell {q : Fin 3 → ℕ} (hq : ∀ u, q u ≤ P) {t u v : Fin 3} (hu : u ≠ t) (hv : v ≠ t) (huv : u ≠ v) (he : (univ : Finset (Fin 3)) = {t,u,v}) :
    Cell H β r p (s 0*s 1*s 2*τ^2*(ε (q t)*(lam (q u)*lam (q v)))) (N^3) (mistake V E t q) := by
  let f := Function.update (fun u => V u (q u)) t (E t (q t))
  let a := Function.update (fun u => s u*(τ*lam (q u))) t (s t*ε (q t))
  have hf (w : Fin 3) : Near r (p w) (f w) ∧ gibbs H β (f w) = 0 ∧ deviation H β (f w) ≤ a w ∧ ‖f w‖ ≤ N := by
    have := hq w
    by_cases hw : w = t
    · subst hw
      simp only [f,a,Function.update_self]
      exact ⟨((h w).near.2 _ this).2,((h w).mean.2 _ this).2,((h w).size.2 _ this).2,((h w).norm.2 _ this).2⟩
    · simp only [f,a,Function.update_of_ne hw]
      exact ⟨((h w).near.2 _ this).1,((h w).mean.2 _ this).1,((h w).size.2 _ this).1,((h w).norm.2 _ this).1⟩
  refine (Cell.prod (fun w => (hf w).1) (fun w => (hf w).2.1) (fun w => (hf w).2.2.1) (N:=fun _ => N) fun w => (hf w).2.2.2).mono (le_of_eq ?_) (le_of_eq (by ring))
  rw [prod_others a he hu hv huv,prod_others s he hu hv huv]
  simp only [a,Function.update_self,Function.update_of_ne hu,Function.update_of_ne hv]
  ring

theorem primitive_cell {q : Fin 3 → ℕ} (hq : ∀ u, q u ≤ P) {t u v : Fin 3} (hu : u ≠ t) (hv : v ≠ t) (huv : u ≠ v) (he : (univ : Finset (Fin 3)) = {t,u,v}) :
    Cell H β r p (s 0*s 1*s 2*τ^2*τ*(lam (q t)*(lam (q u)*lam (q v)))) (N^3) (triple fun u => V u (q u)) := by
  refine (Cell.prod (fun w => ((h w).near.2 _ (hq w)).1) (fun w => ((h w).mean.2 _ (hq w)).1) (fun w => ((h w).size.2 _ (hq w)).1) (N:=fun _ => N) fun w => ((h w).norm.2 _ (hq w)).1).mono (le_of_eq ?_) (le_of_eq (by ring))
  have := prod_others (fun w => lam (q w)) he hu hv huv
  calc _ = s 0*s 1*s 2*τ^2*τ*(lam (q 0)*lam (q 1)*lam (q 2)) := by ring
    _ = _ := by rw [this]

include hτ hs hl hμ₀ hμ hstep hε hmono htwo

/-- The reduction of a product with one source when all levels are below `k`. -/
theorem reduce (m k : ℕ) (hk : k+m = P+1) (t : Fin 3) (q : Fin 3 → ℕ) (hq : ∀ u, q u < k) {u v : Fin 3} (hu : u ≠ t) (hv : v ≠ t) (huv : u ≠ v) (he : (univ : Finset (Fin 3)) = {t,u,v}) :
    ∃ W F : Obs d n, dot H₀ W = state S V t q+F ∧ Cell H β r p (s 0*s 1*s 2*τ^2*τ*(2*lam k)*(lam (q u)*lam (q v))) (4*3^m*N^3) W ∧
      Cell H β r p (s 0*s 1*s 2*τ^2*(4*ε k+(2*μ)^m)*(lam (q u)*lam (q v))) (4*3^m*N^3) F := by
  have hN : 0 ≤ N := (norm_nonneg _).trans (h 0).norm.1
  have hN₃ : 0 ≤ N^3 := by positivity
  have hσ : 0 ≤ s 0*s 1*s 2*τ^2 := mul_nonneg (mul_nonneg (mul_nonneg (hs 0) (hs 1)) (hs 2)) (sq_nonneg _)
  generalize hσe : s 0*s 1*s 2*τ^2 = σ at hσ ⊢
  induction m generalizing k t u v q with
  | zero =>
    refine ⟨0,-state S V t q,by simp,Cell.zero.mono ?_ (by positivity),?_⟩
    · have := hl k; have := hl (q u); have := hl (q v)
      positivity
    · have h₁ := (state_cell h t (q:=q) (fun w _ => by have := hq w; omega) hu hv huv he).neg
      rw [hσe] at h₁
      refine h₁.mono ?_ (by linarith)
      have := hε k; have := hl (q u); have := hl (q v)
      have h₂ : 0 ≤ σ*(4*ε k)*(lam (q u)*lam (q v)) := by positivity
      rw [pow_zero]
      linarith
  | succ m ih =>
    let q' := Function.update q t k
    have hq' (w : Fin 3) : q' w < k+1 := by
      by_cases hw : w = t
      · subst hw; simp [q']
      · simp only [q',Function.update_of_ne hw]
        have := hq w; omega
    have hq₁ (w : Fin 3) : q' w ≤ P := by have := hq' w; omega
    have et : q' t = k := by simp [q']
    have eu : q' u = q u := by simp [q',Function.update_of_ne hu]
    have ev : q' v = q v := by simp [q',Function.update_of_ne hv]
    have he₁ : (univ : Finset (Fin 3)) = {u,t,v} := by rw [he]; ext w; simp; tauto
    have he₂ : (univ : Finset (Fin 3)) = {v,t,u} := by rw [he]; ext w; simp; tauto
    obtain ⟨W₁,F₁,f₁,w₁,g₁⟩ := ih (k+1) (by omega) u q' hq' hu.symm huv.symm hv.symm he₁
    obtain ⟨W₂,F₂,f₂,w₂,g₂⟩ := ih (k+1) (by omega) v q' hq' hv.symm huv hu.symm he₂
    have hflow := slot_flow h hq₁
    rw [he,sum_insert (by simp [hu.symm,hv.symm]),sum_insert (by simp [huv]),sum_singleton,show state S V t q' = state S V t q from state_update t q k] at hflow
    refine ⟨triple (fun w => V w (q' w))-W₁-W₂,mistake V E t q'+mistake V E u q'+mistake V E v q'-F₁-F₂,?_,?_,?_⟩
    · rw [map_sub,map_sub,hflow,f₁,f₂]
      abel
    · have c := ((primitive_cell h hq₁ hu hv huv he).sub w₁).sub w₂
      rw [et,eu,ev,hσe] at c
      refine c.mono ?_ ?_
      · have a₀ := hl k
        have a₁ := hl (q u)
        have a₂ := hl (q v)
        have b₁ := hstep k (k+1) (Nat.lt_succ_self k)
        have b₂ := hstep (q u) k (hq u)
        have b₃ := hstep (q v) k (hq v)
        have c₁ : 2*lam (k+1)*(lam k*lam (q v)) ≤ lam k*(lam (q u)*lam (q v))*(1/18) := by
          calc _ ≤ 2*(μ*lam k)*((μ*lam (q u))*lam (q v)) := by gcongr
            _ = lam k*(lam (q u)*lam (q v))*(2*(μ*μ)) := by ring
            _ ≤ lam k*(lam (q u)*lam (q v))*(2*(1/6*(1/6))) := by gcongr
            _ = _ := by ring
        have c₂ : 2*lam (k+1)*(lam k*lam (q u)) ≤ lam k*(lam (q u)*lam (q v))*(1/18) := by
          calc _ ≤ 2*(μ*lam k)*((μ*lam (q v))*lam (q u)) := by gcongr
            _ = lam k*(lam (q u)*lam (q v))*(2*(μ*μ)) := by ring
            _ ≤ lam k*(lam (q u)*lam (q v))*(2*(1/6*(1/6))) := by gcongr
            _ = _ := by ring
        have c₃ : 0 ≤ lam k*(lam (q u)*lam (q v)) := by positivity
        have hστ : 0 ≤ σ*τ := mul_nonneg hσ hτ
        calc _ = σ*τ*(lam k*(lam (q u)*lam (q v))+2*lam (k+1)*(lam k*lam (q v))+2*lam (k+1)*(lam k*lam (q u))) := by ring
          _ ≤ σ*τ*(2*(lam k*(lam (q u)*lam (q v)))) := mul_le_mul_of_nonneg_left (by linarith) hστ
          _ = _ := by ring
      · have := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 3^m) hN₃
        rw [pow_succ (3:ℝ) m]
        linarith
    · have c := (((mistake_cell h hq₁ hu hv huv he).add (mistake_cell h hq₁ hu.symm huv.symm hv.symm he₁)).add (mistake_cell h hq₁ hv.symm huv hu.symm he₂)).sub g₁ |>.sub g₂
      rw [et,eu,ev,hσe] at c
      refine c.mono ?_ ?_
      · have a₀ := hl k
        have a₁ := hl (q u)
        have a₂ := hl (q v)
        have e₀ := hε k
        have b₂ := hstep (q u) k (hq u)
        have b₃ := hstep (q v) k (hq v)
        have e₁ := hmono (q u) k (hq u).le
        have e₂ := hmono (q v) k (hq v).le
        have e₃ := htwo k
        have hu₀ := hε (q u)
        have hv₀ := hε (q v)
        have hw : 0 ≤ lam (q u)*lam (q v) := by positivity
        have ht : 0 ≤ (2*μ)^m := by positivity
        have c₁ : ε (q u)*(lam k*lam (q v)) ≤ ε k*(μ*(lam (q u)*lam (q v))) := by
          calc _ ≤ ε k*((μ*lam (q u))*lam (q v)) := by gcongr
            _ = _ := by ring
        have c₂ : ε (q v)*(lam k*lam (q u)) ≤ ε k*(μ*(lam (q u)*lam (q v))) := by
          calc _ ≤ ε k*((μ*lam (q v))*lam (q u)) := by gcongr
            _ = _ := by ring
        have he' : 0 ≤ 4*ε (k+1)+(2*μ)^m := by have := hε (k+1); positivity
        have c₃ : (4*ε (k+1)+(2*μ)^m)*(lam k*lam (q v)) ≤ (8*ε k+(2*μ)^m)*(μ*(lam (q u)*lam (q v))) := by
          calc _ ≤ (8*ε k+(2*μ)^m)*((μ*lam (q u))*lam (q v)) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right b₂ a₂) (mul_nonneg a₀ a₂) (by positivity)
            _ = _ := by ring
        have c₄ : (4*ε (k+1)+(2*μ)^m)*(lam k*lam (q u)) ≤ (8*ε k+(2*μ)^m)*(μ*(lam (q u)*lam (q v))) := by
          calc _ ≤ (8*ε k+(2*μ)^m)*((μ*lam (q v))*lam (q u)) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right b₃ a₁) (mul_nonneg a₀ a₁) (by positivity)
            _ = _ := by ring
        have c₅ : ε k*(μ*(lam (q u)*lam (q v))) ≤ ε k*(1/6*(lam (q u)*lam (q v))) := by gcongr
        calc _ = σ*(ε k*(lam (q u)*lam (q v))+ε (q u)*(lam k*lam (q v))+ε (q v)*(lam k*lam (q u))+(4*ε (k+1)+(2*μ)^m)*(lam k*lam (q v))+(4*ε (k+1)+(2*μ)^m)*(lam k*lam (q u))) := by ring
          _ ≤ σ*((4*ε k+(2*μ)^(m+1))*(lam (q u)*lam (q v))) := mul_le_mul_of_nonneg_left (by rw [pow_succ]; linarith) hσ
          _ = _ := by ring
      · have := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 3^m) hN₃
        rw [pow_succ (3:ℝ) m]
        linarith

/-- **A source times two primitives of level zero is a time derivative up to a small error.** -/
theorem slots (t : Fin 3) (h₀ : lam 0 = 1) : ∃ W F : Obs d n, dot H₀ W = state S V t (fun _ => 0)+F ∧ Cell H β r p (2*(s 0*s 1*s 2)*τ^3*lam 1) (4*3^P*N^3) W ∧
    Cell H β r p (s 0*s 1*s 2*τ^2*(4*ε 1+(2*μ)^P)) (4*3^P*N^3) F := by
  obtain ⟨u,v,hu,hv,huv,he⟩ := others t
  obtain ⟨W,F,h₁,h₂,h₃⟩ := reduce h hτ hs hl hμ₀ hμ hstep hε hmono htwo P 1 (by omega) t (fun _ => 0) (fun _ => one_pos) hu hv huv he
  rw [h₀,mul_one,mul_one] at h₂ h₃
  exact ⟨W,F,h₁,h₂.mono (le_of_eq (by ring)) le_rfl,h₃⟩

end
end Kpz.ThermalOrder
