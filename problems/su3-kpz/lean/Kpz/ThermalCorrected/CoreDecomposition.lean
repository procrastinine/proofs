import Kpz.ThermalCorrected.CellCrossing
import Kpz.ThermalCorrected.CellExpansion
import Kpz.ThermalCorrected.MarkedCells

/-!
# Cells around a given site

The free density of a chain is rewritten as a sum over the four cells
around a given site: the cell with this site, the cell before it and the
two cells after it. All other configurations reach one of the two ends of
the prescribed interval. We keep them as positive densities with
exponentially small trace.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalState.Block Kpz.Experiment
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {d n m a o i N y : ℕ} [NeZero d]

namespace Core
variable {E : Type*} [AddCommMonoid E]

/-- The groups of four cells with at most A sites before the marked site
and at most B sites from it on. -/
def fit (m A B : ℕ) : Finset (Core m) :=
  (Cell.upTo m A ×ˢ ((Cell.upTo m (A+B)).sigma fun _ => univ) ×ˢ
    Cell.upTo m B ×ˢ Cell.upTo m B).filter fun k => site k ≤ A ∧ size k ≤ site k + B

lemma size_four (k : Core m) : size k =
    Cell.size k.1 + (Cell.size k.2.1.1 + (Cell.size k.2.2.1 + Cell.size k.2.2.2)) := by
  simp [size,duration,cells]

lemma mem_fit {A B : ℕ} {k : Core m} : k ∈ fit m A B ↔ site k ≤ A ∧ size k ≤ site k + B := by
  rw [fit,mem_filter,mem_product,mem_product,mem_product,mem_sigma,and_iff_right_iff_imp]
  rintro ⟨h₁,h₂⟩
  have := k.2.1.2.isLt
  rw [size_four] at h₂
  rw [site] at h₁ h₂
  simp only [Cell.mem_upTo,mem_univ,and_true]
  omega

theorem sum_fit (hi : o ≤ i) (hN : i ≤ N) (f : ℕ → Cell m → Cell m → Cell m → Cell m → E) :
    ∑ y ∈ Ico o (i+1), ∑ c ∈ Cell.upTo m (y-o), ∑ x ∈ crossing m i N y,
      ∑ c' ∈ Cell.upTo m (N-(y+Cell.size x)),
        ∑ c'' ∈ Cell.upTo m (N-(y+Cell.size x+Cell.size c')), f y c x c' c'' =
      ∑ k ∈ fit m (i-o) (N-i), f (i-k.2.1.2.val) k.1 k.2.1.1 k.2.2.1 k.2.2.2 := by
  simp only [sum_sigma']
  symm
  refine sum_bij (fun k _ => ⟨i-k.2.1.2.val,k.1,k.2.1.1,k.2.2.1,k.2.2.2⟩) ?_ ?_ ?_ ?_
  · intro k hk
    have h := mem_fit.mp hk
    have h' := k.2.1.2.isLt
    rw [size_four] at h
    rw [site] at h
    simp only [mem_sigma,mem_Ico,Cell.mem_upTo]
    rw [mem_crossing (by omega)]
    omega
  · rintro ⟨c,⟨x,v⟩,c₁,c₂⟩ hk ⟨c',⟨x',v'⟩,c₁',c₂'⟩ hk' h
    have h₁ := (mem_fit.mp hk).1
    have h₂ := (mem_fit.mp hk').1
    rw [site] at h₁ h₂
    simp only [Sigma.mk.injEq,heq_eq_eq] at h h₁ h₂
    obtain ⟨h₃,rfl,rfl,rfl,rfl⟩ := h
    have hv : v = v' := Fin.ext (by omega)
    rw [hv]
  · rintro ⟨y,c,x,c₁,c₂⟩ hz
    simp only [mem_sigma,mem_Ico,Cell.mem_upTo] at hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hz
    rw [mem_crossing (by omega)] at h₃
    refine ⟨(c,⟨x,⟨i-y,by omega⟩⟩,c₁,c₂),mem_fit.mpr ?_,?_⟩
    · rw [size_four,site]
      dsimp only
      omega
    · dsimp only
      rw [show i-(i-y) = y by omega]
  · intro k _
    rfl

end Core

variable (η : Bond d) (β : ℝ) (T : Scale (Z η β))

/-- The cell with the marked site and the next two cells. -/
def interior (m n i N y : ℕ) : Obs d n :=
  ∑ x ∈ crossing m i N y, ∑ c ∈ Cell.upTo m (N-(y+Cell.size x)),
    ∑ c' ∈ Cell.upTo m (N-(y+Cell.size x+Cell.size c)),
      (Cell.prob (law η β T) x*(Cell.prob (law η β T) c*Cell.prob (law η β T) c')) •
        (cellAt η β n y x * (cellAt η β n (y+Cell.size x) c *
          (cellAt η β n (y+Cell.size x+Cell.size c) c' *
            free η β T n (y+Cell.size x+Cell.size c+Cell.size c')
              (n-(y+Cell.size x+Cell.size c+Cell.size c')))))

/-- One of these three cells does not end before N. -/
def leftover (m n i N y : ℕ) : Obs d n :=
  beyond η β T m n y (n-y) (N-y) +
    ∑ x ∈ crossing m i N y, Cell.prob (law η β T) x • (cellAt η β n y x *
      (beyond η β T m n (y+Cell.size x) (n-(y+Cell.size x)) (N-(y+Cell.size x)) +
        ∑ c ∈ Cell.upTo m (N-(y+Cell.size x)), Cell.prob (law η β T) c •
          (cellAt η β n (y+Cell.size x) c *
            beyond η β T m n (y+Cell.size x+Cell.size c) (n-(y+Cell.size x+Cell.size c))
              (N-(y+Cell.size x+Cell.size c)))))

variable {η β T}

lemma free_next (m : ℕ) (ha : a ≤ N) (hn : N ≤ n) :
    free η β T n a (n-a) = ∑ x ∈ Cell.upTo m (N-a), Cell.prob (law η β T) x •
        (cellAt η β n a x * free η β T n (a+Cell.size x) (n-(a+Cell.size x))) +
      beyond η β T m n a (n-a) (N-a) := by
  rw [free_expose (e:=N-a) η β T m (by omega) (by omega)]
  refine congrArg (· + _) (sum_congr rfl fun x hx => ?_)
  rw [show n-a-Cell.size x = n-(a+Cell.size x) by omega]

theorem across_eq (hy : y ≤ i) (hi : i ≤ N) (hn : N ≤ n) :
    across η β T m n i N y = interior η β T m n i N y + leftover η β T m n i N y := by
  have hx : ∀ x ∈ crossing m i N y, Cell.prob (law η β T) x •
      (cellAt η β n y x * free η β T n (y+Cell.size x) (n-(y+Cell.size x))) =
      (∑ c ∈ Cell.upTo m (N-(y+Cell.size x)),
        ∑ c' ∈ Cell.upTo m (N-(y+Cell.size x+Cell.size c)),
        (Cell.prob (law η β T) x*(Cell.prob (law η β T) c*Cell.prob (law η β T) c')) •
        (cellAt η β n y x * (cellAt η β n (y+Cell.size x) c *
          (cellAt η β n (y+Cell.size x+Cell.size c) c' *
            free η β T n (y+Cell.size x+Cell.size c+Cell.size c')
              (n-(y+Cell.size x+Cell.size c+Cell.size c')))))) +
      Cell.prob (law η β T) x • (cellAt η β n y x *
      (beyond η β T m n (y+Cell.size x) (n-(y+Cell.size x)) (N-(y+Cell.size x)) +
        ∑ c ∈ Cell.upTo m (N-(y+Cell.size x)), Cell.prob (law η β T) c •
          (cellAt η β n (y+Cell.size x) c *
            beyond η β T m n (y+Cell.size x+Cell.size c) (n-(y+Cell.size x+Cell.size c))
              (N-(y+Cell.size x+Cell.size c))))) := by
    intro x hx
    have h₁ := (mem_crossing (by omega)).mp hx
    rw [free_next m (by omega) hn,sum_congr rfl fun c hc =>
      congrArg (Cell.prob (law η β T) c • ·) (congrArg (cellAt η β n (y+Cell.size x) c * ·)
        (free_next (T:=T) m (a:=y+Cell.size x+Cell.size c)
          (by have := Cell.mem_upTo.mp hc; omega) hn))]
    simp only [Matrix.mul_add,smul_add,sum_add_distrib,Finset.mul_sum,Finset.smul_sum,
      Matrix.mul_smul,smul_smul,Matrix.mul_assoc]
    abel
  rw [across,sum_congr rfl hx,sum_add_distrib,interior,leftover]
  abel

/-- The four cells around the marked site. -/
theorem core_decomposition (m : ℕ) (ho : 0 < o) (hoi : o ≤ i) (hi : i < N) (hn : N ≤ n) :
    free η β T n 0 n =
      ∑ k ∈ Core.fit m (i-o) (N-i), Core.mass (law η β T) k •
        (selected η β T m n 0 (i-Core.site k) *
          (along (cellAt η β n) (i-Core.site k) (Core.cells k) *
            free η β T n (i-Core.site k+Core.size k) (n-(i-Core.site k+Core.size k)))) +
      (∑ y ∈ range o, selected η β T m n 0 y * across η β T m n i N y +
        ∑ y ∈ Ico o (i+1), earlier η β T m n 0 y (y-o) * interior η β T m n i N y +
        ∑ y ∈ Ico o (i+1), selected η β T m n 0 y * leftover η β T m n i N y) := by
  have h := free_crossing (η:=η) (β:=β) (T:=T) (a:=0) (o:=i) m (Nat.zero_le _) hi hn
  simp only [Nat.sub_zero] at h
  have hs : ∀ y ∈ Ico o (i+1), selected η β T m n 0 y * across η β T m n i N y =
      ∑ c ∈ Cell.upTo m (y-o), Cell.prob (law η β T) c •
        (selected η β T m n 0 (y-Cell.size c) * cellAt η β n (y-Cell.size c) c) *
          interior η β T m n i N y +
      (earlier η β T m n 0 y (y-o) * interior η β T m n i N y +
        selected η β T m n 0 y * leftover η β T m n i N y) := by
    intro y hy
    have hy' := mem_Ico.mp hy
    rw [across_eq (by omega) hi.le hn,Matrix.mul_add,← add_assoc]
    refine congrArg (· + _) ?_
    conv_lhs => rw [selected_expose (e:=y-o) η β T (by omega) (by omega) (by omega)]
    rw [Matrix.add_mul,Finset.sum_mul]
    simp only [Nat.zero_add]
  rw [h,← Nat.Ico_zero_eq_range,← sum_Ico_consecutive _ (Nat.zero_le o) (by omega : o ≤ i+1),
    sum_congr rfl hs,sum_add_distrib,sum_add_distrib]
  have hc : ∑ y ∈ Ico o (i+1), ∑ c ∈ Cell.upTo m (y-o), Cell.prob (law η β T) c •
        (selected η β T m n 0 (y-Cell.size c) * cellAt η β n (y-Cell.size c) c) *
          interior η β T m n i N y =
      ∑ k ∈ Core.fit m (i-o) (N-i), Core.mass (law η β T) k •
        (selected η β T m n 0 (i-Core.site k) *
          (along (cellAt η β n) (i-Core.site k) (Core.cells k) *
            free η β T n (i-Core.site k+Core.size k) (n-(i-Core.site k+Core.size k)))) := by
    let g := fun (y : ℕ) (c x c₁ c₂ : Cell m) =>
      (Cell.prob (law η β T) c*(Cell.prob (law η β T) x*
        (Cell.prob (law η β T) c₁*Cell.prob (law η β T) c₂))) •
      (selected η β T m n 0 (y-Cell.size c) * (cellAt η β n (y-Cell.size c) c *
        (cellAt η β n y x * (cellAt η β n (y+Cell.size x) c₁ *
          (cellAt η β n (y+Cell.size x+Cell.size c₁) c₂ *
            free η β T n (y+Cell.size x+Cell.size c₁+Cell.size c₂)
              (n-(y+Cell.size x+Cell.size c₁+Cell.size c₂)))))))
    refine Eq.trans ?_ ((Core.sum_fit hoi hi.le g).trans (sum_congr rfl fun k hk => ?_))
    · refine sum_congr rfl fun y _ => sum_congr rfl fun c _ => ?_
      simp only [g,interior,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
        Matrix.mul_assoc]
      refine sum_congr rfl fun x _ => sum_congr rfl fun c₁ _ => sum_congr rfl fun c₂ _ => ?_
      congr 1
      ring
    · have h₁ := Core.mem_fit.mp hk
      have h₂ := Core.site k
      have hw : Core.site k = Cell.size k.1 + k.2.1.2.val := rfl
      have e₁ : i-k.2.1.2.val-Cell.size k.1 = i-Core.site k := by omega
      have e₂ : i-Core.site k+Cell.size k.1 = i-k.2.1.2.val := by omega
      have e₃ : i-Core.site k+Core.size k = i-k.2.1.2.val+Cell.size k.2.1.1+
          Cell.size k.2.2.1+Cell.size k.2.2.2 := by
        rw [Core.size_four]
        omega
      have hm : Core.mass (law η β T) k = Cell.prob (law η β T) k.1*
          (Cell.prob (law η β T) k.2.1.1*(Cell.prob (law η β T) k.2.2.1*
            Cell.prob (law η β T) k.2.2.2)) := by
        simp [Core.mass,weight,Core.cells]
      simp only [g,e₁,e₃,hm,Core.cells,along,e₂,Matrix.mul_one,Matrix.mul_assoc]
  rw [hc]
  abel

end Kpz.ThermalTransport.FiniteRow.Renewal
