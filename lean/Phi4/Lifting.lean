import Std

namespace Phi4

/-- Second-order remainder in the binomial expansion, in an integral form. -/
def binomialTail (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => n + binomialTail x n + x * binomialTail x n

theorem binomial_linear (x n : Nat) :
    (1+x)^n = 1+n*x+x*x*binomialTail x n := by
  induction n with
  | zero => simp [binomialTail]
  | succ n ih =>
    rw [Nat.pow_succ, ih]
    simp only [binomialTail, Nat.succ_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    ac_rfl

/-- Raising a principal integer unit to p^k gains k powers of p. -/
theorem principal_unit (p t k : Nat) :
    ∃ z, (1+p*t)^(p^k) = 1+p^(k+1)*z := by
  induction k with
  | zero => exact ⟨t,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    let y := p^(k+1)*z
    refine ⟨z+p^k*z*z*binomialTail y p,?_⟩
    rw [Nat.pow_succ p k, Nat.pow_mul, hz, binomial_linear]
    change 1+p*y+y*y*binomialTail y p=_
    simp only [y,Nat.pow_succ,Nat.mul_add]
    ac_rfl

private theorem lower_sum (b : Nat) (xs : List Nat)
    (floor : ∀ x ∈ xs, b ≤ x) : xs.length*b ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := floor x (List.mem_cons_self ..)
    have ht := ih (fun i hi => floor i (List.mem_cons_of_mem x hi))
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

/-- The lowest base-q block contributing to the full diagonal has every
exponent equal to the prescribed low digit. Only the total degree bound is needed. -/
theorem critical_block (q a : Nat) (xs : List Nat)
    (digits : ∀ x ∈ xs, x%q=a)
    (budget : xs.sum ≤ xs.length*(a)) :
    xs = List.replicate xs.length (a) := by
  have floor (i : Nat) (hi : i∈xs) : a ≤ i := (digits i hi) ▸ Nat.mod_le i q
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := floor x (List.mem_cons_self ..)
    have ht (i : Nat) (hi : i∈xs) := floor i (List.mem_cons_of_mem x hi)
    have lower := lower_sum _ xs ht
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul] at budget
    have ex : x=a := by omega
    have et := ih (fun i hi => digits i (List.mem_cons_of_mem x hi)) (by omega) ht
    simp only [List.length_cons,List.replicate_succ]
    exact (congrArg (fun t => t::xs) ex).trans (congrArg (List.cons _) et)

end Phi4
