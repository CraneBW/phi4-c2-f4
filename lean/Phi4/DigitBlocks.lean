import Std

namespace Phi4

/-- The contribution of decompositions with at least two blocks, classified
by the end of the first one. -/
def properSplits {δ : Type} {q : Nat} (atom moment : List δ → Fin (q+1)) (w : List δ) :=
  ((List.range (w.length-1)).map (fun i => atom (w.take (i+1)) * moment (w.drop (i+1)))).sum

private theorem cancelResidue {q : Nat} (x y z : Fin (q+1)) (h : x+z=y+z) : x=y := by
  apply Fin.ext
  have he := congrArg Fin.val h
  change (x.val+z.val)%(q+1)=(y.val+z.val)%(q+1) at he
  have ht := congrArg (fun t => (t+(q+1-z.val))%(q+1)) he
  have fill : z.val+(q+1-z.val)=q+1 := by have := z.isLt; omega
  simp only [Nat.mod_add_mod,Nat.add_assoc,fill,Nat.add_mod_right,
    Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at ht
  exact ht

/-- With all atoms longer than s vanishing, knowing moments on words of
length at most s fixes the moments on words of every length. The coefficient
ring is the explicit finite residue ring with modulus q+1. -/
theorem finite_digit_criterion {δ : Type} (s q : Nat)
    (u a v b : List δ → Fin (q+1))
    (hu : ∀ w, u w = a w + properSplits a u w)
    (hv : ∀ w, v w = b w + properSplits b v w)
    (longA : ∀ w : List δ, s < w.length → a w=0)
    (longB : ∀ w : List δ, s < w.length → b w=0)
    (short : ∀ w : List δ, w.length ≤ s → u w=v w) :
    ∀ w, u w=v w := by
  have both (n : Nat) : ∀ w : List δ, w.length=n → u w=v w ∧ a w=b w := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hw
      have split : properSplits a u w = properSplits b v w := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro i hi
        have bound := List.mem_range.mp hi
        have hp : (w.take (i+1)).length<n := by rw [List.length_take]; omega
        have hs : (w.drop (i+1)).length<n := by rw [List.length_drop]; omega
        rw [(ih _ hp _ rfl).2,(ih _ hs _ rfl).1]
      have eqn := hu w
      rw [split] at eqn
      by_cases h : w.length ≤ s
      · have eu := short w h
        have ea : a w + properSplits b v w = b w + properSplits b v w :=
          eqn.symm.trans (eu.trans (hv w))
        exact ⟨eu,cancelResidue _ _ _ ea⟩
      · have ea := (longA w (by omega)).trans (longB w (by omega)).symm
        exact ⟨eqn.trans ((congrArg (fun t => t+properSplits b v w) ea).trans (hv w).symm),ea⟩
  exact fun w => (both w.length w rfl).1

end Phi4
