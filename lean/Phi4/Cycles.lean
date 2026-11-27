import Std

namespace Phi4

/-- Alternating sum of a weight over choices of cuts, with the empty choice positive. -/
def alternating : Nat → (List Bool → Int) → Int
  | 0, f => f []
  | n+1, f => alternating n (fun t => f (false::t)) - alternating n (fun t => f (true::t))

/-- A cut position outside the union of selected intervals cancels the whole term.
The displayed equality allows arbitrary choices on each side of that position. -/
theorem free_cut (before after_ : Nat) (f : List Bool → Int)
    (free : ∀ l r, l.length=before → r.length=after_ →
      f (l++false::r) = f (l++true::r)) :
    alternating (before+1+after_) f = 0 := by
  induction before generalizing f with
  | zero =>
    have ext_sum (n : Nat) (a b : List Bool → Int)
        (h : ∀ l, l.length=n → a l=b l) : alternating n a=alternating n b := by
      induction n generalizing a b with
      | zero => exact h [] rfl
      | succ n ih =>
        change alternating n _ - alternating n _ = alternating n _ - alternating n _
        have h0 := ih (fun l => a (false::l)) (fun l => b (false::l))
          (fun l hl => h (false::l) (congrArg Nat.succ hl))
        have h1 := ih (fun l => a (true::l)) (fun l => b (true::l))
          (fun l hl => h (true::l) (congrArg Nat.succ hl))
        rw [h0,h1]
    rw [show 0+1+after_=after_+1 by omega, alternating]
    have e := ext_sum after_ (fun r => f (false::r)) (fun r => f (true::r))
      (fun r hr => free [] r rfl hr)
    rw [e,Int.sub_self]
  | succ n ih =>
    rw [show n+1+1+after_=(n+1+after_)+1 by omega, alternating]
    have side (b : Bool) : alternating (n+1+after_) (fun t => f (b::t))=0 :=
      ih _ (fun l r hl hr => free (b::l) r (congrArg Nat.succ hl) hr)
    rw [side false,side true]
    rfl

end Phi4
