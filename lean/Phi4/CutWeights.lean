import Phi4.Cycles

namespace Phi4

/-- A local integer function on the listed cut positions, weighted by one factor
of p per listed position. Positions may repeat. -/
structure CutTerm where
  places : List Nat
  value : List Bool → Int

private def projectCuts (cuts : List Bool) (places : List Nat) :=
  places.map (fun j => cuts[j]?.getD false)

def cutWeight (p : Int) (a : CutTerm) (cuts : List Bool) :=
  p^a.places.length * a.value (projectCuts cuts a.places)

def rowWeight (p : Int) (row : List CutTerm) (cuts : List Bool) :=
  (row.map (fun a => cutWeight p a cuts)).sum

def productWeight (p : Int) (rows : List (List CutTerm)) (cuts : List Bool) :=
  (rows.map (fun row => rowWeight p row cuts)).prod

private theorem alt_add (n : Nat) (f g : List Bool → Int) :
    alternating n (fun c => f c+g c) = alternating n f + alternating n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [alternating]
    rw [ih (fun t => f (false::t)) (fun t => g (false::t)),
        ih (fun t => f (true::t)) (fun t => g (true::t))]
    omega

private theorem alt_mul (n : Nat) (z : Int) (f : List Bool → Int) :
    alternating n (fun c => z*f c) = z*alternating n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change alternating n (fun t => z*f (false::t)) -
      alternating n (fun t => z*f (true::t)) = _
    rw [ih,ih,alternating,Int.mul_sub]

private def removeCut (j : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => if j=x then xs else x::removeCut j xs

private theorem remove_length (j : Nat) (xs : List Nat) (h : j∈xs) :
    (removeCut j xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    by_cases he : j=x
    · simp [removeCut,he]
    · have ht := (List.mem_cons.mp h).resolve_left he
      simp only [removeCut,he,ite_false,List.length_cons]
      have := ih ht
      omega

private theorem kept_other (i j : Nat) (ne : i≠j) (xs : List Nat) (h : i∈xs) :
    i∈removeCut j xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    by_cases he : j=x
    · subst x
      simpa [removeCut] using (List.mem_cons.mp h).resolve_left ne
    · simp only [removeCut,he,ite_false,List.mem_cons]
      rcases List.mem_cons.mp h with hx|ht
      · exact Or.inl hx
      · exact Or.inr (ih ht)

private def cutMember (j : Nat) : (xs : List Nat) → Decidable (j∈xs)
  | [] => isFalse (fun h => nomatch h)
  | x::xs =>
    if e : j=x then isTrue (e ▸ List.mem_cons_self ..)
    else match cutMember j xs with
      | isTrue h => isTrue (List.mem_cons_of_mem x h)
      | isFalse h => isFalse (fun hx => h ((List.mem_cons.mp hx).resolve_left e))

private theorem omitted_cut (n : Nat) (a : List Nat) (short : a.length < n) :
    ∃ j, j<n ∧ j∉a := by
  induction n generalizing a with
  | zero => exact False.elim (Nat.not_lt_zero _ short)
  | succ n ih =>
    letI := cutMember n a
    if h : n∈a then
      have len := remove_length n a h
      obtain ⟨j,hj,absent⟩ := ih (removeCut n a) (by omega)
      exact ⟨j,by omega,fun hm => absent (kept_other j n (by omega) a hm)⟩
    else
      exact ⟨n,by omega,h⟩

private theorem at_other_cut (left right : List Bool) (i : Nat) (h : i ≠ left.length) :
    (left ++ false::right)[i]? = (left ++ true::right)[i]? := by
  by_cases hl : i < left.length
  · rw [List.getElem?_append_left hl,List.getElem?_append_left hl]
  · have he : left.length ≤ i := by omega
    rw [List.getElem?_append_right he,List.getElem?_append_right he,
      List.getElem?_cons,List.getElem?_cons]
    simp [show i-left.length ≠ 0 by omega]

private theorem one_cut_term (p : Int) (s : Nat) (a : CutTerm) :
    p^s ∣ alternating s (cutWeight p a) := by
  by_cases short : a.places.length < s
  · obtain ⟨j,hj,absent⟩ := omitted_cut _ _ short
    have eqn : s=j+1+(s-(j+1)) := by omega
    have vanish := free_cut j (s-(j+1)) (cutWeight p a) (by
      intro l r hl _
      unfold cutWeight projectCuts
      congr 2
      apply List.map_congr_left
      intro i hi
      have he : i ≠ l.length := fun e => absent ((e.trans hl) ▸ hi)
      exact congrArg (fun z : Option Bool => z.getD false) (at_other_cut l r i he))
    rw [←eqn] at vanish
    rw [vanish]
    exact Int.dvd_zero _
  · have eqn : a.places.length = s + (a.places.length-s) := by omega
    unfold cutWeight
    rw [alt_mul,eqn,Int.pow_add,Int.mul_assoc]
    exact Int.dvd_mul_right .. 

private def joinTerms (a b : CutTerm) : CutTerm :=
  ⟨a.places++b.places, fun l => a.value (l.take a.places.length) *
    b.value (l.drop a.places.length)⟩

private theorem join_weight (p : Int) (a b : CutTerm) (c : List Bool) :
    cutWeight p (joinTerms a b) c = cutWeight p a c * cutWeight p b c := by
  simp only [cutWeight,joinTerms,projectCuts,List.length_append,Int.pow_add,List.map_append]
  have h (l : List Nat) : (l.map (fun j => c[j]?.getD false)).length=l.length := List.length_map _
  rw [← h a.places, List.take_left, List.drop_left]
  ac_rfl

/-- The alternating sum of a product of sums of local cut functions is divisible
by p^s. This is the covering argument for the unit case of the cyclic formula,
valid for all numbers of positions and without division by s. -/
theorem weighted_cut_cancellation (p : Int) (s : Nat) (rows : List (List CutTerm)) :
    p^s ∣ alternating s (productWeight p rows) := by
  have aux (rs : List (List CutTerm)) (a : CutTerm) :
      p^s ∣ alternating s (fun c => cutWeight p a c * productWeight p rs c) := by
    induction rs generalizing a with
    | nil => simpa [productWeight] using one_cut_term p s a
    | cons r rs ih =>
      induction r with
      | nil =>
        have h := alt_mul s 0 (fun _ => (0 : Int))
        simpa [rowWeight,productWeight] using
          (show p^s ∣ alternating s (fun _ => (0 : Int)) from by
            have he : alternating s (fun _ => (0 : Int)) = 0 := by simpa using h
            rw [he]; exact Int.dvd_zero _)
      | cons t ts it =>
        have he : (fun c => cutWeight p a c * productWeight p ((t::ts)::rs) c) =
            (fun c => cutWeight p (joinTerms a t) c * productWeight p rs c +
              cutWeight p a c * productWeight p (ts::rs) c) := by
          funext c
          simp only [productWeight,rowWeight,List.map_cons,List.prod_cons,List.sum_cons,
            join_weight,Int.add_mul,Int.mul_add,Int.mul_assoc]
        rw [he,alt_add]
        exact Int.dvd_add (ih (joinTerms a t)) it
  let unit : CutTerm := ⟨[],fun _ => 1⟩
  simpa [unit,cutWeight] using aux rows unit

end Phi4
