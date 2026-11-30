import OMAStatements.S_oeis_a346778

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a346778.main := by
  intro n hn
  have hlen : ∀ f used last, (OMA.S_oeis_a346778.go n f used last).length ≤ f := by
    intro f
    induction f with
    | zero => intro used last; simp [OMA.S_oeis_a346778.go]
    | succ f ih =>
      intro used last
      unfold OMA.S_oeis_a346778.go
      split
      · simp
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih _ _)
  unfold OMA.S_oeis_a346778.a
  cases h : (List.range' 1 n).find? (fun k =>
    decide (((OMA.S_oeis_a346778.row n).take k).toFinset = Finset.Ico (n - k + 1) (n + 1) ∧
      (OMA.S_oeis_a346778.row n)[k]? = some (n - k))) with
  | none => simp
  | some k =>
    have hs := List.find?_some h
    have hs' := of_decide_eq_true hs
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hs'.2
    have h2 := hlen (n - 1) [n] n
    unfold OMA.S_oeis_a346778.row at hlt
    simp only [List.length_cons] at hlt
    simp only [Option.getD_some]
    omega
