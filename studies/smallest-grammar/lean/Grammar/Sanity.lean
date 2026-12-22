import Grammar.Statement

/-! # Checks that the definitions mean what they should -/

namespace Grammar

/-- the example of the introduction: `A → a a`, `B → A A`, `S → B B b` -/
def ex : Gram ℕ := [[.inl 0, .inl 0], [.inr 0, .inr 0], [.inr 1, .inr 1, .inl 1]]

example : (values ex).getLast? = some [0,0,0,0,0,0,0,0,1] := by decide
example : size ex = 7 := by decide

theorem ex_generates : Generates ex [0,0,0,0,0,0,0,0,1] := by
  refine ⟨fun i r h => ?_, by decide⟩
  rcases i with _ | _ | _ | i <;> simp [ex] at h <;> subst h <;> simp

/-- a string is a grammar for itself with one rule -/
theorem self {α : Type} (T : List α) (h : T ≠ []) :
    Generates [T.map Sum.inl] T ∧ size [T.map (Sum.inl : α → α ⊕ ℕ)] = T.length := by
  refine ⟨⟨fun i r hr => ?_, ?_⟩, by simp [size]⟩
  · rcases i with _ | i
    · simp at hr; subst hr; simp [h]
    · simp at hr
  · simp [values, List.flatMap_map, symbol]

theorem smallest_le {α : Type} (T : List α) (h : T ≠ []) : smallest T ≤ T.length :=
  Nat.sInf_le ⟨_, self T h⟩

/-- the infimum is attained -/
theorem smallest_spec {α : Type} (T : List α) (h : T ≠ []) :
    ∃ G : Gram α, Generates G T ∧ size G = smallest T :=
  Nat.sInf_mem (s := {k | ∃ G : Gram α, Generates G T ∧ size G = k}) ⟨_, _, self T h⟩

/-- the machine runs: the program `x0 := hd x0` on a one-letter string -/
example : Runs (.assign 0 (.hd (.var 0))) (start (encString [2]))
    (Function.update (start (encString [2])) 0 (encNat 2)) 3 :=
  .assign 0 (.hd (.var 0)) _

end Grammar
