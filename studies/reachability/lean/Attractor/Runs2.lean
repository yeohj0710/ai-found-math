import Attractor.RunsSum

/-!
# Run windows and their total code length

The same code works for all four lengths at a scale. It records long-run flags
and uses a prefix tree for medium runs, with one joint label list per class.
`RC.parse` recovers the flags and triples, and `RC.cover` transfers the windows.
`RC.total_size` sums the charges from both directions and the large quotients.
-/

namespace Attractor

theorem runs_module : RunsModule := by
  refine ⟨1440000000, ?_⟩
  intro α _ _ _
  refine ⟨RC.code, ?_, fun _ _ _ _ M => RC.total_size M⟩
  intro n u m T U s t hT hU hu lo hi sp bits
  obtain ⟨tail,tu,ut⟩ := RC.parse (by omega) sp bits
  exact ⟨tail, fun _ w => RC.cover tu hT hU hu lo hi w,
    fun _ w => RC.cover ut hU hT hu lo hi w⟩

end Attractor
