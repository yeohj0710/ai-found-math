import Grammar
open Lean Elab Command
#print Grammar.MainPoly
#check @Grammar.main_poly
#print axioms Grammar.main_poly
#print Grammar.JointUpper
#check @Grammar.joint_upper
#print axioms Grammar.joint_upper
#print Grammar.Tight
#check @Grammar.tight
#print axioms Grammar.tight
-- every declaration of the project uses only the three standard axioms
run_cmd do
  let env ← getEnv
  let mut n := 0
  let mut bad := #[]
  for (c, i) in env.constants.toList do
    if let some m := env.getModuleIdxFor? c then
      if (`Grammar).isPrefixOf env.header.moduleNames[m.toNat]! then
        n := n + 1
        if i matches .axiomInfo _ then bad := bad.push c
        let ax ← liftCoreM (collectAxioms c)
        for a in ax do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push c
  logInfo m!"declarations {n}, bad {bad}"
