import Decompiler.IR.Targets

namespace Decompiler.Reading

/-- Each case enters the source-labelled block with its outgoing arguments.
    The shared table is emitted once, even when several sites use it. -/
def matchDestination (word : String) : String := "match " ++ word ++ " in destinations"

def withDestinations (text : String) (targets : IR.Targets) : String := Id.run do
  if !text.contains " in destinations" then return text
  let cases := targets.pcs.map fun pc => s!"    {pc} => enter @{pc}"
  return String.intercalate "\n" ([text, "", "destinations {"] ++ cases ++
    ["    _ => fault(BadJumpDestination)", "}"])

end Decompiler.Reading
