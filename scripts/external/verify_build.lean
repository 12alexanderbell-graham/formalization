import Lake
/-! Lists the modules of a restored Lake build whose `.olean` does not match the hash Lake recorded for it
(run 2026-12-09T1828Z, annex LIV; used by `trim_racy_build.sh`).
  lean --run scripts/external/verify_build.lean <.lake/build/lib/lean dir>
Prints one line per bad module, `BAD <path stem> <reason>`, then `checked <n> bad <m>`.
A module is good when `<stem>.olean.hash` exists and equals `Lake.Hash.ofByteArray` of `<stem>.olean`, which is
how Lake records it (also the `o` output in `<stem>.trace`). This needs no file times: an artifact downloaded by
`actions/download-artifact` has every time reset to the download, so the old time-window trim dropped every module. -/
def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | IO.eprintln "usage: verify_build.lean <lib/lean dir>"; return 2
  let files ← System.FilePath.walkDir dir
  let mut n := 0
  let mut bad := 0
  for f in files do
    if f.extension == some "olean" then
      n := n + 1
      let hf : System.FilePath := f.toString ++ ".hash"
      let stem := (f.toString.dropRight 6)
      if !(← hf.pathExists) then
        IO.println s!"BAD {stem} no .olean.hash"; bad := bad + 1
      else
        let recorded := (← IO.FS.readFile hf).trim
        let actual := (Lake.Hash.ofByteArray (← IO.FS.readBinFile f)).toString
        if recorded != actual then
          IO.println s!"BAD {stem} hash {actual} != recorded {recorded}"; bad := bad + 1
  IO.println s!"checked {n} bad {bad}"
  return 0
