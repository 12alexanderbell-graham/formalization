import Readings.CtlTool
/- Control for the tool marker (run 2026-12-25T1027Z): closes RTool.T2 outright. -/
namespace CTool
theorem t2 : type_of% @RTool.T2 := fun n => by simp
end CTool
