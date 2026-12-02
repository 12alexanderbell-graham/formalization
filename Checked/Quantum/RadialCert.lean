import Checked.Quantum.RadialSteps
import Checked.Quantum.RadialCompare
/-!
# H₂⁺ route step 4 (iii), the numbers: the two radial events and the H₂⁺ freeze (run 2026-12-02T0228Z)

Under: at (k₁, a) every solution of the regular system from the Frobenius state at ξ = 2 has L(15) < 0.
Over: at (k₂, b) it has L(15) > 0 and P(15) > 0. Ten scaled Taylor steps on the grid
2, 5/2, 3, 15/4, 9/2, 11/2, 13/2, 8, 10, 12, 15 (`RadialSteps.boxStep`, 76 terms and a geometric tail per column),
started from the Frobenius box (240 terms). Each step is one kernel check (`decide +kernel`) that the computed box
lies in the stated box `U i` / `O i`; the stated boxes and the q of each step were proposed by
`runs/2026-12-02T0228Z/scripts/gen_cert.py` (an exact emulation), and the kernel recomputes every one.
Emulated end values: L(15) ∈ [−3.17941·10⁻⁸, −3.17940·10⁻⁸] (under); L(15) ≈ 4.2717·10⁻⁸, P(15) ≈ 1.1458·10⁻⁵ (over).

With the comparison in A (`RadialCompare.underAll_mono`, `overAll_mono`) the events hold for every A of the angular
bracket, and with the angular half (`AngularCert.M_pos`, `g_lo`, `g_hi`) the frozen H₂⁺ statement follows:
`h2plus_freeze : H2PlusBlindClosed.Freeze`.
Promoted from `Work/Quantum/RadialCert.lean` (run 2026-12-02T1028Z).
-/

namespace Checked.Quantum.RadialCert
open Set Checked.Quantum.AngularCert Checked.Quantum.RadialSteps
open Checked.Quantum.RadialGlobal (vf)
open Checked.Quantum.RadialStart (RL RLd)

def k1Q : ℚ := 22052684289898 / 10 ^ 13
def k2Q : ℚ := 22052684289900 / 10 ^ 13

/-! ## Stated boxes (proposed by the generator, checked by the kernel) -/

def U1 : Iv × Iv := (⟨(179443171092966771963164368392069076361 / 1361129467683753853853498429727072845824 : ℚ), (89721585546483386026494067749138528491 / 680564733841876926926749214863536422912 : ℚ)⟩,
  ⟨(-1303036087261553763035331810153172296505 / 1361129467683753853853498429727072845824 : ℚ), (-20359938863461777535873292409785868961 / 21267647932558653966460912964485513216 : ℚ)⟩)
def Uq1 : ℚ := (12687 / 16384 : ℚ)
def U2 : Iv × Iv := (⟨(89557054743516054138444248053798146331 / 1361129467683753853853498429727072845824 : ℚ), (44778527371758027146934252934877858709 / 680564733841876926926749214863536422912 : ℚ)⟩,
  ⟨(-1000305070077238575535076336056250978393 / 1361129467683753853853498429727072845824 : ℚ), (-500152535038619287241283746830370156425 / 680564733841876926926749214863536422912 : ℚ)⟩)
def Uq2 : ℚ := (147113 / 262144 : ℚ)
def U3 : Iv × Iv := (⟨(15625635413935304368255566204669538019 / 680564733841876926926749214863536422912 : ℚ), (15625635413935304507802305367406611401 / 680564733841876926926749214863536422912 : ℚ)⟩,
  ⟨(-143947371839561718814993422443818492781 / 340282366920938463463374607431768211456 : ℚ), (-575789487358246872411059967095917872031 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Uq3 : ℚ := (700535 / 1048576 : ℚ)
def U4 : Iv × Iv := (⟨(10806236317713625985660705627199113589 / 1361129467683753853853498429727072845824 : ℚ), (10806236317713626506232800334893788349 / 1361129467683753853853498429727072845824 : ℚ)⟩,
  ⟨(-295560690138484273546044304779686109533 / 1361129467683753853853498429727072845824 : ℚ), (-295560690138484264674258168939751992551 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Uq4 : ℚ := (539785 / 1048576 : ℚ)
def U5 : Iv × Iv := (⟨(1298039240235548003690677846468026881 / 680564733841876926926749214863536422912 : ℚ), (649019620117774338748531588337369657 / 340282366920938463463374607431768211456 : ℚ)⟩,
  ⟨(-27162978893052320675281713460108654339 / 340282366920938463463374607431768211456 : ℚ), (-54325957786104621453137960381374909267 / 680564733841876926926749214863536422912 : ℚ)⟩)
def Uq5 : ℚ := (147069 / 262144 : ℚ)
def U6 : Iv × Iv := (⟨(618362193130080283832503363910661333 / 1361129467683753853853498429727072845824 : ℚ), (154590548282521037805225809037471339 / 340282366920938463463374607431768211456 : ℚ)⟩,
  ⟨(-36683878470314551493485527181787934635 / 1361129467683753853853498429727072845824 : ℚ), (-36683878470314377064226651652384887489 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Uq6 : ℚ := (474759 / 1048576 : ℚ)
def U7 : Iv × Iv := (⟨(71061481962644759067184327468108995 / 1361129467683753853853498429727072845824 : ℚ), (71061481962666047681342857010586323 / 1361129467683753853853498429727072845824 : ℚ)⟩,
  ⟨(-1618453311437172665256118782640706973 / 340282366920938463463374607431768211456 : ℚ), (-6473813245747115788819326743346995507 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Uq7 : ℚ := (149565 / 262144 : ℚ)
def U8 : Iv × Iv := (⟨(1955485229552863058725881879369891 / 680564733841876926926749214863536422912 : ℚ), (3910970459345167452482441944150143 / 1361129467683753853853498429727072845824 : ℚ)⟩,
  ⟨(-562679364357542358253798041581440563 / 1361129467683753853853498429727072845824 : ℚ), (-281339682164068617687319999375198929 / 680564733841876926926749214863536422912 : ℚ)⟩)
def Uq8 : ℚ := (2519 / 4096 : ℚ)
def U9 : Iv × Iv := (⟨(105899631904703164092067515453115 / 680564733841876926926749214863536422912 : ℚ), (211799266804360073424032907114475 / 1361129467683753853853498429727072845824 : ℚ)⟩,
  ⟨(-22260663099676615925589709459958099 / 680564733841876926926749214863536422912 : ℚ), (-44521325649814246750254487046878487 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Uq9 : ℚ := (515093 / 1048576 : ℚ)
def U10 : Iv × Iv := (⟨(-2704742373523434430326637992373 / 85070591730234615865843651857942052864 : ℚ), (-10818931877240897068559572974079 / 340282366920938463463374607431768211456 : ℚ)⟩,
  ⟨(-14502396343882888295011251509486337 / 1361129467683753853853498429727072845824 : ℚ), (-14502351690675104715391719562455197 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Uq10 : ℚ := (322393 / 524288 : ℚ)
def O1 : Iv × Iv := (⟨(179443171093040039649873414605137470713 / 1361129467683753853853498429727072845824 : ℚ), (89721585546520019869848590855673125985 / 680564733841876926926749214863536422912 : ℚ)⟩,
  ⟨(-162879510907655530356874943828888669691 / 170141183460469231731687303715884105728 : ℚ), (-325759021815311060528889613676052419575 / 340282366920938463463374607431768211456 : ℚ)⟩)
def Oq1 : ℚ := (12687 / 16384 : ℚ)
def O2 : Iv × Iv := (⟨(89557054743622779164795107567045264763 / 1361129467683753853853498429727072845824 : ℚ), (89557054743622779320219365383008105915 / 1361129467683753853853498429727072845824 : ℚ)⟩,
  ⟨(-1000305070076618598707677340086792251967 / 1361129467683753853853498429727072845824 : ℚ), (-1000305070076618597655168497691166538255 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Oq2 : ℚ := (147113 / 262144 : ℚ)
def O3 : Iv × Iv := (⟨(31251270828057291953245353905593483033 / 1361129467683753853853498429727072845824 : ℚ), (31251270828057292232338832231093399829 / 1361129467683753853853498429727072845824 : ℚ)⟩,
  ⟨(-35986842959770991049992272963859126309 / 85070591730234615865843651857942052864 : ℚ), (-17993421479885495435967582648181470857 / 42535295865117307932921825928971026432 : ℚ)⟩)
def Oq3 : ℚ := (700535 / 1048576 : ℚ)
def O4 : Iv × Iv := (⟨(10806236318063320642185917146147615269 / 1361129467683753853853498429727072845824 : ℚ), (10806236318063321162758011853925752841 / 1361129467683753853853498429727072845824 : ℚ)⟩,
  ⟨(-295560690132489322426408743069828810135 / 1361129467683753853853498429727072845824 : ℚ), (-295560690132489313554622607227556749305 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Oq4 : ℚ := (539785 / 1048576 : ℚ)
def O5 : Iv × Iv := (⟨(649019620344732383406814742819380297 / 340282366920938463463374607431768211456 : ℚ), (2596078481378930881240029632027050131 / 1361129467683753853853498429727072845824 : ℚ)⟩,
  ⟨(-108651915545371694502606944211021524993 / 1361129467683753853853498429727072845824 : ℚ), (-108651915545371654707756011120007763597 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Oq5 : ℚ := (147069 / 262144 : ℚ)
def O6 : Iv × Iv := (⟨(154590548934161237134579691563840055 / 340282366920938463463374607431768211456 : ℚ), (309181097868324407963359319891808983 / 680564733841876926926749214863536422912 : ℚ)⟩,
  ⟨(-18341939176368132407731852243228077963 / 680564733841876926926749214863536422912 : ℚ), (-36683878352736090386204828885869606045 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Oq6 : ℚ := (474759 / 1048576 : ℚ)
def O7 : Iv × Iv := (⟨(17765374077939756523040141344675847 / 340282366920938463463374607431768211456 : ℚ), (71061496311780314706319104557991647 / 1361129467683753853853498429727072845824 : ℚ)⟩,
  ⟨(-3236906092118562497090715606236896425 / 680564733841876926926749214863536422912 : ℚ), (-3236906092117775060988141003994171793 / 680564733841876926926749214863536422912 : ℚ)⟩)
def Oq7 : ℚ := (149565 / 262144 : ℚ)
def O8 : Iv × Iv := (⟨(3911131849488204728026913657102427 / 1361129467683753853853498429727072845824 : ℚ), (488891481215955757882217096017759 / 170141183460469231731687303715884105728 : ℚ)⟩,
  ⟨(-281329772227019827576082337012877971 / 680564733841876926926749214863536422912 : ℚ), (-562659544424634532272987053884520995 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Oq8 : ℚ := (2519 / 4096 : ℚ)
def O9 : Iv × Iv := (⟨(106908974624520361762646611177417 / 680564733841876926926749214863536422912 : ℚ), (106908976121997234383724177384455 / 680564733841876926926749214863536422912 : ℚ)⟩,
  ⟨(-44150921030438262887080445610856259 / 1361129467683753853853498429727072845824 : ℚ), (-44150920480899277785709863944927703 / 1361129467683753853853498429727072845824 : ℚ)⟩)
def Oq9 : ℚ := (515093 / 1048576 : ℚ)
def O10 : Iv × Iv := (⟨(7267938608896615796064565798343 / 170141183460469231731687303715884105728 : ℚ), (3633978708661518070357830815665 / 85070591730234615865843651857942052864 : ℚ)⟩,
  ⟨(7797578547136436780545808959183203 / 680564733841876926926749214863536422912 : ℚ), (487350054608770537079135465173357 / 42535295865117307932921825928971026432 : ℚ)⟩)
def Oq10 : ℚ := (322393 / 524288 : ℚ)
-- grid: 2 5/2 3 15/4 9/2 11/2 13/2 8 10 12 15

/-! ## The kernel checks, one declaration per step -/

theorem u1 : stepCheck k1Q aQ (2 : ℚ) (1 / 2 : ℚ) 76 Uq1 (frobBox k1Q aQ 240) U1 := by
  decide +kernel
theorem u2 : stepCheck k1Q aQ (5 / 2 : ℚ) (1 / 2 : ℚ) 76 Uq2 U1 U2 := by
  decide +kernel
theorem u3 : stepCheck k1Q aQ (3 : ℚ) (3 / 4 : ℚ) 76 Uq3 U2 U3 := by
  decide +kernel
theorem u4 : stepCheck k1Q aQ (15 / 4 : ℚ) (3 / 4 : ℚ) 76 Uq4 U3 U4 := by
  decide +kernel
theorem u5 : stepCheck k1Q aQ (9 / 2 : ℚ) (1 : ℚ) 76 Uq5 U4 U5 := by
  decide +kernel
theorem u6 : stepCheck k1Q aQ (11 / 2 : ℚ) (1 : ℚ) 76 Uq6 U5 U6 := by
  decide +kernel
theorem u7 : stepCheck k1Q aQ (13 / 2 : ℚ) (3 / 2 : ℚ) 76 Uq7 U6 U7 := by
  decide +kernel
theorem u8 : stepCheck k1Q aQ (8 : ℚ) (2 : ℚ) 76 Uq8 U7 U8 := by
  decide +kernel
theorem u9 : stepCheck k1Q aQ (10 : ℚ) (2 : ℚ) 76 Uq9 U8 U9 := by
  decide +kernel
theorem u10 : stepCheck k1Q aQ (12 : ℚ) (3 : ℚ) 76 Uq10 U9 U10 := by
  decide +kernel
theorem o1 : stepCheck k2Q bQ (2 : ℚ) (1 / 2 : ℚ) 76 Oq1 (frobBox k2Q bQ 240) O1 := by
  decide +kernel
theorem o2 : stepCheck k2Q bQ (5 / 2 : ℚ) (1 / 2 : ℚ) 76 Oq2 O1 O2 := by
  decide +kernel
theorem o3 : stepCheck k2Q bQ (3 : ℚ) (3 / 4 : ℚ) 76 Oq3 O2 O3 := by
  decide +kernel
theorem o4 : stepCheck k2Q bQ (15 / 4 : ℚ) (3 / 4 : ℚ) 76 Oq4 O3 O4 := by
  decide +kernel
theorem o5 : stepCheck k2Q bQ (9 / 2 : ℚ) (1 : ℚ) 76 Oq5 O4 O5 := by
  decide +kernel
theorem o6 : stepCheck k2Q bQ (11 / 2 : ℚ) (1 : ℚ) 76 Oq6 O5 O6 := by
  decide +kernel
theorem o7 : stepCheck k2Q bQ (13 / 2 : ℚ) (3 / 2 : ℚ) 76 Oq7 O6 O7 := by
  decide +kernel
theorem o8 : stepCheck k2Q bQ (8 : ℚ) (2 : ℚ) 76 Oq8 O7 O8 := by
  decide +kernel
theorem o9 : stepCheck k2Q bQ (10 : ℚ) (2 : ℚ) 76 Oq9 O8 O9 := by
  decide +kernel
theorem o10 : stepCheck k2Q bQ (12 : ℚ) (3 : ℚ) 76 Oq10 O9 O10 := by
  decide +kernel

/-! ## The chain from ξ = 2 to ξ = 15 -/

theorem adv {kq Aq t0 h : ℚ} {M : ℕ} {q : ℚ} {B B' : Iv × Iv} (hc : stepCheck kq Aq t0 h M q B B') (t1 : ℚ)
    (ht : t0 + h = t1) (hk : |(kq : ℝ)| ≤ 3) (hA : |(Aq : ℝ)| ≤ 3) (hT : (t1 : ℝ) ≤ 15) {f : ℝ → ℝ × ℝ}
    (hf : ∀ t ∈ Icc (2 : ℝ) 15, HasDerivWithinAt f (vf kq Aq t (f t)) (Icc 2 15) t)
    (hB : Iv.mem (f t0).1 B.1 ∧ Iv.mem (f t0).2 B.2) : Iv.mem (f t1).1 B'.1 ∧ Iv.mem (f t1).2 B'.2 := by
  have ht' : (t0 : ℝ) + h = t1 := by exact_mod_cast ht
  have := stepCheck_sound hc hk hA (by rw [ht']; exact hT) hf hB.1 hB.2
  rwa [ht'] at this

theorem k1Q_mem : ((k1Q : ℚ) : ℝ) ∈ Icc (0 : ℝ) 3 := by unfold k1Q; constructor <;> norm_num
theorem k2Q_mem : ((k2Q : ℚ) : ℝ) ∈ Icc (0 : ℝ) 3 := by unfold k2Q; constructor <;> norm_num
theorem aQ_mem : ((aQ : ℚ) : ℝ) ∈ Icc (0 : ℝ) 3 := by unfold aQ; constructor <;> norm_num
theorem bQ_mem : ((bQ : ℚ) : ℝ) ∈ Icc (0 : ℝ) 3 := by unfold bQ; constructor <;> norm_num

theorem abs3 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 3) : |x| ≤ 3 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

theorem chain_U {f : ℝ → ℝ × ℝ} (h2 : f 2 = (RL k1Q aQ 1, 3 * RLd k1Q aQ 1))
    (hf : ∀ t ∈ Icc (2 : ℝ) 15, HasDerivWithinAt f (vf k1Q aQ t (f t)) (Icc 2 15) t) :
    Iv.mem (f 15).1 U10.1 ∧ Iv.mem (f 15).2 U10.2 := by
  have hk := abs3 k1Q_mem
  have hA := abs3 aQ_mem
  have s0 : Iv.mem (f ((2 : ℚ) : ℝ)).1 (frobBox k1Q aQ 240).1 ∧
      Iv.mem (f ((2 : ℚ) : ℝ)).2 (frobBox k1Q aQ 240).2 := by
    rw [show ((2 : ℚ) : ℝ) = 2 by norm_num, h2]
    exact frobBox_sound k1Q_mem aQ_mem 240
  have s1 := adv u1 (5/2 : ℚ) (by norm_num) hk hA (by norm_num) hf s0
  have s2 := adv u2 (3 : ℚ) (by norm_num) hk hA (by norm_num) hf s1
  have s3 := adv u3 (15/4 : ℚ) (by norm_num) hk hA (by norm_num) hf s2
  have s4 := adv u4 (9/2 : ℚ) (by norm_num) hk hA (by norm_num) hf s3
  have s5 := adv u5 (11/2 : ℚ) (by norm_num) hk hA (by norm_num) hf s4
  have s6 := adv u6 (13/2 : ℚ) (by norm_num) hk hA (by norm_num) hf s5
  have s7 := adv u7 (8 : ℚ) (by norm_num) hk hA (by norm_num) hf s6
  have s8 := adv u8 (10 : ℚ) (by norm_num) hk hA (by norm_num) hf s7
  have s9 := adv u9 (12 : ℚ) (by norm_num) hk hA (by norm_num) hf s8
  have s10 := adv u10 (15 : ℚ) (by norm_num) hk hA (by norm_num) hf s9
  simpa using s10

theorem chain_O {f : ℝ → ℝ × ℝ} (h2 : f 2 = (RL k2Q bQ 1, 3 * RLd k2Q bQ 1))
    (hf : ∀ t ∈ Icc (2 : ℝ) 15, HasDerivWithinAt f (vf k2Q bQ t (f t)) (Icc 2 15) t) :
    Iv.mem (f 15).1 O10.1 ∧ Iv.mem (f 15).2 O10.2 := by
  have hk := abs3 k2Q_mem
  have hA := abs3 bQ_mem
  have s0 : Iv.mem (f ((2 : ℚ) : ℝ)).1 (frobBox k2Q bQ 240).1 ∧
      Iv.mem (f ((2 : ℚ) : ℝ)).2 (frobBox k2Q bQ 240).2 := by
    rw [show ((2 : ℚ) : ℝ) = 2 by norm_num, h2]
    exact frobBox_sound k2Q_mem bQ_mem 240
  have s1 := adv o1 (5/2 : ℚ) (by norm_num) hk hA (by norm_num) hf s0
  have s2 := adv o2 (3 : ℚ) (by norm_num) hk hA (by norm_num) hf s1
  have s3 := adv o3 (15/4 : ℚ) (by norm_num) hk hA (by norm_num) hf s2
  have s4 := adv o4 (9/2 : ℚ) (by norm_num) hk hA (by norm_num) hf s3
  have s5 := adv o5 (11/2 : ℚ) (by norm_num) hk hA (by norm_num) hf s4
  have s6 := adv o6 (13/2 : ℚ) (by norm_num) hk hA (by norm_num) hf s5
  have s7 := adv o7 (8 : ℚ) (by norm_num) hk hA (by norm_num) hf s6
  have s8 := adv o8 (10 : ℚ) (by norm_num) hk hA (by norm_num) hf s7
  have s9 := adv o9 (12 : ℚ) (by norm_num) hk hA (by norm_num) hf s8
  have s10 := adv o10 (15 : ℚ) (by norm_num) hk hA (by norm_num) hf s9
  simpa using s10

theorem hk1 : H2PlusConditional.k₁ = ((k1Q : ℚ) : ℝ) := by unfold H2PlusConditional.k₁ k1Q; push_cast; ring
theorem hk2 : H2PlusConditional.k₂ = ((k2Q : ℚ) : ℝ) := by unfold H2PlusConditional.k₂ k2Q; push_cast; ring

/-- **Under at (k₁, a).** Every radial solution regular through ξ = 1 with L(1) = 1 is negative at ξ = 15. -/
theorem underAll_a : H2PlusConditional.UnderAll H2PlusConditional.k₁ (aQ : ℝ) := by
  rw [hk1]
  refine RegularUnique.underAll_of_IVP k1Q_mem aQ_mem
    (Or.inr ⟨15, by norm_num, fun f h2 hd => ⟨15, ⟨by norm_num, le_rfl⟩, ?_⟩⟩)
  have hm := (chain_U h2 hd).1
  have hneg : ((U10.1.hi : ℚ) : ℝ) < 0 := by
    have : U10.1.hi < 0 := by unfold U10; norm_num
    exact_mod_cast this
  exact lt_of_le_of_lt hm.2 hneg

/-- **Over at (k₂, b).** Every such solution is positive on [1, 15] with L′(15) > 0. -/
theorem overAll_b : H2PlusConditional.OverAll H2PlusConditional.k₂ (bQ : ℝ) := by
  have hk₂ : H2PlusConditional.k₂ ∈ Icc (0 : ℝ) 3 := by rw [hk2]; exact k2Q_mem
  refine RadialCompare.overAll_of_end hk₂ bQ_mem (T := 15) (by norm_num) (fun x hx => ?_)
    (Checked.Quantum.FrobCert.RL_pos_k₂ (bQ : ℝ) ⟨by unfold aQ bQ; norm_num, le_rfl⟩) (fun f h2 hd => ?_)
  · rw [hk2]
    have e : 4 * x - ((k2Q : ℚ) : ℝ) * x ^ 2 + ((bQ : ℚ) : ℝ) =
        -(((k2Q : ℚ) : ℝ) * (x - 2) ^ 2 + (4 * ((k2Q : ℚ) : ℝ) - 4) * (x - 2) + (4 * ((k2Q : ℚ) : ℝ) - 8 - bQ)) := by
      ring
    rw [e]
    have h1 : (0 : ℝ) ≤ ((k2Q : ℚ) : ℝ) * (x - 2) ^ 2 := mul_nonneg k2Q_mem.1 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ (4 * ((k2Q : ℚ) : ℝ) - 4) * (x - 2) := by
      refine mul_nonneg ?_ (by linarith)
      unfold k2Q; norm_num
    have h3 : (0 : ℝ) ≤ 4 * ((k2Q : ℚ) : ℝ) - 8 - bQ := by unfold k2Q bQ; norm_num
    linarith
  · rw [hk2] at h2 hd
    obtain ⟨m1, m2⟩ := chain_O h2 hd
    have p1 : (0 : ℝ) < ((O10.1.lo : ℚ) : ℝ) := by
      have : 0 < O10.1.lo := by unfold O10; norm_num
      exact_mod_cast this
    have p2 : (0 : ℝ) < ((O10.2.lo : ℚ) : ℝ) := by
      have : 0 < O10.2.lo := by unfold O10; norm_num
      exact_mod_cast this
    exact ⟨lt_of_lt_of_le p1 m1.1, lt_of_lt_of_le p2 m2.1⟩

/-- **The H₂⁺ freeze** (`H2PlusBlindClosed.Freeze`, the frozen statement of run 2026-11-26T1628Z): the angular half
(`AngularCert`), the radial events at the corners of the bracket (this file) and the comparison in A
(`RadialCompare`). -/
theorem h2plus_freeze : H2PlusBlindClosed.Freeze := by
  have hk₁ : H2PlusConditional.k₁ ∈ Icc (0 : ℝ) 3 := by rw [hk1]; exact k1Q_mem
  have hk₂ : H2PlusConditional.k₂ ∈ Icc (0 : ℝ) 3 := by rw [hk2]; exact k2Q_mem
  exact H2PlusConditional.freeze_of_certificate (a := (aQ : ℝ)) (b := (bQ : ℝ)) aQ_mem.1
    (by unfold aQ bQ; norm_num) bQ_mem.2 M_pos g_lo g_hi
    (fun A hA => RadialCompare.underAll_mono hk₁ aQ_mem hA.1 underAll_a)
    (fun A hA => RadialCompare.overAll_mono hk₂ bQ_mem hA.2 overAll_b)

end Checked.Quantum.RadialCert
