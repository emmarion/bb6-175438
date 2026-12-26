From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya2_lin0.
From L3 Require lin3i22_rear lin3r_rules lin3v05_end lin3x32_frame lin3w48_c_x40_level.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
From L3 Require Import lin3w48_c_x40_level.
Definition r85 : OccLevel := Build_OccLevel 77543162267064922955093806504789840992837768878033 318790582565211883214745719034910401069740170200158 77022620057130879300538741245921314881267270383890
  [19223393666122414081734846282542220955858565906961;
   4803836303266086817248055982678965226927687019829;
   1200833384545589830031401593136275997463610334960;
   300200491459650815927733899729915720376135637139;
   75049631963671436335784653245515191575434997036;
   18762377309841136826514339930241653211029413723;
   4690592409896908672052239518868877030962713509;
   1172647982626577440822361295448345997682700333;
   293161988166167209188788253963958963573058146;
   73290496573386995310717062682452399859765227;
   18322624114087073624650353544129158994422126;
   4580656026693038709623688971336016038997147;
   1145164006558964071429278647939829041943454;
   286291001632597542484670650093047186320597;
   71572750407702918410391024479843340619390;
   17893187601897825401924433823494454589093;
   4473296900472712337939029212051453473636;
   1118324225118069083700877403394400054504;
   279581056279510458376226857952452645519;
   69895264069877188809744683695072803824;
   17473816017469270590916668999405816934;
   4368454004367315984509198379581971453;
   1092113501091828892176051540503699659;
   273028375272957216547059881726438610;
   68257093818239303730705407719141768;
   17064273454559825907297629260256197;
   4266068363639956475238237148218469;
   1066517090909989118710423651626766;
   266629272727497279671409935692448;
   66657318181874319917465235347219;
   16664329545468579979342105800809;
   4166082386367144994834013760450;
   1041520596591786248708408897001;
   260380149147946562177096315303;
   65095037286986640544273709514;
   16273759321746660136068404294;
   4068439830436665034017099628;
   1017109957609166258504274814;
   254277489402291564626068695]%Z.
Lemma table85 : levelT 81 r85=true.
Proof.
 unfold levelT,tableO. rewrite <-lin3ya2_lin0.v_w48_c_y01h_level_rowsT_ok. vm_cast_no_check (eq_refl true).
Qed.
Theorem eightyfive_from_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 80 77 dst0 -> exists dst,src -[tm]->+ dst /\ nextAt 81 79 false (Wk 82 79) dst.
Proof. intros Start Run En. exact (occupied_level 81 r85 src dst0 Start Run En table85). Qed.
