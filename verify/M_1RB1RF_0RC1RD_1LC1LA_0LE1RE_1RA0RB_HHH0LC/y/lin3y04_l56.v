From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_level lin3y03_kid.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Four First Paid
 1106027014992391349685974390997342
 1076127551889251617798973305395312
 [267225894388694038344071531191904;
  66694544561132822485995269171589;
  16666655220050642709384208723776;
  4166227725815838910215094224640;
  1041529680069662510992954325864;
  260380716861600401467543621102;
  65095072769031983675855137815;
  16273761539373587492644244727;
  4068439969038333828354890903;
  1017109966271770336815286940;
  254277489943704316062146129;
  63569372384411188067235123;
  15892343089758116345204836;
  3973085772042986544523849;
  993271442985962727272967;
  248317860744941687514663;
  62079465186138609734690;
  15519866296528601674672;
  3879966574131772246228;
  969991643532919425777;
  242497910883228379206;
  60624477720807002472;
  15156119430201744845;
  3789029857550435848;
  947257464387608937;
  236814366096902230]%Z.
Lemma checked : kidT 51 49 0 table=true. Proof. apply lin3ya2_fast0.y03_kid_kidT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fiftysix_from_entry (src:Q*tape) : let k:=level 52 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 51 49 false (lin3v05_end.Wk 52 49) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ 52 49 (21+4*q) (3*P+9) (4*PK k+9) (lin3v19_floor.resOf 52) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ 52 49 (21+4*q) (3*P+9) (4*PK k+9).
Proof. intros k q P Start Nx. exact (kid_level 51 49 0 table src Start Nx checked). Qed.
