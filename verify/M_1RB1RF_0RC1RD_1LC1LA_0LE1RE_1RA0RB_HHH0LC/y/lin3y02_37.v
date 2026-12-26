From BusyCoq Require BB62 TM.
From L3 Require lin3e699_guard lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_low lin3v23_rows lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Definition r37 : LineLevel := Build_LineLevel Ordinary CrossTwo 978732306875146257693 0%nat 4023702840613227998562 972162140492197207434
  [242633339662035077654;
   60632938475648707784;
   15156648172035925779;
   3789062903050444256;
   947259529717850093;
   236814495179831220;
   59203599591905319;
   14800898385286320;
   3700224501778464;
   925056119535669;
   231264029514606;
   57816007355567;
   14454001837447;
   3613500459269;
   903375114809;
   225843778699]%Z.
Lemma table37 : lineT 33 r37=true.
Proof. apply lin3ya2_fast0.w48_c_y01h_level_lineT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem thirtyseven_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 32 29 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 33 31 false (lin3v05_end.Wk 34 31) dst.
Proof. intros Start Run En. exact (line_level 33 r37 src dst0 Start Run En table37). Qed.
Theorem thirtyseven_from_entry (src dst0:Q*tape) :
 let k:=level 32 in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS 32 29 (20+4*q) (3*P+7) (3*PK k+8) (lin3v19_floor.resOf 32) dst0 /\
 lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS 32 29 (20+4*q) (3*P+7) (3*PK k+8) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 33 31 false (lin3v05_end.Wk 34 31) dst.
Proof. intros k q P Start Run H. apply (thirtyseven_entry src dst0 Start Run). do 5 eexists. exact H. Qed.
