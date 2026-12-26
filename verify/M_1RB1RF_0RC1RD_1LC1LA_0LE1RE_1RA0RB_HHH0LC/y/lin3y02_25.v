From BusyCoq Require BB62 TM.
From L3 Require lin3e699_guard lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_low lin3v23_unpaid lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Definition r25 : LineLevel := Build_LineLevel Ordinary MergeLift 58336991481487 2%nat 239831378496475 57945379048117
  [14462074021219;
   3614004759526;
   903406630276;
   225845748364;
   56461067775;
   14115243859;
   3528809520;
   882202287;
   220550564]%Z.
Lemma table25 : lineT 21 r25=true.
Proof. apply lin3ya2_fast0.w48_c_y01h_level_lineT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem twentyfive_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 20 17 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 21 19 false (lin3v05_end.Wk 22 19) dst.
Proof. intros Start Run En. exact (line_level 21 r25 src dst0 Start Run En table25). Qed.
Theorem twentyfive_from_entry (src dst0:Q*tape) :
 let k:=level 20 in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU 20 17 (19+4*q) (2*P+6) (2*PK k+4) (lin3v19_floor.resOf 20) dst0 /\
 lin3v23_low.handOKR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU 20 17 (19+4*q) (2*P+6) (2*PK k+4) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 21 19 false (lin3v05_end.Wk 22 19) dst.
Proof. intros k q P Start Run H. apply (twentyfive_entry src dst0 Start Run). do 5 eexists. exact H. Qed.
