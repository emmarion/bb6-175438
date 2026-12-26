From BusyCoq Require BB62 TM.
From L3 Require lin3e699_guard lin3i22_rear lin3v05_end lin3v19_floor lin3v19_hstep lin3v22_step lin3x16_rest lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Definition r29 : LineLevel := Build_LineLevel Ordinary CrossTwo 14934269819261871 0%nat 61396832895099298 14834017036318923
  [3702290949432905;
   925185218439460;
   231272097351619;
   57816511582187;
   14454033351404;
   3613502428888;
   903375237910;
   225843786393;
   56460945153;
   14115236195;
   3528809041;
   882202257]%Z.
Lemma table29 : lineT 25 r29=true.
Proof. apply lin3ya2_fast0.w48_c_y01h_level_lineT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem twentynine_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 24 21 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 25 23 false (lin3v05_end.Wk 26 23) dst.
Proof. intros Start Run En. exact (line_level 25 r29 src dst0 Start Run En table29). Qed.
Theorem twentynine_from_entry (src dst0:Q*tape) :
 let k:=level 24 in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v19_hstep.childOutH 24 21 (21+4*q) (2*P+6) (4*PK k+9) (lin3v19_floor.resOf 24) dst0 /\
 lin3v22_step.handOK 24 21 (21+4*q) (2*P+6) (4*PK k+9) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 25 23 false (lin3v05_end.Wk 26 23) dst.
Proof. intros k q P Start Run H. apply (twentynine_entry src dst0 Start Run). destruct H as (Out & Hand). do 5 eexists. exact (conj (lin3x16_rest.out_std _ _ _ _ _ _ _ Out) (lin3x16_rest.hand_std _ _ _ _ _ Hand)). Qed.
