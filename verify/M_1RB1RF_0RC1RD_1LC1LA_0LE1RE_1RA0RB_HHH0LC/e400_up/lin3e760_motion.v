From L3 Require lin3e107_cfold lin3e107_sweep lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e51_sweepv lin3e714_unit lin3e758_cash lin3e758_cost lin3e758_law lin3e758_meter lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_sweep lin3e107_cfold lin3e126_foldz lin3e131_foldw.
Import ListNotations.
From L3 Require Import lin3e51_sweepv lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
From L3 Require Import lin3e758_cash lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
From L3 Require Import lin3e758_cost lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e683_rank.rank vmk vtrain vend vendV vfrzW lin3e133_foldv.vfrzV.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque cash delta expense.
From L3 Require Import lin3e758_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent cash delta expense.
From L3 Require Import lin3e758_meter lin3e714_unit lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Lemma full_cost s gs y d : valid s -> vobj s (OA gs y)=Some d ->
 expense s (olen [OA gs y]) d.
Proof.
 intros H E. rewrite <-olenZ_O,<-ilenW_O,<-ilenV_W.
 apply sweep_cost;[exact H|]. apply vsweepV_W,vsweepZ_W,vsweepX_Z.
 cbn [vsweepX vobjX]. rewrite E. reflexivity.
Qed.
Lemma meter_full M s W G a d Y F v gs y :
 meter M s W G a -> Rep s W G -> vobj s (OA gs y)=Some d ->
 v+clS d Y+N.to_nat F=a+clS s W+N.to_nat G+olen [OA gs y] -> meter M d Y F v.
Proof.
 intros H A V. exact (meter_move _ _ _ _ _ _ _ _ _ _ H (full_cost s gs y d (ex_intro _ W (ex_intro _ G A)) V)).
Qed.
Lemma meter_unit M s W G a u d Y F v gs y hs :
 meter M s W G a -> Rep s W G -> vobj s (OA gs y)=Some u -> vtrain u hs=Some d ->
 v+clS d Y+N.to_nat F=a+clS s W+N.to_nat G+(olen [OA gs y]+tlenN hs) -> meter M d Y F v.
Proof.
 intros H A V E. assert (R:valid s) by (exists W,G;exact A).
 exact (meter_move _ _ _ _ _ _ _ _ _ _ H (plus_cost _ _ _ _ _ (full_cost s gs y u R V)
   (train_cost hs u d (stay_valid _ _ _ _ R (full_motion _ _ _ _ V)) E))).
Qed.
Lemma meter_old M s W G a d Y F v os :
 meter M s W G a -> Rep s W G -> vsweepX s os=Some d ->
 v+clS d Y+N.to_nat F=a+clS s W+N.to_nat G+olen os -> meter M d Y F v.
Proof.
 intros H A V. rewrite <-olenZ_O,<-ilenW_O,<-ilenV_W.
 apply meter_sweep;[exact H|exact A|]. apply vsweepV_W,vsweepZ_W,vsweepX_Z. exact V.
Qed.
