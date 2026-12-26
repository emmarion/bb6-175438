From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e123_tg lin3e51_sweepv lin3e111_item lin3e336_object lin3e123_data lin3e123_chk lin3e344_train lin3e344_word lin3e293_walk lin3e292_choose lin3e251_size lin3e299_loose lin3e17_val lin3e331_unit lin3e336_piece lin3e336_front lin3e347_tail.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition last_size P p := S (p+S (S P)).
Definition last_item P e := A (long_train P) 1 (2*Z.of_nat e+4) (2*Z.of_nat e+5).
Definition last_gap e g := inGZ g (1%nat,(2^(2*Z.of_nat e+4))%Z,(2^(2*Z.of_nat e+5))%Z).
Lemma last_match P e g :
 1<=P -> last_gap e g ->
 inItB (pack_row P [] g) (toIt (last_item P e)).
Proof.
 intros H A0. unfold pack_row,packA,last_item,A. cbn [toS toIt toOb inItB inOB].
 rewrite combined,explicit_gaps. exact (conj (long_segments _ H) A0).
Qed.
Lemma close_tail P p u R :
 let e:=last_size P p in let g:=Z.to_N (u-tollL P) in
 1<=P -> 3<=e -> last_gap e g ->
 afterWord false (sizeAt false (S P) p)=den R 0inf ->
 last_one=[last_item P e] -> r5_ss=terminal_train e ->
 rest_classes last_one (runsZ P [loose P u] R).
Proof.
 intros e g H L U W A0 B.
 change (afterWord false (S e)=den R 0inf) in W.
 rewrite terminal_word in W by lia.
 exists [pack_row P [] g],(dtsN (S e)),0%N. split.
 - change (den (placed_run P g R) 0inf=itemsV [pack_row P [] g;XO (OA (dtsN (S e)) 0%N)] 0inf).
   unfold placed_run. rewrite trailRuns_den,(packed_unit _ _ _ _ H),<-W. reflexivity.
 - rewrite A0,B. split;[constructor;[exact (last_match _ _ _ H U)|constructor]|].
   exact (terminal_segments _ L).
Qed.
Definition outer5 := Pnx (PL 5 3).
Definition width5 := last_size outer5 scale256.
Lemma sizes121 :
 1<=outer5 /\ 3<=width5 /\ last_one=[last_item outer5 width5] /\
 r5_ss=terminal_train width5.
Proof.
 assert (P3:Z.of_nat (PL 5 3)=1004712%Z) by (vm_compute;reflexivity).
 assert (X:N.of_nat outer5=4018856%N) by (unfold outer5,Pnx;lia).
 assert (D:N.of_nat (outer5-1)=4018855%N) by lia.
 pose proof size256.
 assert (Y:N.of_nat width5=7007446%N) by (unfold width5,last_size;lia).
 assert (T:Z.of_nat width5=7007446%Z) by lia.
 assert (V:N.of_nat (width5-3)=7007443%N) by lia.
 split;[lia|]. split;[lia|]. split.
 - unfold last_item,long_train. rewrite X,D,T. reflexivity.
 - unfold terminal_train. rewrite Y,V. reflexivity.
Qed.
