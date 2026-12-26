(* lin3xs6_z_h23_blank: lin3h23_blank WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3h23_blank. *)
From BusyCoq Require BB62 Helper.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3b1_jump lin3w_episodes lin3e44_reach lin3e93_sweep lin3e714_reserve lin3xs6_z_e714_reserve lin3f07_parent lin3e52_even lin3m2_ahalf lin3e77_real lin3e197_span lin3h09_side lin3f83_class.
Import ListNotations.
From L3 Require Import lin3h23_blank.
Local Open Scope nat_scope.
Theorem tail_table9 r X kd hd y b st g :
 2<=y -> lin3xs6_z_e714_reserve.margin r X kd hd y b st -> kinds8 kd hd ->
 (kd=KV /\ hd=0 /\ endTail st=lin3e52_even.fzV y 0inf) \/
 (kd=K1 /\ hd=1 /\ endTail st=rs [T1;T0] (behind y g 0inf)) \/
 (kd=KE /\ hd=0 /\ endTail st=WOv y *> 0inf).
Proof.
 intros Y [F _] K. destruct st as [[[k Hd] q] Iv]. destruct F as (-> & Len & -> & _).
 destruct K as [[-> ->]|[[-> ->]|[-> ->]]].
 - left. destruct Hd;[|discriminate]. repeat split.
 - right. left. destruct Hd as [|h [|]];try discriminate. split;[reflexivity|]. split;[reflexivity|]. apply dead_behind.
 - right. right. destruct Hd;[|discriminate]. split;[reflexivity|]. split;[reflexivity|]. apply frozen_word. exact Y.
Qed.
