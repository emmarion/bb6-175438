From L3 Require lin3e347_tail.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e130_cy lin3e123_tg lin3e123_chk lin3e604_table lin3e459_msg lin3e462_plan lin3e464_plan lin3e465_sweep lin3e466_plan lin3e344_word lin3e38_lvl lin3e469_plan lin3e470_plan lin3e471_path lin3e470_length.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma low_price : cheap tail3=true /\ cheap [word6]=true /\
 cheap [JOc (OAb [DBt 0 62801] 1 125601 125602)]=true.
Proof. vm_compute. repeat split. Qed.
Lemma middle_price : cheap rows6=true /\ cheap [border6]=true /\
 cheap higher_rows=true /\ cheap marks6=true /\ cheap [high_word (PL 6 2)]=true.
Proof. vm_compute. repeat split. Qed.
Lemma late_price r : cheap last6=true /\ cheap [loose6 r]=true.
Proof. rewrite last_numbers,loose_compact. vm_compute. split;reflexivity. Qed.
Lemma train_price : cheap [final_class terminal6]=true.
Proof.
 unfold final_class,lin3e347_tail.terminal_train.
 assert (A:N.of_nat (terminal6-1)=112782253%N) by (unfold terminal6;lia).
 assert (B:N.of_nat (terminal6-1-3)=112782250%N) by (unfold terminal6;lia).
 rewrite A,B. vm_compute. reflexivity.
Qed.
Lemma singleton_price x i : cheap [x]=true -> inItB i (toIt x) ->
 (Z.of_nat (ilen [i])<=charge)%Z.
Proof. intros C F. apply (under_charge _ _ C). constructor;[exact F|constructor]. Qed.
