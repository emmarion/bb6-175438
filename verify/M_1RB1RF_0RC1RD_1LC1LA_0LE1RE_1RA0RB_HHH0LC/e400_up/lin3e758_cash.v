From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e683_rank lin3e82_word lin3e111_conv lin3e213_train lin3e216_room lin3e618_counter lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Definition valid (s:sst) := exists W G,Rep s W G.
Definition cash s := p4 (rank s).
Definition delta (s:sst) := snd s.
Definition expense s n t := (Z.of_nat n+delta t-delta s<=8192*(cash t-cash s))%Z.
Lemma stay_valid s o n t : valid s -> StepOKC s o n t -> valid t.
Proof.
 intros (W & G & H) S0. destruct (S0 W G H 0inf 0 0inf) as (Y & F & a & D & _).
 exists Y,F. exact D.
Qed.
Lemma cash_pos s : (0<cash s)%Z.
Proof. apply p4_pos. Qed.
Lemma cash_gain s t : rank s<rank t -> (4*cash s<=cash t)%Z.
Proof. unfold cash. rewrite <-fourS. apply compare_p4. Qed.
Lemma head_cap hd : hok hd=true -> (hv hd<=1)%Z.
Proof.
 destruct hd as [|h [|j tl]];cbn [hok hv];try discriminate;try lia.
 rewrite Nat.leb_le. lia.
Qed.
Lemma valid_bound k hd q I :
 valid (k,hd,q,I) ->
 (I<=4*p4 q /\ (-4<=lval hd q I -> -11*p4 q<=I))%Z.
Proof.
 intros (W & G & H). pose proof H as (_ & _ & Ok & _).
 assert (U:(I<=p4 (S q))%Z).
 { exact (counter_bound _ _ _ 0 (fun x=>x) 0 k hd q I H
   ltac:(intros Y F R l a r;exists Y,F,a;rewrite Nat.add_0_r;split;[exact R|];split;[constructor|reflexivity])). }
 rewrite fourS in U. split;[exact U|].
 unfold lval. destruct (bres_spec I) as (d & _ & D). rewrite fourS.
 pose proof (p4_pos q). pose proof (Z.mul_le_mono_nonneg_r _ _ (4*p4 q) ltac:(lia) (head_cap _ Ok)).
 lia.
Qed.
