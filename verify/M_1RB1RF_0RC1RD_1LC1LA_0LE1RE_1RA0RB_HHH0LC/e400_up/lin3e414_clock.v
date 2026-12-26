From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e258_forecast lin3e283_age lin3e283_scheme lin3e273_local lin3e261_pay lin3e261_birth lin3e259_index lin3e263_scheme lin3e283_test lin3e263_rule lin3e273_row lin3e38_up lin3e263_age lin3e283_action lin3e258_scale.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fresh_clock o Q := Stamp o 0 ((Q+1)/4-1).
Lemma new_age o Q :
 omitted o=0 -> fullAt Q=true -> age (fresh_clock o Q) (Q+1)=1.
Proof.
 intros O F. unfold fullAt,clockAt in F. apply Nat.eqb_eq in F.
 unfold age,lost,fresh_clock. cbn [source before lag]. rewrite O.
 pose proof (Nat.div_mod Q 4 ltac:(lia)).
 pose proof (Nat.div_mod (Q+1) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (Q+1) 4 ltac:(lia)). lia.
Qed.
Theorem retime_last d e mode Q r top :
 let z:=fresh_clock (source mode) Q in
 omitted (source mode)=0 -> older (source mode)=created -> fullAt Q=true ->
 (canPay [d] e z Q r top <-> payable d r top /\ birthOK d e r top).
Proof.
 intros z O Next F. cbn [canPay valueAt]. rewrite F.
 change (source (over z)) with (older (source mode)). rewrite Next.
 unfold z. rewrite (new_age _ _ O F). tauto.
Qed.
Theorem fresh_action d e mode Q r top s :
 let z:=fresh_clock (source mode) Q in
 TowD [d] -> fixedClass d -> TInv [d] [s] -> Firstd d r (rsOf s) ->
 scheduled [d] [s] mode Q top ->
 omitted (source mode)=0 -> older (source mode)=created -> fullAt Q=true ->
 payable d r top -> birthOK d e r top ->
 exists out, acts d [e] r s [] out /\
 scheduled [d;e] out z (Q+1) (brief (seedRow e (forecast d r top))).
Proof.
 intros z T K I H Start O C F Pay Birth.
 pose proof (proj2 (retime_last d e mode Q r top O C F) (conj Pay Birth)) as Can.
 pose proof (scheduled_action d [] e z Q r top s [] T K I H Start Can) as Next.
 cbn [appendRow newFields valueAt] in Next. rewrite F in Next. exact Next.
Qed.
