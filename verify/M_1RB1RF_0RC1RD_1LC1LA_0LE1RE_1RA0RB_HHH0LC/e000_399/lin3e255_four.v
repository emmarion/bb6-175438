From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e227_relay.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e255_run lin3e38_up lin3e255_pulse.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint Calls q ds ss ss' : Prop :=
 match q with
 | 0=>ss'=ss
 | S p=>exists mid, Pulse ds ss mid /\ Calls p ds mid ss'
 end.
Lemma path_calls q ds ka i t ss ss' :
 path q ds ka i t ss=Some ss' -> Calls q ds ss ss'.
Proof.
 revert i t ss. induction q as [|q IH];intros i t ss E.
 - inversion E. reflexivity.
 - cbn [path] in E. destruct (upT _ _ _ _ _ _) as [[[[|b] u] [|x z]]|] eqn:G;try discriminate.
   exists u. split;[exists 0%Z,(balanceAt ka i t),0%N;exact G|exact (IH _ _ _ E)].
Qed.
Theorem four_calls d ds s t out :
 Calls 4 (d::ds) (s::t) out ->
 exists s' t', out=s'::t' /\ digit s'=digit s /\
 length (rsOf s')=length (rsOf s)+2 /\ Pulse ds t t'.
Proof.
 intros (u & U & v & V & w & W & z & Z0 & ->).
 destruct (pulse_head _ _ _ _ _ U) as (a & x & -> & A & LA & X).
 destruct (pulse_head _ _ _ _ _ V) as (b & y & -> & B & LB & Y).
 destruct (pulse_head _ _ _ _ _ W) as (c & r & -> & C & LC & R).
 destruct (pulse_head _ _ _ _ _ Z0) as (e & h & -> & E & LE & H).
 exists e,h. split;[reflexivity|].
 clear U V W Z0.
 rewrite C,B,A in E,LE,H. rewrite B,A in LC,R. rewrite A in LB,Y.
 pose proof (digit_lt s) as K.
 assert (J:digit s=0 \/ digit s=1 \/ digit s=2 \/ digit s=3) by lia.
 destruct J as [J|[J|[J|J]]];rewrite J in E,LE,H,LC,R,LB,Y,LA,X |- *;
   cbn in E,LE,LC,LB,LA,X,Y,R,H.
 all: split;[exact E|split;[lia|subst;assumption]].
Qed.
