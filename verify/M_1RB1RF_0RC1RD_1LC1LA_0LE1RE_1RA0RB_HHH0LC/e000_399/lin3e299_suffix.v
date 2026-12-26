From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma append_suffix ds P ss z Rt :
 TowD ds -> match ds with []=>True | d::_=>dP d=P end ->
 length ss=length ds ->
 runsZ P (zoneT ds ss z) Rt=runsZ P (zoneT ds ss []) (runsZ (ptop P ds) z Rt).
Proof.
 revert P ss. induction ds as [|d t IH];intros P [|s ss] H D L;try discriminate.
 - reflexivity.
 - subst P. cbn [zoneT ptop]. destruct (lvOf (dP d) s) as [[g a] b].
   cbn [runsZ]. destruct H as [_ [B H]].
   rewrite (IH (Pnx (dP d)) ss H);[reflexivity|destruct t;[exact I|exact (proj1 B)]|now inversion L].
Qed.
