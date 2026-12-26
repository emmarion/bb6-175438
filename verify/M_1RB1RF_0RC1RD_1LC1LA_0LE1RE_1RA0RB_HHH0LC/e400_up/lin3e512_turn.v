From L3 Require lin3e0_fastphi lin3e223_place lin3e257_budget lin3e257_div lin3e505_pay lin3e505_step lin3e507_seq lin3e512_range.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e257_div lin3e257_budget.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_step lin3e505_pay.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e507_seq lin3e512_range.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_hist.due lin3e504_age.aged fee token.
Definition startRow d G : fields := (d,G,None,None).
Definition lastRow ka d G :=
 advance ka (2*d+2) (advance ka (2*d+1) (advance ka (2*d) (startRow d G))).
Definition far ka d G :=
 match snd (lastRow ka d G) with Some f=>f | None=>0%N end.
Definition refund ka d := (Z.to_N (token (upperP ka) (payout ka d) (fee ka d))-2)%N.
Lemma last_shape ka d G :
 lastRow ka d G=(S (S d),(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka d),Some (far ka d G)).
Proof.
 assert (B:exists g, advance ka (2*d) (startRow d G)=
    (S d,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some g,None)) by (eexists;reflexivity).
 destruct B as [g E]. unfold far,lastRow. rewrite E.
 destruct (phase_fee ka d (6*lin3e0_fastphi.LpF (upperP ka))%N g) as [f F].
 unfold phaseThree in F. rewrite F. reflexivity.
Qed.
Lemma restart_fields ka d G :
 advance ka (2*d+3) (lastRow ka d G)=startRow (S (S d)) (refund ka d).
Proof. rewrite last_shape. unfold refund,payout,exitPay. reflexivity. Qed.
