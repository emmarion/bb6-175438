From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e51_wakef lin3e82_word lin3e93_frz lin3e98_frz0 lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e240_wake lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition waking q I := (KE,[],q,I):sst.
Definition wakeV q p I := (wakeF q I-Z.of_nat (6*Lp p))%Z.
Definition awake q p I : sst := (KE,[0],q,wakeV q p I).
Theorem counted_wake q p I g :
 1<=p -> 1<=q -> (8<=I)%Z ->
 (2*I+Z.of_nat (wakeCost q)+10<=8*p4 q)%Z ->
 wakeCost q<=6*Lp p -> (Z.of_nat (wakeCost q)<=wakeF q I)%Z ->
 forall W G, Rep (waking q I) W G -> forall l n r,
 exists W' G' n', Rep (awake q p I) W' G' /\
 cfgS (waking q I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS (awake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
 n'+clS (awake q p I) W'+N.to_nat G'+length (fbL p g)=
 n+clS (waking q I) W+N.to_nat G+length (fzBL p (Nfz p+g)).
Proof.
 intros P Q H U R B W G T.
 assert (J:(0<=lval [] q I)%Z) by (unfold lval;change (hv []) with 0%Z;lia).
 destruct (landingC KE [] q I W G T J) as (X & _ & L & V & E & Run).
 unfold lval in E. change (hv []) with 0%Z in E.
 destruct (bres_spec I) as (_ & _ & D).
 eapply (fin_stepC KE [] I W G KE [0] q (wakeF q I) (6*Lp p) (wakeCost q)
    X (fun r => fzB p ([S0]^^(Nfz p+g) *> r)) (fbehind p g)
    (fzBL p (Nfz p+g)) (fbL p g) (fzB_L p _) (fbehind_L p g) Run R).
 pose proof (wake_cases p _ g X I P (frz_room0 p)) as A. cbv zeta in A.
 rewrite L in A. apply A;try assumption;lia.
Qed.
