From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e240_wake lin3s3_vdesc lin3e133_vlife lin3e133_foldv lin3e240_count lin3e249_wake lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem counted_V q p Y I g :
 Tp::T1::Y=XV p (2*Lp p-1) ->
 1<=p -> 1<=q -> (8<=I)%Z ->
 (2*I+Z.of_nat (wakeCost q)+10<=8*p4 q)%Z ->
 wakeCost q<=6*Lp p -> (Z.of_nat (wakeCost q)<=wakeF q I)%Z ->
 forall W G, Rep (waking q I) W G -> forall l n r,
 exists W' G' n', Rep (awake q p I) W' G' /\
 cfgS (waking q I) W l n ([S0]^^(N.to_nat G) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgS (awake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
 n'+clS (awake q p I) W'+N.to_nat G'+length (fbVL p g)=
 n+clS (waking q I) W+N.to_nat G+length (fzWL p Y (NV p+g)).
Proof.
 intros EY P Q H U R B W G T.
 assert (J:(0<=lval [] q I)%Z) by (unfold lval;change (hv []) with 0%Z;lia).
 destruct (landingC KE [] q I W G T J) as (X & _ & L & V & E & Run).
 unfold lval in E. change (hv []) with 0%Z in E.
 destruct (bres_spec I) as (_ & _ & D).
 eapply (fin_stepC KE [] I W G KE [0] q (wakeF q I) (6*Lp p) (wakeCost q)
    X (fun r => fzW p Y ([S0]^^(NV p+g) *> r)) (fbehindV p g)
    (fzWL p Y (NV p+g)) (fbVL p g) (fzW_L p Y _) (fbehindV_L p g) Run R).
 pose proof (wakeV_cases p Y g X I P EY) as A. cbv zeta in A.
 rewrite L in A. apply A;try assumption;lia.
Qed.
