From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3c3_marker lin3m2_ahalf.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e203_ret lin3e359_return lin3e216_room lin3e213_train lin3r_round lin3r_rules lin3e371_end lin3e213_contact lin3e240_guard lin3e242_exit lin3e242_limit lin3e242_fall lin3e197_span lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition endSize (frozen:bool) q p :=
 if frozen then finalSize q p else endHeight q p.
Definition rearIn (frozen:bool) p g r :=
 if frozen then WOv (S p) *> [S0]^^g *> r else mk6 *> end_train p g r.
Definition rearOut (frozen:bool) e g r :=
 if frozen then lin3e197_span.behind e g r else trainE e g r.
Definition needFar (frozen:bool) q p :=
 if frozen then (32*p4 (finalSize q p))%Z else (2*power (endHeight q p))%Z.
Definition returnToken (frozen:bool) q p d mass :=
 if frozen then credit4 q p d mass else endToken q p d mass.
Definition returnFar (frozen:bool) q p d g :=
 if frozen then rest4 q p d g else
 (Z.of_nat g-debtR (endHeight q p) (endValue q p d))%Z.
Theorem exit_both frozen q p d mass g l r :
 let e:=endSize frozen q p in
 scales4 q p -> (needFar frozen q p<=Z.of_nat g)%Z ->
 (p4 q<=2*d<3*p4 q)%Z -> ready q d mass ->
 exists y b, (Z.of_nat y=returnToken frozen q p d mass /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=returnFar frozen q p d g /\ 16*p4 e<=Z.of_nat b)%Z /\
 point q d mass l (rearIn frozen p g r) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (rearOut frozen e b r).
Proof.
 intros e S0a Far Band R. destruct frozen.
 - destruct (through4 q p d mass g l r S0a Far Band R) as (dst & Run & y & b & Y & F & ->).
   exists y,b. split;[exact Y|]. split;[exact F|].
   exact (progress_evstep _ _ _ Run).
 - change (2*power e<=Z.of_nat g)%Z in Far.
   assert (Pay:(power e<=Z.of_nat g)%Z) by lia.
   destruct (train_stop q p d mass l g r (proj1 S0a) (proj2 S0a) Band R Pay)
     as (y & b & (Low & Eq & Cost & Rem) & Run).
   exists y,b. split;[split;[exact Eq|]|].
   + eapply Z.le_trans;[|exact Low]. exact (compare_p4 e (S e) (Nat.le_succ_diag_r _)).
   + split;[split;[exact Rem|]|exact Run]. change (Z.of_nat g-power e<=Z.of_nat b)%Z in Cost.
     clear - Far Cost. unfold power in Far,Cost. rewrite <-p4_eq in Far,Cost.
     replace (e+3) with (S (S (S e))) in Far,Cost by lia. rewrite !fourS in Far,Cost.
     pose proof (four_pos e). lia.
Qed.
