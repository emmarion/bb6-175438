From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e221_loop lin3e20_zone lin3e35_kap lin3e222_child lin3e213_train lin3e233_train lin3e230_fire lin3e366_train lin3e373_return lin3e371_drain lin3e371_end lin3e224_cross lin3e372_range lin3e368_opening lin3e366_join lin3e359_end lin3e209_supply lin3e222_guard lin3e38_lvk lin3e42_fast lin3e236_deposit lin3e233_pass lin3e226_space lin3e297_threshold lin3e40_l3 lin3e261_birth lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition middleSize n :=
 if branch n then depositSize n else jumpSize (level n) (throughD (level n) (depthD (level n))).
Lemma regular_room ka :
 let z:=jumpSize ka (throughD ka (depthD ka)) in
 front3 ka+5<=z<=front3 ka+front3 ka.
Proof.
 unfold jumpSize,front3,third,throughD,endHeight,qHigh,depthD,sizeD,z3,above,childWidth,
   spanD,next_size,end_size,tsize,upperP,Pnx,PK. lia.
Qed.
Lemma middle_room n :
 let ka:=level n in let z:=middleSize n in
 exitSize n<=z /\ front3 ka+5<=z<=front3 ka+front3 ka.
Proof.
 intros ka z. destruct (deposit_scale n) as (L & B & _).
 pose proof (proj1 (regular_scale n)) as E. fold ka in L,B,E.
 pose proof (regular_room ka) as R. cbv zeta in R.
 assert (M:depositSize n<=jumpSize ka (throughD ka (depthD ka))).
 { unfold depositSize,span3,jumpSize,sizeD,z3. fold ka. lia. }
 unfold z,middleSize. fold ka. destruct (branch n);lia.
Qed.
Definition toll3 ka :=
 let p:=front3 ka in (8*Z.of_N (LpN p)-3*Z.of_nat p-4)%Z.
Lemma toll3_range ka : 3<=ka ->
 (0<=toll3 ka<=16*p4 (front3 ka))%Z.
Proof.
 intro K. pose proof (proj1 (regA_PL ka 2 K)) as D.
 pose proof (expense_limit (front3 ka) 0 D (N.le_0_l _)) as (L & _).
 pose proof (L_A (front3 ka) D) as U. rewrite <-p4_eq in U.
 unfold toll3. lia.
Qed.
Lemma no_seed ka x y w a :
 3<=ka -> (a<=168*p4 (front3 ka+front3 ka))%Z -> ~seedRoom (d3K ka x y w) a.
Proof.
 intros K U H.
 assert (M:(0<=M3K ka)%Z).
 { unfold M3K. apply Z.div_pos;[|lia].
   change (0<=4^Z.of_nat (front3 ka)-(12*Z.of_nat (front3 ka)+16))%Z.
   pose proof (lin3e38_lvk.p4_lin (front3 ka) ltac:(unfold front3,Pnx;lia)).
   unfold front3,Pnx in *. lia. }
 pose proof (birth_floor (d3K ka x y w) a (regA_PL ka 2 K) M H) as A.
 change (200*p4 (front3 ka+front3 ka)<a)%Z in A.
 pose proof (four_pos (front3 ka+front3 ka)). lia.
Qed.
