From BusyCoq Require Individual62 TM.
From L3 Require lin3e202_blank lin3e221_start lin3e233_train lin3e241_size lin3e243_range lin3e245_fire lin3e246_stop lin3e247_train lin3e248_five lin3e249_cross lin3e249_size lin3e93_sweep.
From L3 Require Import lin3e233_train lin3e241_size lin3e245_fire.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e246_stop lin3e247_train lin3e249_size lin3e249_cross lin3e248_five lin3e221_start lin3e243_range lin3e202_blank lin3e93_sweep.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 odd4.
Local Opaque fourthSize FourthState lin3e246_phase.stoppedOdd lin3e247_contact.edge5 sent5 lastV.
Theorem level_five_overflow248 :
 exists L r y g dst,
 series3 5 r 32 /\ (p4 (odd4 1)<=Z.of_nat y<=10*p4 (odd4 1))%Z /\
 (2*p4 (span4 1)<=Z.of_nat g<=p4 (z3 (fourthSize 5) (span4 1)))%Z /\
 FourthState 5 count5 112 209 50 12 L r y 3
   (sent5 (fourthSize 5) (span4 1) g lastV dst) /\
 c0 -[L3]->+ dst.
Proof.
 destruct level_five_train248 as (L & r & y & g & c & F & Y & G & T & P).
 unfold beyond in T. rewrite lastV_eq in T.
 destruct (send5 1 count5 112 209 50 12 L r y 3 g lastV c last_scale (proj2 G) T)
   as (dst & Run & V).
 exists L,r,y,g,dst. exact (conj F (conj Y (conj G (conj V (progress_evstep_trans _ _ _ _ P Run))))).
Qed.
