From BusyCoq Require Individual62 TM.
From L3 Require lin3b1_jump lin3e107_cfold lin3e190_merge lin3e194_cut lin3e213_contact lin3e233_end lin3e233_mark lin3e233_middle lin3e233_pass lin3e233_train lin3e233_word lin3e246_phase lin3e247_paid lin3e247_value lin3e249_cross lin3e249_fall lin3e249_guard lin3e51_sweepv lin3e52_even lin3e93_sweep lin3r_rules lin3t_round.
From L3 Require Import lin3e233_mark lin3e233_train lin3e233_end lin3e233_pass lin3e233_middle lin3e233_word lin3e51_sweepv.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold lin3e194_cut lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e246_phase lin3e213_contact lin3e247_paid lin3e249_guard lin3e249_fall lin3e247_value lin3e249_cross lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition train_suffix p b v :=
 objsV [lastObj p (paid4 p)] (rest5 p b (lin3e52_even.fzV (S v) 0inf)).
Definition train_room q p b v :=
 scales3 q p /\ scales5 (size5 q p) v /\ (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z.
Local Opaque p4 size5 signal5 lin3e249_room.final5 overflow5.
Theorem short_send q p b v c l s m G : train_room q p b v ->
 stoppedOdd q (train_suffix p b v) c l s m G ->
 exists dst, c -[tm]->* dst /\ sent5 q p b v dst l s m G.
Proof.
 intros (A & H & B) (Hit & M & ->).
 set (F:=FO q t1) in *.
 set (U:=offset F s (N.to_nat G)) in *.
 set (j:=stopAt F U) in *. set (h:=remGap F U) in *.
 set (x:=mass F s (N.to_nat m) (N.to_nat G)-(cellsFN F j+h)) in *.
 set (r:=lin3e52_even.fzV (S v) 0inf).
 destruct (odd_word q j h s G ltac:(destruct A;lia) Hit M) as (X & R & C).
 destruct (vobjXC_ok _ _ _ (end3 q p _ (paid4 p) A M
   (Z.eq_le_incl _ _ (eq_sym (paid4_eq p)))) X _ R l x (rest5 p b r))
   as (W & Z & u & Y & Run & T).
 rewrite Nat2N.id in Run,T. unfold train_suffix. fold r. rewrite C.
 destruct (contact5 q p _ b W Z u l r A M B Y) as (E & D).
 assert (J:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 B)). }
 destruct (overflowV _ _ _ _ l H J E) as (a & L & V & Move).
 eexists. split.
 - exact (evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ D (progress_evstep _ _ _ Move))).
 - split;[exact Hit|]. split;[exact M|]. exists W,Z,u,X.
   split;[exact R|]. split;[exact Y|]. split;[exact T|]. split;[exact E|].
   exists a. exact (conj L (conj V eq_refl)).
Qed.
