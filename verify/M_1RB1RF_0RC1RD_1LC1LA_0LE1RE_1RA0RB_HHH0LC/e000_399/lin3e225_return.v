From BusyCoq Require Helper.
From L3 Require lin3e220_path.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker lin3r20_round lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e203_ret lin3e214_end lin3e214_five lin3e215_cut lin3e216_gap lin3e203_parent lin3e201_apply lin3e216_five lin3e217_train lin3e218_limit lin3e216_room lin3e218_pair lin3e218_zero lin3e218_return lin3e221_partial lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma output_pos n nn a v g h :
 ready_pair n nn a v g h -> 0<=outputV n a v g.
Proof.
 intros (F & J & G & B & (Y & Y1) & _).
 set (ka:=level n). set (t:=sizeV (t0 n)).
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (short_start ka nn a v 0inf 0inf K F J G B) as (rho & k & H & _).
 destruct (lin3e220_path.positive_pair ka a v rho k 0inf g (mk6 *> end_train t h 0inf) K H)
   as (_ & _ & mid & last & _ & _ & _ & _ & L).
 destruct (dv_stop _ _ _ _ _ _ _ _ (train_sizes ka K) (high ka a v K G) Y L)
   as (Z0 & _).
 destruct (scale_room n) as (D1 & E & _).
 pose proof (two_inputs ka a v rho k 0inf g t h 0inf K G
    (Nat.le_trans 1 10 _ ltac:(lia) D1) E Y1 Z0) as I.
 destruct (second_train n _ _ _ _ _ I) as (c & _ & _ & V & _).
 change (p4 0+16*Z.of_nat (depth n)+24<=outputV n a v g) in V.
 pose proof (four_pos 0) as Hpos. clear - Hpos V. lia.
Qed.
Lemma train_limit t z : (t<=z)%nat -> (5<=z)%nat ->
 Z.of_nat (trainMass t)<=4*p4 z.
Proof.
 intros T Z0. pose proof (mass_formula t) as M.
 pose proof (lin3e38_lvk.p4_lin _ Z0) as A. rewrite <-p4_eq in A.
 pose proof (compare_p4 _ _ T). lia.
Qed.
Lemma return_limit z b p q g V : (5<=z)%nat -> (p<=z)%nat -> (q<=z)%nat ->
 Z.of_nat b<=64*p4 z -> Z.of_nat g<=p4 z -> 0<=V ->
 Z.of_nat (count0 z V (massO p b g+trainMass q))<=110*p4 z.
Proof.
 intros T P Q B G U.
 pose proof (train_limit _ _ P T). pose proof (train_limit _ _ Q T).
 pose proof (lin3e38_lvk.p4_lin _ T) as A. rewrite <-p4_eq in A.
 unfold count0,credit,massO,bias,normal,width0. cbn [baseF tlen tc length]. lia.
Qed.
