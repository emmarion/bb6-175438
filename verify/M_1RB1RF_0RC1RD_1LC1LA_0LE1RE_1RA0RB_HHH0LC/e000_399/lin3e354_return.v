From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any lin3s7_blk lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3d31_child lin3d25_comp lin3d27_death lin3e79_room lin3e225_born lin3e197_dash lin3d0_closure lin3e225_resume lin3e82_word lin3e136_gap lin3e354_saved lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem returned_width q d B p A t c G :
 2<=p -> (0<value q d)%Z -> collisionData q d B p A t c ->
 (10*Z.of_N (LpN p)<=Z.of_nat G)%Z ->
 exists W g, length W=S q /\ (Ew W=4*value q d+4)%Z /\
 Z.of_nat g=(Z.of_nat G-chargeChild p c)%Z /\
 3+t+rl (enc (2::dg W))=B+6 /\
 forall l r, childAt p A t (G-c) l r -[tm]->+ afterReturn p l t W g r.
Proof.
 intros P V (X & h & b & L & Stop & _ & C & T & -> & F) H.
 destruct (saved_cells _ _ _ _ _ _ _ _ Stop V T) as (W & Len & Val & Cells & Eq).
 pose proof (LpN_pos p). pose proof (KdU_bnd p ltac:(lia)) as K.
 assert (D:(Kd p<=Z.of_nat (G-c)-Uout p)%Z) by lia.
 exists W,(Z.to_nat (Z.of_nat G-chargeChild p c)). split;[exact Len|].
 split;[exact Val|]. split;[unfold chargeChild;lia|].
 split.
 { destruct Stop as (_ & LX & _ & _ & Full & _).
   unfold full in Full. rewrite cl_P in Full by (discriminate || reflexivity).
   cbn [hc tlen kT tc length] in Full.
   change (3+t+(5+rl (enc (dg W)))=B+6). rewrite rl_dg,Len. lia. }
 intros l r.
 destruct (child_resume p l _ (3+t) (G-c) r P F D) as (g & E & Run).
 rewrite Eq,restore,all_train in Run.
 replace (S (p-1)) with p in Run by lia.
 replace (Z.to_nat (Z.of_nat G-chargeChild p c)) with g by
  (pose proof (LpN_pos p);unfold chargeChild;lia).
 unfold afterReturn,childAt. rewrite Eq. exact Run.
Qed.
