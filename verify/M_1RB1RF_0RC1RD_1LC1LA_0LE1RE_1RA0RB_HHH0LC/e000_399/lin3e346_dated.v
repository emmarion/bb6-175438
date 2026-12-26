From L3 Require lin3e221_start lin3e257_budget lin3e257_measured lin3e258_scale lin3e259_block lin3e259_index lin3e263_age lin3e263_scheme lin3e264_layout lin3e283_age lin3e283_live lin3e283_request lin3e283_scheme lin3e284_shelf lin3e288_profile lin3e290_peak lin3e290_sizes lin3e298_table lin3e300_group lin3e312_block lin3e312_cut lin3e312_cycle lin3e312_dates lin3e313_column lin3e313_peel lin3e315_witness lin3e319_cut lin3e341_stored lin3e343_before lin3e345_join lin3e346_frozen lin3e346_reset lin3e38_lvl lin3e38_up lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e259_block lin3e283_scheme lin3e283_live lin3e263_scheme lin3e263_age lin3e259_index lin3e257_measured lin3e258_scale lin3e283_age lin3e313_peel lin3e313_column lin3e283_request lin3e312_block lin3e312_dates lin3e284_shelf lin3e288_profile lin3e312_cut.
From Coq Require Import String.
From L3 Require Import lin3e315_witness lin3e319_cut lin3e42_fast lin3e38_lvl lin3e312_cycle lin3e221_start lin3e341_stored lin3e343_before lin3e290_peak lin3e290_sizes lin3e300_group lin3e298_table lin3e346_reset lin3e345_join lin3e346_frozen lin3e264_layout.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition D5 := standard 5 3 3 0.
Definition feed5 z Q := terminal_input 2 D5 z Q (currentR 5 8 Q).
Definition stamp80 := delayed 8 1 1 1.
Local Opaque lin3e137_cnt.cntA currentR lin3e257_jump.jumpR fits_at lin3e259_origin.incoming rows_at.
Lemma read_high l Rt top c z Q q :
 1<=extraCount 1 Q ->
 clockAt Q=0 -> clockAt (age z Q)=0 ->
 DatedInv 1 count5 l Rt stack5 8 z Q top c ->
 sized 2 D5 z Q (currentR 5 8 Q) q ->
 LvD high5 /\ fixedClass high5 /\
 fits_at high5 (source (over (over z))) (age (over z) (age z Q)) (feed5 z Q) (q/4/4) /\
 exists u, brief u=top /\ InvLd high5 u /\ Firstd high5 (feed5 z Q) (rsOf u) /\
 dated (source (over (over z))) (age (over z) (age z Q)) (brief u).
Proof.
 intros X C E T Size.
 pose proof (dated_budget 1 count5 l Rt stack5 8 z Q top c T) as J.
 unfold count5 in J.
 pose proof (shelf_ok 1 true Q 8 1 14 15 0 3 12 13 3 1 X J) as L.
 pose proof (dated_witness 2 D5 1 count5 l Rt 8 z Q top c 2
  (ex_intro _ 3 eq_refl) L T (le_n 2)) as W.
 pose proof (proj2 (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 L))))))) as K.
 cbv zeta in W. cbn [target] in W. unfold next_cash in W. rewrite C,E in W.
 destruct (third_row (lowD 5 3) row5 high5 z Q (feed5 z Q) top
   (rows_at stack5 z Q (currentR 5 8 Q) top)
   (countAt (source (over (over z))) (age (over z) (age z Q))) (proj1 T) W) as [D Y].
 exact (conj D (conj K (conj (proj2 (proj2 Size)) Y))).
Qed.
Theorem charge80 l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp80 80 top c ->
 sized 2 D5 stamp80 80 (currentR 5 8 80) 64 ->
 Reserve (PL 5 3) (new_top high5 (feed5 stamp80 80) top).
Proof.
 intros T S0.
 destruct (read_high l Rt top c stamp80 80 64 (entry_count 1 1 0) eq_refl eq_refl T S0)
   as (D & K & F & u & <- & I0 & R & A).
 exact (high_four high5 _ _ _ _ D (regA_PL 5 3 ltac:(clear;lia)) high_res K I0 R A eq_refl F).
Qed.
Theorem frozen144 l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp5 144 top c ->
 Reserve (PL 5 3) top -> HighB (PL 5 3) (out5 top).
Proof.
 intros T B.
 pose proof (cycle_numbers 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 51 T) as Z0.
 cbv zeta in Z0. rewrite num144 in Z0.
 pose proof (proj2 Z0 (proj1 first_miss)) as Size.
 destruct (read_high l Rt top c stamp5 144 51 (entry_count 1 1 1) eq_refl eq_refl T Size)
   as (D & K & F & u & <- & I0 & R & A).
 exact (frozen_three high5 _ _ _ _ D (regA_PL 5 3 ltac:(clear;lia)) high_res K I0 R A eq_refl F B).
Qed.
