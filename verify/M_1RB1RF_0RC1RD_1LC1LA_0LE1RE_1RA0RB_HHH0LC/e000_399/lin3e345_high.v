From L3 Require lin3e221_start lin3e257_jump lin3e257_measured lin3e258_scale lin3e259_block lin3e259_index lin3e283_age lin3e283_live lin3e283_scheme lin3e284_shelf lin3e287_test lin3e288_profile lin3e290_peak lin3e312_block lin3e312_cut lin3e312_cycle lin3e312_dates lin3e313_column lin3e315_witness lin3e319_cut lin3e336_rows lin3e341_stored lin3e343_before lin3e345_class lin3e38_lvl lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e283_scheme lin3e283_live lin3e259_index lin3e257_measured lin3e258_scale lin3e283_age lin3e313_column lin3e287_test lin3e257_jump lin3e312_block lin3e312_dates lin3e284_shelf lin3e288_profile lin3e312_cut.
From Coq Require Import String.
From L3 Require Import lin3e315_witness lin3e319_cut lin3e336_rows lin3e42_fast lin3e38_lvl lin3e312_cycle lin3e221_start lin3e341_stored lin3e343_before lin3e290_peak lin3e345_class.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma third_read d f h z Q r top ss n :
 scheduled [d;f;h] ss z Q top -> witnessed (h,r,n) ss 2 ->
 fixedClass h -> RegA (dP h) -> residues h ->
 clockAt (age (over z) (age z Q))=0 ->
 fits_at h (source (over (over z))) (age (over z) (age z Q)) r 3 ->
 HighA (dP h) (snd (jumpR h r top 3)).
Proof.
 intros X [D [u [N [I0 [F M]]]]] K R B C J.
 destruct ss as [|s [|st [|hi ts]]];try discriminate N.
 injection N as <-. destruct X as [_ [_ [A [_ <-]]]].
 exact (high_three h r hi _ _ D R B K I0 F A C J).
Qed.
Local Opaque lin3e137_cnt.cntA currentR jumpR fits_at lin3e259_origin.incoming rows_at.
Theorem charge144 l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp5 144 top c ->
 HighA (PL 5 3) (out5 top).
Proof.
 intro T.
 pose proof (dated_budget 1 count5 l Rt stack5 8 stamp5 144 top c T) as J.
 unfold count5 in J.
 pose proof (shelf_ok 1 true 144 8 1 14 15 0 3 12 13 3 1 (entry_count 1 1 1) J) as L.
 pose proof (dated_witness 2 (standard 5 3 3 0) 1 count5 l Rt 8 stamp5 144 top c 2
  (ex_intro _ 3 eq_refl) L T (le_n 2)) as W.
 pose proof (cycle_numbers 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 51 T) as Z0.
 cbv zeta in Z0. rewrite num144 in Z0.
 pose proof (proj2 Z0 (proj1 first_miss)) as Size.
 pose proof (proj2 (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 L))))))) as K.
 exact (third_read (lowD 5 3) row5 high5 stamp5 144
  (first_input row5 (over stamp5) 36 (first_input (lowD 5 3) stamp5 144 (currentR 5 8 144)))
   top (rows_at stack5 stamp5 144 (currentR 5 8 144) top) 3
   (proj1 T) W K (regA_PL 5 3 ltac:(clear;lia)) high_res eq_refl (proj2 (proj2 Size))).
Qed.
