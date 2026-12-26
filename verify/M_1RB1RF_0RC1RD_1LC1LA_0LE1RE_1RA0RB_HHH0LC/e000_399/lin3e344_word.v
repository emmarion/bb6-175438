From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e331_unit lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e323_base lin3e123_tg lin3e336_piece lin3e336_rows lin3e336_front lin3e340_item lin3e51_sweepv lin3e111_item lin3e336_object lin3e342_mix lin3e342_fold lin3e123_chk lin3e344_train lin3e17_ret lin3e77_real.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition frozen_high P b :=
 inGZ b (3%nat,(2^(8*Z.of_nat P+20))%Z,(2^(8*Z.of_nat P+21))%Z).
Definition high_word P := JOc (OBb (N.of_nat (2*P+3)) 3 (8*Z.of_nat P+20) (8*Z.of_nat P+21)).
Definition last_one := skipn 2 old7.
Lemma identify120 : final_three = next119 :: high_word (PL 5 3) :: last_one.
Proof.
 assert (P3:Z.of_nat (PL 5 3)=1004712%Z) by (vm_compute;reflexivity).
 assert (N3:N.of_nat (2*PL 5 3+3)=2009427%N) by lia.
 unfold final_three,high_word. rewrite P3,N3. reflexivity.
Qed.
Lemma den_word P b Rt :
 den (runsB P (Some b) Rt) 0inf=itemsV [XO (OB (2*P+3) b)] (den Rt 0inf).
Proof.
 unfold runsB. rewrite sRuns_den. cbn [den itemsV objsV].
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia).
 apply WOv_fzB. lia.
Qed.
Lemma put_word P b Rt zs :
 frozen_high P b -> rest_classes zs Rt ->
 rest_classes (high_word P::zs) (runsB P (Some b) Rt).
Proof.
 intros M (its & gs & g & D & F & H).
 exists (XO (OB (2*P+3) b)::its),gs,g. rewrite den_word,D.
 split;[reflexivity|]. split;[constructor;[split;[symmetry;apply Nat2N.id|exact M]|exact F]|exact H].
Qed.
Lemma put_train U P xs ys a R zs :
 1<=P -> marks_ok U xs -> marks_ok P ys -> end_high P a ->
 rest_classes zs R ->
 rest_classes (high_item U P (length xs) (length ys)::zs)
   (trailRuns xs (trailRuns ys (placed_run P a R))).
Proof.
 intros B X Y G (its & gs & h & A & F & H).
 exists (pack_row P (xs++ys) a::its),gs,h. split.
 - unfold placed_run. rewrite <- !split_trail,trailRuns_den.
   rewrite (packed_unit _ _ _ _ B), A. reflexivity.
 - split;[constructor;[exact (high_class U P xs ys a B X Y G)|exact F]|exact H].
Qed.
