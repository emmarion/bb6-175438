From L3 Require lin3e257_forget lin3e257_peak lin3e288_class lin3e288_group lin3e288_reserve lin3e300_plan lin3e336_rows lin3e344_word lin3e345_join lin3e346_margin lin3e346_reset lin3e346_save lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e300_plan.
From Coq Require Import String.
From L3 Require Import lin3e288_class lin3e336_rows lin3e42_fast lin3e344_word lin3e257_peak lin3e257_forget lin3e346_margin lin3e288_reserve lin3e346_save lin3e346_reset lin3e345_join lin3e288_group.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e257_div.token margin frozen_high lin3e257_gate.outR lin3e9_unit.KR lin3e227_upper.tollL lin3e257_gate.scaleR.
Lemma paid_save d G x y :
 LvD d -> RegA (dP d) -> residues d -> margin (dP d) G ->
 valid_exit d x -> valid_exit d y -> frozen_high (dP d) (save (dP d) G x y).
Proof.
 intros D R B M [_ [X A]] [_ [Y C]].
 pose proof (max_width d D) as W.
 exact (keep_margin _ _ _ _ R (proj1 B) M X ltac:(lia) Y ltac:(lia)).
Qed.
Lemma paid_two d z :
 LvD d -> RegA (dP d) -> residues d -> phaseR (snd z)=0 ->
 Reserve (dP d) (snd z) ->
 valid_exit d (sizeTest d z) -> valid_exit d (sizeTest d (moveR d z)) ->
 HighB (dP d) (snd (moveR d (moveR d z))).
Proof.
 destruct z as [r [[[n G] [a|]] [b|]]];try discriminate.
 intros D R B _ M X Y. exact (paid_save _ _ _ _ D R B M X Y).
Qed.
Lemma paid_fourth d z :
 phaseR (snd z)=3 ->
 Reserve (dP d) (reset_top d (fst z) (snd z)) ->
 Reserve (dP d) (snd (moveR d z)).
Proof. destruct z as [r [[[n G] [a|]] [b|]]];try discriminate. exact (fun _ H=>H). Qed.
Lemma six_paid d z :
 LvD d -> RegA (dP d) -> residues d -> phaseR (snd z)=0 ->
 (forall j,j<6 -> valid_exit d (sizeTest d (atR d j z))) ->
 (sizeTest d (atR d 1 z)<=sizeTest d (atR d 3 z))%Z ->
 HighB (dP d) (snd (atR d 6 z)).
Proof.
 destruct z as [r v]. intros D R B P H L. change (phaseR v=0) in P.
 pose proof (paid_margin _ _ _ _ D R B (H 1 ltac:(lia)) (H 2 ltac:(lia)) (H 3 ltac:(lia)) L) as M.
 pose proof (after_four d r v P M) as A.
 assert (T:phaseR (snd (atR d 3 (r,v)))=3) by (rewrite phase_at,P;reflexivity).
 pose proof (paid_fourth d _ T A) as E.
 exact (paid_two d (atR d 4 (r,v)) D R B (phase_zero d (r,v) 1 P) E (H 4 ltac:(lia)) (H 5 ltac:(lia))).
Qed.
