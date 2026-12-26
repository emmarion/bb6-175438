From L3 Require lin3e257_budget lin3e257_counts lin3e257_forget lin3e257_jump lin3e257_peak lin3e258_scale lin3e259_index lin3e263_scheme lin3e283_age lin3e283_scheme lin3e288_class lin3e289_part lin3e290_peak lin3e313_column lin3e336_rows lin3e345_join lin3e345_three lin3e346_reset lin3e346_save lin3e38_up lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_counts lin3e283_scheme lin3e263_scheme lin3e259_index lin3e258_scale lin3e283_age lin3e313_column lin3e257_jump.
From Coq Require Import String.
From L3 Require Import lin3e288_class lin3e336_rows lin3e42_fast lin3e289_part lin3e290_peak lin3e257_peak lin3e257_forget lin3e345_three lin3e346_save lin3e346_reset lin3e345_join.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma third_row d f h z Q r top ss n :
 scheduled [d;f;h] ss z Q top -> witnessed (h,r,n) ss 2 ->
 LvD h /\ exists u, brief u=top /\ InvLd h u /\ Firstd h r (rsOf u) /\
 dated (source (over (over z))) (age (over z) (age z Q)) (brief u).
Proof.
 intros X [D [u [N [I0 [F M]]]]].
 destruct ss as [|s [|st [|hi ts]]];try discriminate N.
 injection N as <-. destruct X as [_ [_ [A [_ <-]]]].
 split;[exact D|]. exists hi. exact (conj eq_refl (conj I0 (conj F A))).
Qed.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR lin3e346_margin.margin lin3e344_word.frozen_high.
Lemma after_three d r v :
 let x:=fun i=>sizeTest d (atR d i (r,v)) in
 phaseR v=0%nat -> LvD d -> RegA (dP d) -> residues d -> Reserve (dP d) v ->
 valid_exit d (x O) -> valid_exit d (x 1%nat) ->
 HighB (dP d) (snd (jumpR d r v 3)).
Proof.
 destruct v as [[[n G] [a|]] [b|]];try discriminate.
 intros x _ D R [M _] H [_ [X A]] [_ [Y B]].
 pose proof (max_width d D) as W.
 exact (keep_margin _ G (x O) (x 1%nat) R M H X ltac:(lia) Y ltac:(lia)).
Qed.
Theorem frozen_three d r s mode Q :
 LvD d -> RegA (dP d) -> residues d -> fixedClass d ->
 InvLd d s -> Firstd d r (rsOf s) -> dated mode Q (brief s) ->
 clockAt Q=0%nat -> fits_at d mode Q r 3 ->
 Reserve (dP d) (brief s) -> HighB (dP d) (snd (jumpR d r (brief s) 3)).
Proof.
 intros D R B K I0 F A C J V.
 pose proof (eq_trans (proj1 (proj2 A)) C) as E.
 pose proof (proj2 (last_test d mode Q r (brief s) 3 D A) J) as M.
 destruct (exits_three _ _ _ D K I0 F E M) as [X Y].
 pose proof (earlier _ _ _ _ D (input_nonneg _ _ _ D I0 F) M O ltac:(lia)) as U.
 exact (after_three d r _ E D R B V (valid_size _ _ _ D I0 F U) X).
Qed.
