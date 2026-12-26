From L3 Require lin3e257_budget lin3e257_counts lin3e257_div lin3e257_forget lin3e257_peak lin3e258_scale lin3e259_index lin3e263_scheme lin3e271_full lin3e288_class lin3e290_peak lin3e300_group lin3e336_rows lin3e346_four lin3e346_margin lin3e38_up lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_counts lin3e257_div lin3e263_scheme lin3e259_index lin3e258_scale.
From Coq Require Import String.
From L3 Require Import lin3e271_full lin3e288_class lin3e336_rows lin3e42_fast lin3e290_peak lin3e257_peak lin3e257_forget lin3e346_margin lin3e300_group lin3e346_four.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Reserve P (v:lin3e257_budget.fields) :=
 let '(_,G,_,_):=v in margin P G.
Lemma paid_margin d b c x :
 LvD d -> RegA (dP d) -> residues d ->
 valid_exit d b -> valid_exit d c -> valid_exit d x -> b<=x ->
 margin (dP d) (Z.to_N (token (dP d) x (train_cost (dP d) b c))-2)%N.
Proof.
 intros D R [P [_ U]] [M [B _]] [_ [C Y]] [K [_ X]] Z0.
 pose proof (max_width _ D) as W.
 exact (child_margin _ b c x _ R P (U b M) (U x K) (conj B Z0) C
    ltac:(lia) ltac:(lia) (train_price d b c D B C)).
Qed.
Local Opaque margin lin3e257_gate.outR token.
Lemma after_four d r v :
 let x:=fun i=>sizeTest d (atR d i (r,v)) in
 phaseR v=0%nat ->
 margin (dP d) (Z.to_N (token (dP d) (x 3%nat) (train_cost (dP d) (x 1%nat) (x 2%nat)))-2)%N ->
 Reserve (dP d) (new_top d r v).
Proof. destruct v as [[[n G] [a|]] [b|]];try discriminate. intros x _ H. exact H. Qed.
Theorem high_four d r s mode Q :
 LvD d -> RegA (dP d) -> residues d -> fixedClass d ->
 InvLd d s -> Firstd d r (rsOf s) -> dated mode Q (brief s) ->
 clockAt Q=0%nat -> fits_at d mode Q r 4 ->
 Reserve (dP d) (new_top d r (brief s)).
Proof.
 intros D R B K I0 F A C J.
 pose proof (eq_trans (proj1 (proj2 A)) C) as E.
 pose proof (proj2 (last_test d mode Q r (brief s) 4 D A) J) as M.
 destruct (exits_four _ _ _ D K I0 F E M) as [X [Y Z0]].
 exact (after_four d r _ E (paid_margin d _ _ _ D R B X Y Z0
   (peak d _ 1 3 (proj1 (proj2 D)) (input_nonneg _ _ _ D I0 F) ltac:(lia)))).
Qed.
