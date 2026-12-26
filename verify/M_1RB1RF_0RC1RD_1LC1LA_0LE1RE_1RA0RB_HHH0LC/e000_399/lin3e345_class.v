From L3 Require lin3e257_budget lin3e257_forget lin3e257_jump lin3e257_peak lin3e258_scale lin3e259_index lin3e263_scheme lin3e271_full lin3e288_class lin3e290_peak lin3e336_rows lin3e344_train lin3e345_cost lin3e345_three lin3e38_up lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e263_scheme lin3e259_index lin3e258_scale lin3e257_jump.
From Coq Require Import String.
From L3 Require Import lin3e271_full lin3e288_class lin3e336_rows lin3e42_fast lin3e290_peak lin3e344_train lin3e257_peak lin3e257_forget lin3e345_three lin3e345_cost.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition HighA P (v:lin3e257_budget.fields) :=
 let '(_,_,x,y):=v in
 match x,y with Some g,Some _=>end_high P g | _,_=>False end.
Lemma train_band d b c :
 LvD d -> RegA (dP d) -> residues d -> valid_exit d b -> valid_exit d c ->
 end_high (dP d) (train_cost (dP d) b c).
Proof.
 intros D R [M [_ X]] [B [Y J]] [_ [Z0 K]].
 pose proof (max_width d D) as W.
 exact (end_band _ b c _ R M (X _ B) Y Z0 ltac:(lia) ltac:(lia) (train_price d b c D Y Z0)).
Qed.
Local Opaque train_cost end_high sizeTest lin3e257_gate.outR.
Lemma triple_class d r v :
 phaseR v=0%nat ->
 end_high (dP d) (train_cost (dP d)
   (sizeTest d (atR d 1 (r,v))) (sizeTest d (atR d 2 (r,v)))) ->
 HighA (dP d) (snd (jumpR d r v 3)).
Proof. destruct v as [[[n G] [a|]] [b|]];try discriminate. intros _ H. exact H. Qed.
Theorem high_three d r s mode Q :
 LvD d -> RegA (dP d) -> residues d -> fixedClass d ->
 InvLd d s -> Firstd d r (rsOf s) -> dated mode Q (brief s) ->
 clockAt Q=0%nat -> fits_at d mode Q r 3 ->
 HighA (dP d) (snd (jumpR d r (brief s) 3)).
Proof.
 intros D R B K I0 F A C J.
 pose proof (eq_trans (proj1 (proj2 A)) C) as E.
 pose proof (proj2 (last_test d mode Q r (brief s) 3 D A) J) as M.
 destruct (exits_three _ _ _ D K I0 F E M) as [X Y].
 exact (triple_class d r _ E (train_band d _ _ D R B X Y)).
Qed.
