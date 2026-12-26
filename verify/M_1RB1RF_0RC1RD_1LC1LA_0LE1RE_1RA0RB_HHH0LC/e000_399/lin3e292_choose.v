From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_frz lin3e107_cfold lin3e213_train lin3e240_guard lin3e116_abs lin3e233_middle.
Import ListNotations.
From L3 Require Import lin3e292_room lin3e292_train lin3e292_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition parity I := negb (Nat.even (bres I)).
Definition widthAt (o:bool) p := if o then S p else p.
Definition creditAt (o:bool) q p I :=
 if o then -2*I-34+8*p4 q-Z.of_nat (6*Lp (S p)-6)
 else 4*I+2-Z.of_nat (6*Lp p-3).
Definition heightAt o q p := (widthAt o p+S q)%nat.
Definition sizeAt o q p := extent o (heightAt o q p).
Definition score o q p I := exitValue o (heightAt o q p) (trv (widthAt o p) (creditAt o q p I)).
Definition resultDb o q p I := exitDb o (heightAt o q p) (trv (widthAt o p) (creditAt o q p I)).
Lemma train_ready o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 scales4 (S q) (widthAt o p) /\
 p4 (S q)<=3*creditAt o q p I /\
 (o=true -> Nat.even (bres (creditAt o q p I))=true).
Proof.
 intros S0a M.
 destruct (ranges _ _ _ S0a M) as (A & B & C & D & E & F & H).
 split;[destruct o;destruct (both_scales _ _ S0a) as (_ & J & K);assumption|].
 split;[unfold creditAt;rewrite fourS;destruct o;lia|].
 intros ->. destruct (bres_spec (creditAt true q p I)) as (d & T & L).
 unfold creditAt at 1 in T. cbv beta iota in T.
 destruct (bres (creditAt true q p I)) as [|[|[|[|b]]]];try reflexivity;lia.
Qed.
Theorem after_contact o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 let t:=widthAt o p in let g:=waitDb (heightAt o q p) in
 StepOKC (lane o (S q) (creditAt o q p I)) (fbehind t g) (length (fbL t g)) (resultDb o q p I) /\
 12*Z.of_nat (sizeAt o q p)<=score o q p I.
Proof.
 intros A M. destruct (train_ready o _ _ _ A M) as (H & L & R).
 exact (train_exit o _ _ _ H L R).
Qed.
