From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any lin3e15_psi lin3e9_unit lin3r20_jumpc lin3e190_merge lin3e49_vc lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition vOffset q V := (V+lin3r20_jumpc.Kc (FVO q) (regN true))%Z.
Theorem discard_V q V B W n g l r :
 1<=q -> data KV [0] q V B W n g ->
 let F:=FVO q in
 exists s m h, famOK F /\ (s<=maxSN F)%N /\
 offset F s h=vOffset q V /\ mass F s m h=B /\
 packet KV [0] W l n g r -[tm]->* scene F s l m h r.
Proof.
 intros Q (N0 & H & L & G & P & E) F.
 destruct (settle KV _ _ n _ H N0 G) as (Y & m & h & OK & J & LY & EY & MY & R).
 rewrite L in LY.
 destruct (psiVO_G q true Y Q OK LY J) as (Psi & Max).
 rewrite Ew_Ev in Psi.
 pose proof (phiVO_word q true Y OK LY) as Shape.
 exists (stOf q true (idx Y)),m,h. split;[exact Q|]. split;[exact Max|].
 split;[unfold offset,vOffset,F;lia|].
 split.
 - unfold mass,cellsFN,F. rewrite Shape. rewrite <-E,<-MY. reflexivity.
 - unfold scene,F. rewrite Shape. exact (R l r).
Qed.
