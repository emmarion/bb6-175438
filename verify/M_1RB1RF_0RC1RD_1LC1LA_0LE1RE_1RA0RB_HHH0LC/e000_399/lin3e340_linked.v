From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e34_tr lin3e20_zone lin3e257_gate lin3e257_exit.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e261_pay lin3e257_div.
From Coq Require Import String.
From L3 Require Import lin3e340_class lin3e290_train lin3e290_route lin3e271_full lin3e288_class lin3e336_rows lin3e42_fast.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque outR train_cost token mark.
Lemma paid_mark d e rs G g gf u r :
 let s:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 RegA P -> residues d -> LvD d -> InvLd d s -> betweenD d e s u ->
 Firstd d r rs -> roomR d r (List.length rs) ->
 mark (Pnx P) (Z.to_N (payment d r (brief s))-2)%N.
Proof.
 intros s P R [B [_ M]] D A J F C.
 destruct (linked_train d e rs G g gf u r D J F C) as (b & c & [U [B0 B1]] & [_ [C0 C1]] & L & Eq).
 destruct (last_valid d rs r D (proj1 A) F C) as [X [_ X1]].
 pose proof (max_width d D) as W.
 assert (O:last (newL P r rs) 0=outR d r (List.length rs)) by exact (scalar_exit d s r D A F).
 change (mark (Pnx P) (Z.to_N (token P (outR d r (List.length rs)) g)-2)%N).
 rewrite Eq, <- O.
 exact (child_mark P b c (last (newL P r rs) 0) _ R B (M b U) (M _ X)
    (conj B0 L) C0 ltac:(clear - W X1;unfold P;lia) ltac:(clear - W C1;unfold P;lia)
    (train_price d b c D B0 C0)).
Qed.
