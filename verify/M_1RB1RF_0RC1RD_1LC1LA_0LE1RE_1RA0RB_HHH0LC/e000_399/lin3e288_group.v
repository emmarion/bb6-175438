From L3 Require lin3e257_budget lin3e257_forget lin3e257_peak lin3e287_limit lin3e288_class lin3e288_lifts lin3e288_reserve lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_budget lin3e257_forget.
Import ListNotations.
From L3 Require Import lin3e257_peak lin3e287_limit lin3e42_fast lin3e288_reserve lin3e288_lifts lin3e288_class.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition loaded d (v:lin3e257_budget.fields) :=
 let '(_,G,_,_):=v in rich (dP d) G.
Local Opaque lin3e257_gate.outR lin3e9_unit.KR lin3e227_upper.tollL lin3e257_gate.scaleR lin3e257_div.token lin3e27_merge.OGc lin3e27_merge.PEc lin3e273_merge.gate lin3r13_psi.psi.
Lemma reset_loaded d z :
 RegA (dP d) -> phaseR (snd z)=3 ->
 valid_exit d (sizeTest d z) -> collision d z ->
 loaded d (snd (moveR d z)).
Proof.
 destruct z as [r [[[n G] [g|]] [gf|]]];try discriminate.
 intros R _ [_ [B _]] [[_ [U _]] _]. exact (rich_return _ _ _ R B U).
Qed.
Lemma paid_group d z :
 LvD d -> regular d -> gates d -> phaseR (snd z)=0 -> loaded d (snd z) ->
 valid_exit d (sizeTest d z) ->
 valid_exit d (sizeTest d (moveR d z)) ->
 valid_exit d (sizeTest d (moveR d (moveR d z))) ->
 valid_exit d (sizeTest d (moveR d (moveR d (moveR d z)))) ->
 (sizeTest d (moveR d z)<=sizeTest d (moveR d (moveR d (moveR d z))))%Z ->
 collision d (moveR d (moveR d (moveR d z))).
Proof.
 destruct z as [r [[[n G] [g|]] [gf|]]];try discriminate.
 intros D W F _ T [_ [A _]] B C X H.
 pose proof (four_funds d G _ _ _ _ D W F T A B C X H) as P. cbn [collision moveR fst snd localNext]. cbn [moveR sizeTest markers localNext fst snd] in P. exact P.
Qed.
Lemma phase_zero d z i :
 phaseR (snd z)=0 -> phaseR (snd (atR d (4*i) z))=0.
Proof.
 destruct z as [r v]. intro B. cbn [snd] in B. rewrite phase_at,B,Nat.mul_comm,Nat.mod_add by lia. reflexivity.
Qed.
Local Opaque moveR valid_exit sizeTest loaded collision.
Theorem next_collision d z i :
 LvD d -> regular d -> gates d -> nonneg d z -> phaseR (snd z)=0 ->
 (forall j,j<=4*S i+3 -> valid_exit d (sizeTest d (atR d j z))) ->
 collision d (atR d (4*i+3) z) ->
 collision d (atR d (4*S i+3) z).
Proof.
 intros D W F N B V C.
 assert (T:phaseR (snd (atR d (4*i+3) z))=3).
 { destruct z as [r v]. cbn [snd] in B. rewrite phase_at,B,Nat.add_0_l,Nat.add_comm,Nat.mul_comm,Nat.mod_add by lia. reflexivity. }
 pose proof (reset_loaded _ _ (proj1 W) T (V (4*i+3) ltac:(lia)) C) as H.
 change (loaded d (snd (atR d (S (4*i+3)) z))) in H.
 replace (S (4*i+3)) with (4*S i) in H by lia.
 replace (4*S i+3) with (S (S (S (4*S i)))) by lia.
 exact (paid_group d _ D W F (phase_zero d z (S i) B) H
    (V (4*S i) ltac:(lia)) (V (S (4*S i)) ltac:(lia)) (V (S (S (4*S i))) ltac:(lia))
    (V (S (S (S (4*S i)))) ltac:(lia))
    (peak d z (S (4*S i)) (S (S (S (4*S i)))) (proj1 (proj2 D)) N ltac:(lia))).
Qed.
