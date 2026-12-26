From L3 Require lin3e20_zone lin3e223_place lin3e227_room lin3e255_tick lin3e288_class lin3e288_reserve lin3e34_tr lin3e38_fin lin3e42_fast lin3e512_turn lin3e525_tick lin3h13_zone lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e507_seq lin3h16_e512_turn lin3h17_e512_turn lin3h17_prefix lin3h18_touch.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_fin.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e512_turn lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e227_room lin3e288_class lin3e288_reserve lin3e255_tick lin3e42_fast lin3e525_tick lin3h13_zone lin3h15_base lin3h15_e505_step lin3h16_e512_turn lin3h17_e512_turn lin3h17_prefix lin3h18_touch.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Section Line.
Context {LINE_ : Line}.
Lemma start_funds ka d G : 3<=ka -> rich (upperP ka) G -> fundsAt ka (2*d) (startRow d G).
Proof.
 intros K R. change (B0of (upperP ka) (M2K ka)<=Z.of_N G)%Z.
 apply large_B0.
 - exact (regA_PL ka 1 ltac:(lia)).
 - exact (max_width _ (root_ok ka 0 0 0 ltac:(lia))).
 - unfold rich in R. lia.
Qed.
End Line.
Lemma tests_join P fn j k u m n a s g z b e h w b' e' h' w' :
 m=u+j -> n=j+k ->
 testActionsD P fn u j a s g z b e h w -> testActionsD P fn m k b e h w b' e' h' w' ->
 testActionsD P fn u n a s g z b' e' h' w'.
Proof. intros -> ->. apply tests_app. Qed.
Lemma call_amount ka D G : callAmount ka D G=
 further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true ka D) (@lin3h16_e512_turn.far true ka D G).
Proof. reflexivity. Qed.
Definition rowAt ka (D:nat) (z:list lev) : list lev := @lin3h15_e505_step.line true ka (2*D+3) (@lin3h16_e512_turn.lastRow true ka D (@lin3h17_e512_turn.refund true ka (D-2))) z.
