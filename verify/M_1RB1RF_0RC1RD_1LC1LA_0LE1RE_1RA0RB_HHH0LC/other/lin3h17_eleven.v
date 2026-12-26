From L3 Require lin3e0_fastphi lin3h16_e507_seq lin3h16_e513_gap.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_up.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e223_place lin3e227_relay lin3e230_fire lin3e508_dist lin3e560_gap lin3e512_turn lin3e514_refresh lin3h15_e504_update lin3h15_e505_step lin3h16_e512_turn lin3h16_e513_seed lin3h17_base lin3h17_limit lin3h17_e512_turn lin3h17_e514_place lin3e41_tow lin3e20_zone lin3e281_clear lin3h11_token lin3h16_open lin3h16_exact.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Lemma exit_line ka y d e :
 6<=ka -> dP d=upperP ka ->
 exitZone ka y d e=
 @line true ka 4 (refreshed 2 (Z.to_nat (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)))) [].
Proof.
 intros K Hd. unfold exitZone. generalize (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)). intro tok.
 cbn [zoneT lin3e281_clear.cleared]. unfold lin3e281_clear.empty_row,exitRow.
 assert (Sh:openRow ka y=(2,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (@lin3h16_e507_seq.fee true ka 0),Some (@lin3h16_e513_gap.lock true ka 0 y)))
   by exact (@lin3h16_e513_seed.first_shape true ka y).
 rewrite Sh. cbn [lin3h15_e505_step.frame]. unfold lin3e38_up.rsOf. cbn [fst]. rewrite Hd.
 rewrite <-(due_line ka 3).
 rewrite (@lin3h15_e504_update.drop_row true ka 3 2 (upperP ka) K ltac:(lia)).
 unfold lin3h15_e505_step.line,refreshed,startRow,lin3h15_e505_step.frame.
 replace (Z.to_N tok-2)%N with (N.of_nat (Z.to_nat tok-2)) by lia. reflexivity.
Qed.
Lemma token_loaded ka e v :
 2<=e -> strongPrice (S (e+third ka)) v -> loadedW ka v.
Proof.
 intros E [Lo _]. unfold loadedW.
 pose proof (quad_le (third ka+4) (S (S (e+third ka))) ltac:(lia)) as A. rewrite quad_plus in A. change (p4 4) with 256%Z in A.
 assert (H:upperP ka+upperP ka+7<=third ka) by (unfold third,Pnx;lia).
 pose proof (quad_le _ _ H) as X. rewrite !quad_plus in X. change (p4 7) with 16384%Z in X.
 pose proof (quad_pos (third ka)). pose proof (quad_pos (upperP ka)).
 revert Lo A X H0 H1. generalize (p4 (S (S (e+third ka)))) (p4 (third ka)) (p4 (upperP ka)*p4 (upperP ka))%Z. intros;lia.
Qed.
Definition exitTok ka y (d:ldat) (e:nat) : nat :=
 Z.to_nat (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)).
Definition elevenZone ka (v:nat) : list lev :=
 @line true ka 11 (@lin3h16_e512_turn.lastRow true ka 4 (@refund true ka 2)) [@placed true ka 2 v].
Local Opaque tokT gapT.
