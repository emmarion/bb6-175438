From L3 Require lin3e216_room lin3e221_loop lin3e224_guard lin3e227_relay lin3e227_upper lin3e228_capacity lin3e228_free lin3e228_two lin3e229_facts lin3e230_tight lin3e232_high lin3e232_short lin3e236_fresh lin3e236_turns lin3e372_range lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_free lin3e227_upper lin3e228_two.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e228_capacity lin3e229_facts lin3e236_turns lin3e236_fresh lin3e224_guard lin3e216_room lin3e230_tight lin3e232_short lin3e232_high lin3e227_relay lin3e372_range lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma empty_row ka i t v :
 lin3e228_free.advance ka i t (freshL [] v)=afterL ka (balanceAt ka i t) (N.of_nat (v-2)).
Proof. reflexivity. Qed.
Local Opaque lin3e223_place.upperP lin3e38_up.newLv lin3e224_cross.bigSix lin3e230_cost.thirdGap.
Lemma first_prices n e i t v :
 let ka:=level n in let st:=triple ka i t [] v in
 shortScale n e -> (p4 e<=Z.of_nat v<=16*p4 e)%Z ->
 checkAt ka i t -> ready4 ka i t [] v ->
 funded ka v st /\ tooShort ka st /\ smallWindow ka (balanceAt ka (i+24) (t+6)) st.
Proof.
 intros ka st Scale (Y & U) (A & B & D) ((P & F) & (Q & G) & (R & H) & (S0a & J)).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (upper_guard ka i t K A B D) as O.
 pose proof (Z.le_trans _ _ _ (compare_p4 _ _ (proj1 Scale)) Y) as V.
 set (r:=balanceAt ka (nextEight i) (twoExtra t)).
 set (s:=balanceAt ka (twice nextEight i) (twice twoExtra t)).
 set (u:=balanceAt ka (thrice nextEight i) (thrice twoExtra t)).
 split;[exact (fresh_price n [] v _ r s V P F Q G)|].
 split.
 - unfold st,triple,twoTurns.
   unfold lin3e228_free.advance in Q,G.
   pose proof (empty_row ka i t v) as Eq. unfold lin3e228_free.advance in Eq.
   unfold lin3e228_free.advance. rewrite Eq in Q,G |- *.
   exact (price_short n e v (balanceAt ka i t) r s Scale U O Q G).
 - replace (i+24) with (thrice nextEight i) by (unfold thrice,twice,nextEight;lia).
 replace (t+6) with (thrice twoExtra t) by (unfold thrice,twice,twoExtra;lia).
 exact (tight_price ka r s u (lin3e228_free.advance ka i t (freshL [] v)) K I
   (proj1 (high_last _ _ _ K Q G)) (proj1 (high_last _ _ _ K R H)) (proj1 (high_last _ _ _ K S0a J))).
Qed.
