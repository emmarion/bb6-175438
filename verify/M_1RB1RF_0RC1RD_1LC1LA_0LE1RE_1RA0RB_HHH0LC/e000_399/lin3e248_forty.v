From BusyCoq Require Individual62 TM.
From L3 Require lin3e202_blank lin3e202_five lin3e216_room lin3e218_space lin3e221_start lin3e223_five lin3e226_space lin3e227_first lin3e227_five lin3e228_five lin3e228_loop lin3e231_known lin3e231_rear lin3e234_scale lin3e248_exit lin3e93_sweep.
From L3 Require Import lin3e248_exit.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e202_five lin3e202_blank lin3e216_room lin3e221_start lin3e218_space lin3e226_space lin3e227_first lin3e228_loop lin3e227_five lin3e223_five lin3e228_five lin3e231_rear lin3e231_known lin3e234_scale lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e227_upper.UpInv lin3e227_start.zStart lin3e227_upper.zone lin3e20_zone.denZ lin3e227_relay.Relay lin3e221_loop.PairInv lin3e225_contact.highLeft lin3e226_exit.stackExit exitSize.
Local Opaque lin3e228_free.advance lin3e228_two.twoTurns lin3e228_free.Aligned lin3e227_relay.balanceAt.
Local Opaque lin3e229_facts.highLast lin3e229_test.passesU lin3e229_facts.fits.
Local Opaque lin3e230_loop.ThirdAt lin3e230_tight.funded.
From L3 Require Import lin3e202_five lin3e218_space lin3e93_sweep.
Local Open Scope nat_scope.
Lemma interval40 z : even3 1<=z -> ample z (N.to_nat rear) ->
 exists L y b Rt c40, reserve 1 y b Rt /\ ((16*p4 z<=Z.of_nat b)%Z /\ b<=N.to_nat rear) /\
 Loop 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 /\
 c0 -[L3]->+ c40.
Proof.
 intros Zlo Zhi. destruct (interval24 z Zlo Zhi) as (L & u & x & y & b & C & (V & Lim) & Gap & P).
 pose proof room48 as J.
 destruct (start_exact 1 count5 12 17 2 45 L b y beyond u x
   ltac:(change (7<=24);lia) eq_refl
   ltac:(change (32<=count5);lia) fit48 ltac:(change (29<=45);lia)
   (gates_five 17 2 ltac:(lia) ltac:(lia) ltac:(lia))
   (gates_five 25 4 ltac:(lia) ltac:(lia) ltac:(lia)) C V finite_end)
   as (Rt & c26 & c32 & w26 & Eq & I & X & Y & H).
 destruct (first_relay 1 count5 16 17 2 45 L y Rt c32
   ltac:(change (40<=count5);lia) fit48 ltac:(change (37<=45);lia)
   (gates_five 33 6 ltac:(lia) ltac:(lia) ltac:(lia))
   (early_margin 17 2 ltac:(lia) ltac:(lia)) exp17 V H)
   as (B & c34 & c40 & w34 & D & A & T & R).
 pose proof (progress_trans _ _ _ _ P X) as M.
 exists L,y,b,Rt,c40.
 assert (Old:(16*p4 (exitSize 1)<=Z.of_nat b)%Z).
 { pose proof (compare_p4 _ _ (Nat.le_trans _ _ _ (proj1 (later_scale 1)) Zlo)). lia. }
 split;[exact (conj (conj V Lim) (conj Old Eq))|]. split;[exact Gap|].
 split;[exact (conj (align40 y B) R)|].
 exact (progress_trans _ _ _ _ M (progress_trans _ _ _ _ Y (progress_trans _ _ _ _ A T))).
Qed.
