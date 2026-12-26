From BusyCoq Require Individual62.
From L3 Require lin3e202_blank lin3e216_room lin3e221_start lin3e223_five lin3e226_space lin3e227_first lin3e227_five lin3e228_five lin3e231_rear lin3e234_scale lin3e241_size lin3e353_via lin3e354_opening lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e202_blank lin3e216_room lin3e221_start lin3e226_space lin3e234_scale lin3e241_size lin3e223_five lin3e227_first lin3e227_five lin3e228_five lin3e231_rear.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e209_supply.tsize lin3e35_kap.PK lin3e213_pair.firstT count5 lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e221_place.gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap lin3e220_choice.signedM lin3e222_child.afterChild lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e223_return.upperRemainder lin3e223_return.upperReturn lin3e223_eight.newGap lin3e223_lower.nextRear lin3e224_merge.highState lin3e92_inv.remT lin3e224_cross.qHigh.
Local Opaque lin3e224_guard.upperOK lin3e224_cross.highPaid lin3e225_contact.highLeft lin3e225_path.highReturn lin3e225_born.childAt lin3e225_short.upperDebt lin3e225_short.upperMass.
Local Opaque lin3e222_child.ascent lin3e221_loop.pending lin3e221_blocks.blocks lin3e222_values.childNumbers lin3e219_path.suffix8 lin3e223_place.bigToken.
Local Opaque exitSize lin3e226_exit.stackExit lin3e225_five.backGap lin3e226_train.trainResult.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e227_upper.UpInv lin3e227_start.zStart lin3e227_upper.zone lin3e20_zone.denZ lin3e227_relay.Relay lin3e221_loop.PairInv lin3e225_contact.highLeft lin3e226_exit.stackExit exitSize.
Local Opaque lin3e228_free.advance lin3e228_two.twoTurns lin3e228_free.Aligned lin3e227_relay.balanceAt.
Local Opaque lin3e229_facts.highLast lin3e229_test.passesU lin3e229_facts.fits.
Local Opaque lin3e230_loop.ThirdAt lin3e230_tight.funded.
From L3 Require Import lin3e353_via lin3e241_size lin3e354_opening lin3e93_sweep.
Local Open Scope nat_scope.
Theorem via40 L src u x y b :
 At24 L src u x y b -> exists Rt dst, At40 L src y b Rt dst.
Proof.
 intros (C & (V & Lim) & Gap & P).
 pose proof (Nat.le_trans _ _ _ (odd_later 1) (Nat.le_succ_diag_r _)) as Zlo.
 set (z:=S (odd4 1)) in *.
 pose proof room48 as J.
 destruct (start_exact 1 count5 12 17 2 45 L b y lin3e202_blank.beyond u x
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
 exists Rt,c40. unfold At40.
 assert (Old:(16*p4 (exitSize 1)<=Z.of_nat b)%Z).
 { pose proof (compare_p4 _ _ (Nat.le_trans _ _ _ (proj1 (later_scale 1)) Zlo)). lia. }
 split;[exact (conj (conj V Lim) (conj Old Eq))|]. split;[exact Gap|].
 split;[exact (conj (align40 y B) R)|].
 exact (progress_trans _ _ _ _ M (progress_trans _ _ _ _ Y (progress_trans _ _ _ _ A T))).
Qed.
