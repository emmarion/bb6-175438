From BusyCoq Require Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c3_marker lin3e203_ret lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e227_relay lin3e277_rows lin3e299_loose lin3e306_contact lin3e306_descend lin3e306_gap lin3e359_return lin3e371_end lin3e371_row lin3e41_tow lin3e476_step lin3e491_instances lin3e521_scale lin3e525_bridge lin3e525_relay lin3e526_join lin3e526_path lin3e529_room lin3e532_budget lin3e537_drive lin3e539_limit lin3e539_unwind lin3e540_touch lin3e582_path lin3e93_sweep lin3e9_inv lin3r_round lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3e20_zone lin3e41_tow lin3e223_place lin3e227_relay lin3e277_rows lin3e203_ret lin3e359_return lin3e371_row lin3c3_marker lin3e216_room lin3e221_loop lin3e525_bridge lin3e525_relay lin3e526_path lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque balanceAt btoks.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3c3_marker lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi p4.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e529_send.pricePair lin3e529_send.paidOut lin3e280_gap.coin lin3e258_forecast.forecast bigToken lin3e257_gate.outR.
From L3 Require Import lin3e526_join lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e529_send.paidOut.
Local Opaque lin3e529_rows.quote.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e515_fund.remainder lin3e512_turn.refund lin3e512_range.payout.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt lin3e530_ledger.ledger lin3e530_ledger.passAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e530_ledger.inputAt lin3e530_ledger.ledger lin3e530_ledger.passAt.
From L3 Require Import lin3e521_scale lin3e476_step lin3e491_instances lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
From L3 Require Import lin3e371_end lin3e532_budget lin3e306_descend lin3e306_contact lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
From L3 Require Import lin3e306_gap lin3e537_drive lin3e299_loose lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_origin.highAge lin3e252_amount.budget4.
From L3 Require Import lin3e539_limit lin3e539_unwind lin3e521_scale lin3e306_gap lin3e529_room lin3e540_touch lin3e537_drive lin3e582_path lin3e93_sweep.
Local Open Scope nat_scope.
Theorem path_stop n Fb R Q d ds row t c :
 let ka:=level n in
 dP d=upperP ka ->
 shortPath d ds row t (balanceAt ka (20+8*Q) (3+2*Q)) ->
 freeAt n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, c -[tm]->+ dst /\ atShort n Fb R Q (d::ds) (row::t) dst.
Proof.
 intros ka E H F.
 destruct (free_up _ _ _ _ _ _ F) as (u & x & Y & A & B & C & ->).
 pose proof (shortPath_sound _ _ _ _ _ H) as Run. unfold run_rows in Run.
 rewrite E in Run.
 destruct (Run u x Y B C (freeLeft n Fb Q) R) as (dst & P & D).
 exists dst. split;[exact P|exists u,x;auto].
Qed.
Theorem driven_step n Fb Q ds ss C x v c p i :
 let ka:=level n in let r:=atDate ka Q in let e:=dbHeight C p in
 roomAt n Q -> spacing C p -> e+3<=i ->
 drives (upperP ka) ds ss r C x v ->
 stage n Fb i Q false p (zoneT ds ss [loose C v]) c ->
 exists dst, c -[tm]->+ dst /\
 stage n Fb i (S Q) true e (refill ds ss r (Z.to_nat (reward C p x v))) dst.
Proof.
 intros ka r e Reset Space Budget D0 (R & (f & bare & j & Idx & Money & Eq) & F).
 change (mk6 *> end_train p f (right_at bare j)=den R 0inf) in Eq.
 destruct (free_up _ _ _ _ _ _ F) as (s & m & Y0 & Data & A & B & ->).
 destruct (D0 s m Y0 A B (freeLeft n Fb Q) R)
   as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as ((Band & Ready) & Bs & Ge & E & Gap).
 pose proof (db_scale _ _ Space) as Size.
 destruct Space as (L & U).
 assert (D:p<e) by (unfold e;unfold PEof in *;clear - Size U;lia).
 destruct (spend i p e f D Budget Money) as (Room & Pay).
 set (h:=lin3e306_descend.left_gap C v).
 destruct (train_stop (PEof C) p (lin3e306_gap.deficit C x h) (contact_mass C x h)
   (ls (freeLeft n Fb Q) (btoks Bs)) f (right_at bare j) L ltac:(clear - U;lia)
   Band Ready ltac:(change (power e<=Z.of_nat f)%Z;clear - Room;lia))
   as (y & b & (Big & Token & Balance & Cost) & Run).
 rewrite Eq in Run. unfold contact_at in E. unfold h in Run. rewrite <-E in Run.
 destruct (store_train e b (right_at bare j) y (right_finite bare j)) as (T & Store & _).
 specialize (Gap y T (upperP ka)). unfold stored in Store. rewrite <-Store in Gap.
 change (p4 (S e)<=Z.of_nat y)%Z in Big.
 assert (Y:3<=y).
 { pose proof (compare_p4 1 (S e) ltac:(lia)) as U1.
   change (4<=p4 (S e))%Z in U1. clear - U1 Big. lia. }
 destruct (shift_room n Fb Q s m Bs y (trainE e b (right_at bare j)) T _ Reset Data Ge Y Gap)
   as (dst & Path & Out).
 exists dst. split.
 - exact (progress_trans _ _ _ _ Move (evstep_progress_trans _ _ _ _ Run Path)).
 - exists T. split.
   + exists b,bare,j. exact (conj Idx (conj (Pay b Balance) Store)).
   + change (Z.of_nat y=reward C p x v) in Token. rewrite <-Token,Nat2Z.id. exact Out.
Qed.
