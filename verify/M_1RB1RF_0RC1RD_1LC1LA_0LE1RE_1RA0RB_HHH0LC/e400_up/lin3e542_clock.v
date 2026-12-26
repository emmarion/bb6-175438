From L3 Require lin3e20_zone lin3e223_place lin3e227_start lin3e233_mark lin3e233_train lin3e366_train lin3e371_end lin3e373_cost lin3e521_scale lin3e540_entry lin3e541_phase lin3e542_height.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e223_place lin3e366_train lin3e233_mark.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
Local Open Scope nat_scope.
Local Opaque lin3e529_send.pricePair lin3e529_send.paidOut lin3e280_gap.coin lin3e258_forecast.forecast bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e529_send.paidOut.
Local Opaque lin3e529_rows.quote.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
From L3 Require Import lin3e521_scale.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
From L3 Require Import lin3e233_train lin3e371_end.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e521_scale lin3e227_start lin3e540_entry lin3e373_cost lin3e541_phase lin3e542_height.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition heightFits (db:bool) p C :=
 if db then scales3 (S C) (p-2) else C+2<=p<=2*C+4.
Lemma unique_size P d e db p :
 heightFits db p (atDepth P d) -> heightFits db p (atDepth P e) -> d=e.
Proof.
 intros L U. destruct (Nat.lt_trichotomy d e) as [H|[H|H]];[pose proof (depth_lt P _ _ H)|exact H|pose proof (depth_lt P _ _ H)].
 all:destruct db;unfold heightFits,scales3,Pnx in *;lia.
Qed.
Lemma after_short_size p C :
 scales3 (S C) (p-2) ->
 heightFits false (sizeD (S C) (p-2)) C.
Proof. unfold heightFits,scales3,sizeD,lin3e233_train.z3. lia. Qed.
Lemma after_contact_size p C :
 spacing C p -> heightFits true (dbHeight C p) (Pnx C).
Proof. unfold spacing,heightFits,scales3,dbHeight,endHeight,Pnx,PEof. lia. Qed.
Definition origin (db:bool) d := if db then 4^d else 2*4^d.
Definition phaseAt ka Q db p z d :=
 1<=d /\ heightFits db p (atDepth (upperP ka) d) /\
 Q+4=origin db d+phaseSum z.
Lemma first_phase ka j :
 phaseAt ka 0 true (firstHeight ka) (zStart ka j) 1.
Proof. split;[lia|]. exact (conj (scales_jump ka) eq_refl). Qed.
