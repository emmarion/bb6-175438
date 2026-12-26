From L3 Require lin3e223_place lin3e259_index lin3e34_tr lin3e504_class lin3e504_hist lin3e504_update lin3e505_clock lin3e505_step lin3e525_plan lin3e540_touch lin3e544_head.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr lin3e223_place.
Local Open Scope nat_scope.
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
From L3 Require Import lin3e504_hist lin3e504_class lin3e504_update lin3e505_step lin3e505_clock lin3e525_plan.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
From L3 Require Import lin3e259_index.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e540_touch.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e544_head.
Local Open Scope nat_scope.
Lemma write_out ka Q G a b rs t :
 solid (upperP ka) rs ->
 rs=writes ka Q (length rs) ->
 ordinary Q (length rs,G,a,b) ->
 rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t).
Proof.
 intros K X O. exists rs,G,a,b,t. split;[reflexivity|].
 split;[exact K|]. split;[|exact O]. pose proof (proj2 O) as E.
 change (length rs=markerAt 2 Q) in E. rewrite <-E. exact X.
Qed.
Lemma extract_update ka Q rs G a b t :
 6<=ka -> rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 let x:=newL (upperP ka) (atDate ka Q) rs in
 x=writes ka (S Q) (S (length rs)) /\
 removelast x=writes ka (S Q) (length rs) /\
 ordinary (S Q) (lin3e505_step.advance ka Q (length rs,G,a,b)).
Proof.
 intros K H x. destruct (read_root _ _ _ _ _ _ _ H) as [E O].
 pose proof (old_enough _ _ O) as A. change (length rs<=Q) in A.
 assert (X:x=newL (upperP ka) (due ka Q) (writes ka Q (length rs))).
 { unfold x,atDate. rewrite amount_at. exact (f_equal (newL _ _) E). }
 rewrite X. split;[apply rewrite_row;assumption|]. split;[apply drop_row;assumption|].
 exact (next_ordinary _ _ _ O).
Qed.
Lemma write_place ka Q rs G b t v g u :
 let P:=upperP ka in let x:=newL P (atDate ka Q) rs in
 6<=ka -> rootShape ka Q (lvOf P (rs,G,None,b)::t) ->
 solid P x -> rootShape ka (S Q) (lvOf P (x,v,Some g,b)::u).
Proof.
 intros P x K H F. destruct (extract_update _ _ _ _ _ _ _ K H) as (E & _ & O).
 fold P x in E. assert (L:length x=S (length rs)).
 { rewrite E. unfold writes. rewrite map_length,length_seq. reflexivity. }
 apply write_out;[exact F|rewrite L;exact E|rewrite L].
 exact O.
Qed.
Lemma write_drop ka Q rs G g b t v h u :
 let P:=upperP ka in let x:=newL P (atDate ka Q) rs in
 6<=ka -> rootShape ka Q (lvOf P (rs,G,Some g,b)::t) ->
 solid P x -> rootShape ka (S Q) (lvOf P (removelast x,v,None,
    match b with None=>Some h | Some _=>None end)::u).
Proof.
 intros P x K H F. destruct (extract_update _ _ _ _ _ _ _ K H) as (_ & E & O).
 fold P x in E. assert (L:length (removelast x)=length rs).
 { rewrite E. unfold writes. rewrite map_length,length_seq. reflexivity. }
 apply write_out;[|rewrite L;exact E|rewrite L;destruct b;exact O].
 unfold solid in *. destruct x as [|a l];[constructor|].
 assert (B:a::l<>[]) by discriminate.
 rewrite (app_removelast_last 0%Z B) in F.
 apply Forall_app in F. exact (proj1 F).
Qed.
