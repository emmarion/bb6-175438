From L3 Require lin3e223_place lin3e38_fin lin3e503_direct lin3e504_band lin3e505_clock lin3e505_cross lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_pay lin3h15_e525_root lin3h17_e546_band lin3h17_e546_exact.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place.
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
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast bigToken lin3e257_gate.outR.
From L3 Require Import lin3e503_direct lin3e38_fin lin3e505_clock.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e504_band lin3e505_cross.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_update lin3h15_e505_pay lin3h15_e525_root lin3h17_e546_band lin3h17_e546_exact.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation root_legacy := (@lin3h15_e525_root.root_legacy LINE_).
Local Notation past_band := (@lin3h17_e546_band.past_band LINE_).
Local Notation current_band := (@lin3h17_e546_band.current_band LINE_).
Local Notation paid_after := (@lin3h17_e546_exact.paid_after LINE_).
Lemma all_marks ka Q m :
 6<=ka -> m<=Q -> fitsLast ka Q m -> canLand ka Q m ->
 legal (upperP ka) (lo2K ka) (M2K ka) (due ka Q) (writes ka Q m).
Proof.
 intros K M X A. split.
 - eapply Forall_impl;[|exact (past_band ka Q m K M X)].
   intros r B. exact (conj (proj1 B) (band_max _ _ B)).
 - rewrite rewrite_row by assumption. unfold writes. rewrite Forall_map,Forall_forall.
   intros j J. apply in_seq in J.
   pose proof (current_band ka Q m j K M X ltac:(lia)) as B.
   split;[exact (conj (proj1 B) (band_max _ _ B))|].
   specialize (A j ltac:(lia)). rewrite <-(mark_out ka Q j K) in A. exact A.
Qed.
Theorem all_dates ka Q m G a b :
 6<=ka -> matureLine ka -> fitsLast ka Q m -> ordinary Q (m,G,a,b) ->
 legal (upperP ka) (lo2K ka) (M2K ka) (due ka Q) (writes ka Q m) /\
 match a with
 | Some _=>merge_test (upperP ka) (D02K ka) (exitPay ka Q m)
 | None=>True end.
Proof.
 intros K ML H O. pose proof (old_enough _ _ O) as M. change (m<=Q) in M.
 destruct (root_legacy _ _ _ K ML O) as [A X].
 split.
 - apply all_marks;[exact K|exact M|exact H|].
   intros j J. destruct (le_dec (first_date ka+j) Q) as [D|D].
   + exact (proj1 (paid_after ka Q j m K M J H D)).
   + apply A;lia.
 - destruct a as [g|];[|exact I].
   destruct (le_dec (first_date ka+m) Q) as [D|D].
   + exact (proj2 (paid_after ka Q m m K M (le_n _) H D)).
   + apply X;lia.
Qed.
End Line.
