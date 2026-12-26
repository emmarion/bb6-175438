From L3 Require lin3e223_place lin3e257_measured lin3e259_trail lin3e27_geo lin3e34_tr lin3e38_fin lin3e38_k2 lin3e498_band lin3h15_base lin3h15_e504_band lin3h15_e504_class lin3h15_e504_hist lin3h17_e546_order.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr lin3e223_place.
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
From L3 Require Import lin3e38_fin lin3e257_measured.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e27_geo.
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
From L3 Require Import lin3e38_k2 lin3e498_band.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K c2K.
From L3 Require Import lin3e259_trail lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_band lin3h17_e546_order.
Local Open Scope Z_scope.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation show_mass := (@lin3h15_e504_hist.show_mass LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Local Notation due_band := (@lin3h15_e504_band.due_band LINE_).
Local Notation older_floor := (@lin3h17_e546_order.older_floor LINE_).
Local Notation older_index := (@lin3h17_e546_order.older_index LINE_).
Local Notation later_index := (@lin3h17_e546_order.later_index LINE_).
Definition fitsLast ka Q m := old ka (S Q) m<=M2K ka.
Lemma basic_band ka Q j :
 (6<=ka)%nat -> old ka Q j<=M2K ka -> highBand ka (old ka Q j).
Proof.
 intros K B. destruct (older_floor ka Q j K) as [L V].
 destruct (due_band ka 0 K ltac:(lia)) as (R & [T _] & _).
 unfold highBand. split;[lia|]. split;[|exact V].
 unfold M2K in B. unfold D02K,upperP in *. lia.
Qed.
Lemma past_band ka Q m :
 (6<=ka)%nat -> (m<=Q)%nat -> fitsLast ka Q m ->
 Forall (highBand ka) (writes ka Q m).
Proof.
 intros K M X. unfold writes. rewrite Forall_map,Forall_forall.
 intros j J. apply in_seq in J. rewrite written_value by lia. apply basic_band;[exact K|].
 eapply Z.le_trans;[exact (later_index ka Q j K ltac:(lia))|].
 eapply Z.le_trans;[exact (older_index ka (S Q) j m K ltac:(lia))|exact X].
Qed.
Lemma current_band ka Q m j :
 (6<=ka)%nat -> (m<=Q)%nat -> fitsLast ka Q m -> (j<=m)%nat ->
 highBand ka (trailAt (lowD ka 3) (due ka (S Q)) j).
Proof.
 intros K M X J. rewrite written_value by lia. apply basic_band;[exact K|].
 eapply Z.le_trans;[exact (older_index ka (S Q) j m K ltac:(lia))|exact X].
Qed.
Theorem cap_last ka Q m : (6<=ka)%nat -> (m<=Q)%nat ->
 (capS lam2 (kap2K ka) (M2K ka) (due ka Q) (writes ka Q m) <-> fitsLast ka Q m).
Proof.
 intros K M. unfold capS,writes,fitsLast. rewrite length_map,length_seq.
 pose proof (show_mass ka (S Q) m K ltac:(lia)) as T.
 replace (S Q-1)%nat with Q in T by lia. rewrite T.
 rewrite <-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;unfold lam2;lia).
 unfold vL,lam2. lia.
Qed.
End Line.
