From L3 Require lin3e223_place lin3e259_index lin3e38_fin lin3e504_hist lin3e504_update lin3e505_pay lin3e546_band lin3e546_gate lin3e548_cut lin3e557_fields lin3e668_law lin3e669_origin lin3e715_saved lin3e717_cap.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e504_hist lin3e669_origin lin3e715_saved.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e259_index lin3e546_gate lin3e548_cut lin3e504_update.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e38_fin lin3e546_band lin3e717_cap lin3e505_pay lin3e557_fields lin3e668_law.
Local Open Scope nat_scope.
Local Opaque exitPay finalCall.
Definition earlyPrice P x := (0<=x /\ 4*x<=4^Z.of_nat P /\ x mod 4=3)%Z.
Lemma earlier k C v :
 7<=k -> lin3e548_cut.firstOver k C -> 2<=v -> v<C ->
 earlyPrice (upperP k) (exitPay k v (markerAt 2 v)).
Proof.
 intros K F L U.
 assert (J:markerAt 2 v<v) by (unfold markerAt;pose proof (Nat.Div0.mul_div_le (v+1) 2);lia).
 rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)).
 split;[apply floor_root;lia|]. split;[|apply marker_digit;lia].
 rewrite bottom_price by lia. unfold mark. rewrite written_value by lia.
 pose proof (proj1 (limit_iff k v ltac:(lia)) (proj1 F v U)) as H.
 unfold fitsLast,M2K in H. unfold upperP. lia.
Qed.
Local Transparent finalCall.
Lemma last_dates C :
 let d:=rootAge (S (finalCall C)) in
 12<=C -> C mod 4=3 -> 2<=d /\ C=2*d+3.
Proof.
 intros d L H. unfold d,rootAge,finalCall.
 pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Theorem three_prices k C :
 let d:=rootAge (S (finalCall C)) in let P:=upperP k in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 earlyPrice P (exitPay k (2*d) d) /\ earlyPrice P (exitPay k (2*d+1) (S d)) /\
 earlyPrice P (exitPay k (2*d+2) (S d)).
Proof.
 intros d P K F L H. destruct (last_dates C L H) as [A E]. fold d in A,E.
 pose proof (earlier k C (2*d) K F ltac:(lia) ltac:(lia)) as X.
 pose proof (earlier k C (2*d+1) K F ltac:(lia) ltac:(lia)) as Y.
 pose proof (earlier k C (2*d+2) K F ltac:(lia) ltac:(lia)) as Z0.
 replace (markerAt 2 (2*d)) with d in X by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=1);lia).
 replace (markerAt 2 (2*d+1)) with (S d) in Y by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=0);lia).
 replace (markerAt 2 (2*d+2)) with (S d) in Z0 by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=1);lia).
 exact (conj X (conj Y Z0)).
Qed.
