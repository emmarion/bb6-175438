From L3 Require lin3e221_loop lin3e223_place lin3e259_index lin3e35_kap lin3e38_lvl lin3e671_law lin3e699_bound lin3e699_pin lin3e702_case lin3e708_row lin3e709_stock lin3e713_room lin3e714_train lin3e715_walk lin3e719_back.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e38_lvl lin3e223_place lin3e671_law lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e259_index lin3e702_case.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e221_loop lin3e699_pin lin3e699_bound lin3e708_row lin3e709_stock lin3e713_room lin3e715_walk lin3e719_back.
Local Open Scope nat_scope.
Definition countTurns k q := S (q-rootDate k).
Definition afterRootSize n q :=
 let k:=level n in
 joinedSize n q+countTurns k q*(upperP k+3)+markerAt 2 (rootDate k)-18.
Lemma root_poly p t m s :
 let P:=4*(2*p+2)+8 in
 t<=p -> m<=p -> s<=(4*p+16)^2 ->
 s+P+4+18+t*(P+3)+m+1<=(4*P+16)^2.
Proof.
 intros P T M S0. pose proof (Nat.mul_le_mono_r _ _ (P+3) T).
 rewrite Nat.pow_2_r in S0 |- *. unfold P in *. nia.
Qed.
Lemma root_space n q :
 let k:=level n in let P:=upperP k in
 7<=k -> lowerBand k q -> wideRoom k q ->
 64<=joinedSize n q /\
 joinedSize n q+countTurns k q*(P+3)+markerAt 2 (rootDate k)+1<=limit P.
Proof.
 intros k P K H [C A].
 pose proof (fourth_date k q K (lower_multiplier _ _ H)) as E.
 destruct (turn_spec k K) as (L & _ & B).
 pose proof (charge_late k _ (B (q-1) ltac:(lia))) as U.
 pose proof (proj2 (object_series n q _ K H (N.le_refl _))) as T.
 pose proof (proj1 (high_space n q K H)) as W.
 pose proof (Nat.Div0.mul_div_le (rootDate k+1) 2).
 assert (J:markerAt 2 (rootDate k)<=P0K k) by (unfold markerAt;lia).
 assert (D:countTurns k q<=P0K k) by (unfold countTurns;lia).
 unfold joinedSize. fold k. split.
 - pose proof (proj1 (regPL k 1 ltac:(lia))) as R. change (976<=upperP k) in R. lia.
 - apply (root_poly _ _ _ _ D J). unfold sweepSize. fold k. exact (Nat.le_trans _ _ _ (Nat.le_sub_l _ _) T).
Qed.
