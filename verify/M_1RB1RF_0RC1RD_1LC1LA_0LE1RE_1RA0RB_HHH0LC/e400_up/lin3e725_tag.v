From L3 Require lin3e11_inv lin3e20_zone lin3e223_place lin3e38_lvl lin3e39_inst lin3e40_w3 lin3e41_fin lin3e41_tow lin3e437_six lin3e530_ledger lin3e554_source lin3e573_order lin3e594_prefix lin3e650_second lin3e653_start lin3e659_bound lin3e664_prefix lin3e665_align lin3e669_align lin3e715_saved lin3e9_inv lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e38_lvl lin3e41_tow lin3e223_place lin3e573_order lin3e659_bound lin3e664_prefix lin3e715_saved.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e594_prefix lin3e39_inst lin3e669_align.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e530_ledger lin3e11_inv.
Local Open Scope nat_scope.
Local Opaque lin3e505_pay.exitPay lin3e668_law.finalCall.
From L3 Require Import lin3e437_six lin3e554_source lin3e650_second lin3e653_start lin3e40_w3 lin3e41_fin lin3e665_align.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper.
Definition plainRow d r :=
 viable d r /\ dP d mod 4=0 /\
 (forall x,(dlam d*x+dkap d) mod 4=3)%Z.
Lemma plain_digit d r u j : plainRow d r -> j<u ->
 (valueAt d r u j mod 4=3)%Z.
Proof.
 intros [[D _] [_ B]] H. destruct u as [|u];[lia|].
 rewrite aged_mark by (exact D||lia). apply B.
Qed.
Definition pricesFit d r u m :=
 length (passGaps d r u m)=m /\ Forall (taggedGap (dP d)) (passGaps d r u m).
Lemma tags_before d r u m :
 plainRow d r -> m<=u ->
 (forall j,j<m -> (valueAt d r u j<=AP (dP d))%Z) ->
 pricesFit d r (S u) m.
Proof.
 intros R M H. pose proof R as [V [D _]]. pose proof V as [A [L _]].
 unfold pricesFit,passGaps,gapsOf,saved,ledger,tagged. replace (S u-1) with u by lia.
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 change (taggedGap (dP d) (Z.to_N (KR (dP d)+4-3*valueAt d r u i))).
 apply tagged_price;[exact L|exact D| |exact (plain_digit d r u i R ltac:(lia))].
 split;[|apply H;lia].
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 A)))) (floor_value d r u i V ltac:(lia))).
Qed.
Lemma emitted_tags d r u :
 plainRow d r -> pricesFit d r (S u) (wideMarker d r u).
Proof.
 intro P. destruct (usable _ _ u (proj1 P)) as [H [_ B]].
 apply tags_before;[exact P|pose proof (Nat.Div0.mul_div_le u 2);lia|].
 intros j J. exact (proj2 (B _ J)).
Qed.
Theorem plain_second k : 7<=k -> plainRow (secondD k) (initialUpper k).
Proof.
 intro K. pose proof (computed_second k K) as X.
 destruct (proj1 (second_loss k _ K X)) as (Lv & Pos & _ & (Low & _) & _).
 split;[exact (conj Lv (conj (regPL k 2 ltac:(lia)) (conj Pos Low)))|].
 split.
 - change (Pnx (upperP k) mod 4=0).
   apply Nat.mod_divide;[lia|]. exists (upperP k+2). unfold Pnx. lia.
 - intro x. pose proof (Hj9 k ltac:(lia)) as J.
   change ((lam3*x+kap3K k) mod 4=3)%Z.
   pose proof (c3K_m4 k ltac:(lia)) as E. unfold c3K in E. rewrite mod_mZ_4 in E.
   exact (eq_trans (class3_auto k 0 x ltac:(lia) ltac:(lia) ltac:(lia)) E).
Qed.
