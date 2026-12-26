From L3 Require lin3e584_plan lin3e584_row lin3e630_seed lin3e634_seed lin3e637_depth lin3e653_find lin3e653_site lin3e682_site lin3e763_law lin3e764_clock lin3e764_map.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e653_find lin3e584_plan lin3e584_row lin3e634_seed lin3e637_depth lin3e630_seed lin3e682_site.
Import ListNotations.
From L3 Require Import lin3e764_clock lin3e653_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_lvl.PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lin3e39_inst.lamT lin3e39_inst.kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e764_map lin3e763_law.
Local Open Scope nat_scope.
Local Opaque amount profile next_input limitAt lin3e653_start.horizonX lin3e653_start.horizonY finalPrice.
Section Shifted.
Variable start:nat.
Lemma one_rowZ k z b r m s :
 let d:=profile k z in let h:=strideZ start z in let u:=limitAt d r m in
 7<=k -> fourFund d r h -> fourFund d r (h+4) ->
 chooseZ start k (S b) (3+z) r m (readingZ start s)=
 chooseZ start k b (3+S z) (next_input d r h) ((u-h-4)/4)
   (readingZ start (update s (3+z) d r m u)).
Proof.
 intros d h u K F G. cbn [chooseZ]. rewrite age_above,point_row,phase_row,
   (paid_lift start k z r h K eq_refl F G).
 rewrite Nat.add_succ_r. unfold update. fold d h u. destruct (u <? m);reflexivity.
Qed.
Theorem many_rowsZ k z b r m s :
 7<=k -> S (S start)<=z -> fundedRows (profile k) z r b 10 ->
 chooseZ start k b (3+z) r m (readingZ start s)=readingZ start (locateZ start k z b r m s).
Proof.
 induction b as [|b IH] in z,r,m,s |- *;[reflexivity|].
 intros K Z0 (_ & _ & _ & _ & _ & W & _ & Y).
 assert (E:strideZ start z=5) by (unfold strideZ;rewrite (proj2 (Nat.eqb_neq z (S start)) ltac:(lia));reflexivity).
 pose proof (horizon_min b 10 ltac:(lia)) as U.
 pose proof (W 0 ltac:(lia)) as F. pose proof (W 1 U) as G.
 rewrite one_rowZ by (exact K || (rewrite E;exact F) || (rewrite E;exact G)).
 cbn [locateZ]. apply IH;[exact K|lia|]. rewrite E. exact Y.
Qed.
Lemma choose_shift k a m s : k=start+a+7 ->
 chooseZ start k a (4+start) (amount k (S start)) m (readingZ start s)=
 readingZ start (locateZ start k (S start) a (amount k (S start)) m s).
Proof.
 intro E. destruct a as [|b];[reflexivity|].
 destruct (window_prices k start (S b) E) as (W & _ & Bills & _).
 pose proof (horizon_min b 10 ltac:(lia)) as X.
 assert (S0:strideZ start (S start)=3) by (unfold strideZ;rewrite Nat.eqb_refl;reflexivity).
 replace (4+start) with (3+S start) by lia.
 rewrite one_rowZ by (lia || (rewrite S0;exact (W 0 ltac:(lia))) || (rewrite S0;exact (W 1 X))).
 cbn [locateZ]. apply many_rowsZ;[lia|lia|]. rewrite S0. exact Bills.
Qed.
End Shifted.
