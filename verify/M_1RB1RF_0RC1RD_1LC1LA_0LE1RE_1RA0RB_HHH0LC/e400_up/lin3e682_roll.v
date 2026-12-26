From L3 Require lin3e584_row lin3e630_seed lin3e634_seed lin3e637_depth lin3e653_find lin3e653_site lin3e682_lift lin3e682_model lin3e682_site.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_lvl.PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lin3e39_inst.lamT lin3e39_inst.kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e682_model lin3e584_row lin3e634_seed lin3e637_depth lin3e653_site.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e566_law.thirdValue lin3e584_plan.amount profile next_input lin3e437_six.secondD limitAt lostAt.
From L3 Require Import lin3e682_site lin3e682_lift lin3e630_seed.
Local Open Scope nat_scope.
Local Opaque liftCash dueAge point readingSite firstCash lin3e653_start.horizonX lin3e653_start.horizonY fourthAge.
Lemma one_row k z b r m s :
 let d:=profile k z in let h:=stride z in let u:=limitAt d r m in
 7<=k -> fourFund d r h -> fourFund d r (h+4) ->
 choose k (S b) (3+z) r m (readingSite s)=
 choose k b (3+S z) (next_input d r h) ((u-h-4)/4)
   (readingSite (update s (3+z) d r m u)).
Proof.
 intros d h u K F G. cbn [choose]. rewrite age_above,point_above,phase_index,
   (lifted_cash k z r h K eq_refl F G).
 rewrite Nat.add_succ_r. unfold update. fold d h u. destruct (u <? m);reflexivity.
Qed.
Theorem many_rows k z b r m s :
 7<=k -> 2<=z -> fundedRows (profile k) z r b 10 ->
 choose k b (3+z) r m (readingSite s)=readingSite (locate k z b r m s).
Proof.
 induction b as [|b IH] in z,r,m,s |- *;[reflexivity|].
 intros K Z0 (_ & _ & _ & _ & _ & W & _ & Y).
 assert (E:stride z=5) by (unfold stride;rewrite (proj2 (Nat.eqb_neq z 1) ltac:(lia));reflexivity).
 pose proof (horizon_min b 10 ltac:(lia)) as U.
 pose proof (W 0 ltac:(lia)) as F. pose proof (W 1 U) as G.
 rewrite one_row by (exact K || (rewrite E;exact F) || (rewrite E;exact G)).
 cbn [locate]. apply IH;[exact K|lia|]. rewrite E. exact Y.
Qed.
