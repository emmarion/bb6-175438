From L3 Require lin3e573_order lin3e579_age lin3e579_speed lin3e584_row lin3e591_orbit lin3e592_base lin3e592_limit lin3e641_seed lin3e644_row lin3e644_transfer lin3e648_rules lin3e648_wide lin3e653_find lin3e658_lower.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e573_order lin3e579_speed lin3e584_row lin3e591_orbit lin3e644_row lin3e644_transfer lin3e592_limit lin3e592_base lin3e641_seed.
Import ListNotations.
From L3 Require Import lin3e648_wide lin3e579_age.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital.
Local Open Scope nat_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e38_lvl.PL lin3e9_unit.AP lin3e15_cross.WokG lin3e9_inv.mZ.
From L3 Require Import lin3e641_seed.
Local Open Scope nat_scope.
Local Opaque lin3e550_first.firstPrice lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e565_tail.thirdLength.
From L3 Require Import lin3e658_lower.
Local Open Scope nat_scope.
Local Transparent lin3e38_lvl.PL.
From L3 Require Import lin3e579_age lin3e648_rules lin3e653_find.
Local Open Scope nat_scope.
Local Opaque valueAt capital lin3e570_row.rowPrice.
Lemma clock_aligned k z a u :
 k=z+a+6 -> bound_age a<u -> k<lock z u.
Proof.
 intros E A. pose proof (speed_room z). pose proof (age_floor a).
 pose proof (Nat.div_mod u 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 unfold lock. rewrite Nat.mul_add_distr_l,Nat.mul_1_r.
 pose proof (Nat.mul_le_mono_r 2 (speed (S (rowIndex z))) (u/2) ltac:(lia)). lia.
Qed.
Lemma price_aligned k z a r A m :
 let d:=profile k z in let u:=limitAt d r m in
 7<=k -> k=z+a+6 -> rowFacts k z r a A -> (z=0 -> A=adjustment z) ->
 u<m -> alignedScan d r u.
Proof.
 intros d u K E H B L.
 pose proof (proj1 (proj2 (profile_rules k z a r A 5 K ltac:(lia) H B))) as Pos.
 pose proof (proj1 (profiles k z K ltac:(lia))) as D.
 pose proof (proj2 (provision_bounds k z _ _ K (proj1 H) D)) as High.
 destruct (proj1 (proj2 (limit_spec d r m))) as [R|R];fold u in R;[lia|].
 apply (late_scan k z r a u K ltac:(lia) (proj1 H)).
 apply (clock_aligned _ _ _ _ E).
 destruct (lt_dec (bound_age a) u);[assumption|].
 exfalso. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ R (Z.le_trans _ _ _ (row_order d r u (bound_age a) D Pos ltac:(lia)) High))).
Qed.
