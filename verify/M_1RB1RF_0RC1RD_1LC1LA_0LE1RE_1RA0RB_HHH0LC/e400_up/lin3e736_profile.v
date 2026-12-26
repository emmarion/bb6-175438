From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e38_lvl lin3e41_tow lin3e584_row lin3e591_orbit lin3e644_row lin3e648_rules lin3e648_wide lin3e653_find lin3e714_train lin3e725_tag lin3e727_object lin3e729_row lin3e735_full lin3e735_plain lin3e735_read lin3e736_empty lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e38_lvl lin3e41_tow lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e727_object.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e729_row.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.vtrain lin3e566_law.thirdValue lin3e570_row.rowFund lin3e653_start.horizonY lin3e565_tail.thirdLength.
From L3 Require Import lin3e735_plain lin3e735_full.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Transparent lin3e570_row.rowPrice.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e729_slots.oldSlots scanning.
From L3 Require Import lin3e735_read lin3e584_row lin3e653_find lin3e648_wide lin3e648_rules lin3e644_row.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt lin3e93_sweep.p4 readingNext.
From L3 Require Import lin3e591_orbit lin3e736_empty.
Local Open Scope nat_scope.
Local Opaque profile lin3e570_row.rowFund.
Lemma profile_plain k z a r B :
 7<=k -> z<=k -> rowFacts k z r a B -> (z=0 -> B=adjustment z) ->
 plainRow (profile k z) r.
Proof.
 intros K Z0 F E. destruct (profiles k z K Z0) as (D & R & _).
 pose proof (proj1 (proj2 (profile_rules k z a r B 5 K Z0 F E))) as Pos.
 pose proof (proj2 (proj2 (proj1 F))) as Low.
 split;[exact (conj D (conj (proj1 R) (conj Pos Low)))|].
 split;[|exact (tier_residue k (S (rowIndex z)) K)].
 change (Pnx (PL k (S (rowIndex z))) mod 4=0).
 apply Nat.mod_divide;[lia|]. exists (PL k (S (rowIndex z))+2). unfold Pnx. lia.
Qed.
Theorem profile_empty n k z a r B u b q T c :
 let d:=profile k z in let P:=dP d in
 7<=k -> z<=k -> rowFacts k z r a B -> (z=0 -> B=adjustment z) ->
 9<=u -> u mod 4=1 -> limitAt d r u=u ->
 fullRoom b P (q+u/2-1) -> q+u/2<=limit P -> 64<=q ->
 readingNext n b P q (wrapRow d r u u T) c ->
 exists dst,c -[tm]->* dst /\ scanning n (b+1) false (Pnx P) (q+u/2) T dst.
Proof.
 intros d P K Z0 F E L I Cut Room U Q H.
 destruct (profiles k z K Z0) as (D & R & _).
 refine (empty_row n d r u b q T c L I (profile_plain _ _ _ _ _ K Z0 F E) R _ _ Room U Q H).
 - change (4*((4^Z.of_nat P-(12*Z.of_nat P+16))/4)<=4^Z.of_nat P)%Z.
   pose proof (Nat2Z.is_nonneg P). lia.
 - intros i J. apply (proj1 (proj2 (proj2 (profile_rules k z a r B 5 K Z0 F E)))).
   pose proof (limit_spec d r u) as A. rewrite Cut in A. exact (proj2 (proj2 A) i J).
Qed.
