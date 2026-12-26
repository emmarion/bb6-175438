From L3 Require lin3e227_upper lin3e318_three lin3e41_tow lin3e570_row lin3e573_order lin3e652_bound lin3e653_find lin3e659_bound lin3e663_drift lin3e664_head lin3e664_prefix lin3e665_align lin3e672_budget lin3e675_turn lin3e675_zero lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e227_upper lin3e9_unit lin3e41_tow lin3e672_budget.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e108_end.UKg AP lin3b1_jump.LpN.
Local Open Scope nat_scope.
Local Opaque lin3e9_inv.kap.
Local Open Scope nat_scope.
Local Opaque lin3e15_cross.WokG lin3e9_inv.mZ lin3e675_drop.dropAt.
From L3 Require Import lin3e573_order lin3e318_three lin3e653_find lin3e659_bound lin3e663_drift lin3e664_head lin3e664_prefix lin3e665_align lin3e675_turn lin3e675_zero.
Local Open Scope nat_scope.
Local Opaque valueAt capital.
From L3 Require Import lin3e652_bound lin3e570_row.
Local Open Scope nat_scope.
Lemma forced_fit d r u :
 rapid d -> fitsRow d r u (u/2) -> forced d r u.
Proof.
 intros A [J|[_ P]];[|exact (turn_forces _ _ _ A (or_introl P))].
 unfold forced.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2))
   as (_ & [E|E] & _);fold (wideMarker d r u) in E;[lia|apply Z.leb_gt;exact E].
Qed.
Lemma neighbor_pays d r u j :
 viable d r -> rapid d -> j<u -> (AP (dP d)<valueAt d r u j)%Z ->
 (tollL (dP d)<=valueAt d r u (S j))%Z.
Proof.
 intros (V & R & _) (L & K & _) J A. rewrite adjacent by assumption.
 pose proof (aged_mark d r (u-1) j V ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia.
 destruct (two_landings _ R). nia.
Qed.
Theorem first_iff d r u :
 viable d r -> rapid d ->
 (fitsRow d r u (u/2) <-> (tollL (dP d)<=rowPrice d r u)%Z).
Proof.
 intros V R. pose proof (proj1 (usable d r u V)) as M.
 pose proof (Nat.Div0.mul_div_le u 2).
 change (fitsRow d r u (u/2) <-> (tollL (dP d)<=valueAt d r u (u/2))%Z).
 split.
 - intro F. pose proof (forced_fit d r u R F) as T.
   destruct F as [J|[_ P]].
   + refine (Z.le_trans _ _ _ (neighbor_pays d r u _ V R _ T) _);[lia|].
     apply mark_order;try lia;[exact (proj1 V)|exact (proj1 (proj2 (proj2 V)))].
   + refine (Z.le_trans _ _ _ P _). apply mark_order;try lia;[exact (proj1 V)|exact (proj1 (proj2 (proj2 V)))].
 - intro A. unfold fitsRow,pays. destruct (lt_dec (wideMarker d r u) (u/2));[auto|].
   replace (wideMarker d r u) with (u/2) by lia. auto.
Qed.
