(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e108_to_xv8_fall e221_to_e308_gate e270_to_e615_leaf e318_to_i23_rows e39_to_w48_pow e495_to_e498_short e678_to_e695_band
 e9_to_e16_pi.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e695_drop.
Import lin3e227_upper lin3e9_unit lin3e9_inv lin3e108_end lin3e41_tow lin3e316_wide lin3e675_drop lin3e678_scale lin3e695_band.
Local Opaque UKg AP mZ dropScale dropAt.
Theorem aligned_drop d x :
 let P:=dP d in let K:=dropScale (UKg P-x) in
 wide d -> (x mod mZ (dh d)=dc d)%Z ->
 (AP P<x<tollL P)%Z -> dropAt P x K.
Proof.
 intros P K [R W] X B. fold P in W.
 destruct (band_lands P (dh d) (dc d) x ltac:(change (16<=dP d);pose proof (proj1 R);lia) W X B) as [J L]. fold K in J,L.
 destruct W as (_ & H & _). split;[fold P;lia|exact L].
Qed.
End lin3e695_drop.

Module lin3e695_turn.
Import lin3e9_inv lin3e41_tow lin3e39_inst lin3e573_order lin3e579_speed lin3e555_order lin3e665_align.
Local Open Scope nat_scope.
Local Opaque mZ valueAt.
Definition markedFrom d r u :=
 forall v j,u<=v -> j<=u/2 -> (valueAt d r v j mod mZ (dh d)=dc d)%Z.
Definition compatible d :=
 forall x,(mZ (dh d) | capital d x)%Z -> (x mod mZ (dh d)=dc d)%Z.
(* A retained marker j at a later visit v has at least u-u/2 plain
   steps. Their power of the row multiplier alone fills the window. *)
Lemma marked_age d r u i : LvD d -> compatible d -> dlam d=lamT i ->
 S (dh d)<=speed i*(u-u/2) -> markedFrom d r u.
Proof.
 intros D C L A v j U J. pose proof (Nat.Div0.mul_div_le u 2).
 apply C. rewrite mass_mark by (assumption || lia). unfold gainAt. rewrite L.
 apply Z.divide_mul_l,Z.divide_mul_r,scale_age.
 eapply Nat.le_trans;[exact A|apply Nat.mul_le_mono_l;lia].
Qed.
Theorem durable_marked d r u : lin3e316_wide.wide d -> markedFrom d r u -> durable d r u.
Proof.
 intros Wd M v i Hv Hi B. exact (lin3e316_wide.wide_lands d Wd _ (M v i Hv Hi) B).
Qed.
End lin3e695_turn.

Module lin3e695_edge.
Import lin3e227_upper lin3e9_unit lin3e41_tow lin3e672_budget lin3e573_order lin3e318_three lin3e653_find lin3e659_bound lin3e663_drift lin3e664_head
 lin3e664_prefix lin3e665_align lin3e675_zero lin3e652_bound lin3e570_row.
Local Opaque AP valueAt.
Lemma forced_fit d r u :
 rapid d -> fitsRow d r u (u/2) -> forced d r u.
Proof.
 intros (_ & _ & _ & _ & T & _) [J|[_ P]];[|exact (Z.lt_le_trans _ _ _ T P)].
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
(* If an earlier price exceeded AP, its successor would already
   pay the toll. This works for every marker on every viable row. *)
Lemma before_toll d r u h :
 viable d r -> rapid d -> h<=u -> (valueAt d r u h<tollL (dP d))%Z ->
 forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z.
Proof.
 intros V A H X i I. split;[exact (floor_at d r u i V ltac:(lia))|].
 apply Z.nlt_ge. intro Past.
 pose proof (neighbor_pays d r u i V A ltac:(lia) Past) as N.
 pose proof (mark_order d r u (S i) u h (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) H (le_n _) I).
 lia.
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
End lin3e695_edge.
