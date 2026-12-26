From L3 Require lin3xt2_site lin3x11_guard lin3x10_mergeroot lin3h98_mass lin3e42_fast lin3e227_upper lin3xe3_num lin3e38_sz.
From L3 Require lin3e505_pay lin3e725_tag lin3e772_bounds lin3f10_guard lin3f27_link lin3i09_trail lin3i42_link lin3i49_form lin3v10_fold lin3v13_link lin3v13_scan lin3x05_site lin3x05_slot lin3x05_slotg.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e714_train lin3e718_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e663_drift lin3e664_head lin3e675_zero lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3e720_land lin3f16_older.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Local Open Scope nat_scope.
(* lin3xt2_layers (part law, MISSING ROOT at an EVEN date): the prices of the root row from date S C on, marker C/2 kept, up to ANY last date Q whose first marker is still visible.
   Twin of lin3xe4_layers.miss_layers (odd C); at an even date the marker before the contact is paid because the contact is under the toll. *)
Lemma even_mark C : C mod 2=0 -> markerAt 2 C=C/2 /\ S C/2=C/2 /\ 2*(C/2)=C.
Proof.
 intro E. pose proof (Nat.div_mod C 2 ltac:(lia)) as D. rewrite E in D.
 assert (S C/2=C/2) by (symmetry;apply (Nat.div_unique (S C) 2 (C/2) 1);lia).
 unfold markerAt. rewrite Nat.add_1_r. lia.
Qed.
Lemma even_prices k : let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> C mod 2=0 -> (AP (upperP k)<valueAt d r C (C/2)<lin3e227_upper.tollL (upperP k))%Z -> forall j,j<C/2 -> (valueAt d r C j<=AP (dP d))%Z.
Proof.
 intros C d r K Ev (X1 & X2) j Hj. change (dP d) with (upperP k).
 destruct (bottom_ready k K) as [V A]. fold d in V. pose proof V as (D & _ & Cap & _). destruct (even_mark C Ev) as (_ & _ & E2).
 pose proof (proj1 (proj2 V)) as Rg. change (dP d) with (upperP k) in Rg.
 pose proof (lin3x10_mergeroot.toll_three (upperP k) Rg) as T3. pose proof (lin3h98_mass.ap_low (upperP k) Rg) as Al.
 assert (A0:(0<=AP (upperP k))%Z).
 { pose proof (lin3e38_sz.A_big _ Rg). lia. }
 assert (T:(3*valueAt d r C (C/2-1)<=valueAt d r C (S (C/2-1)))%Z).
 { apply lin3x11_guard.third_marker;[exact D| | |lia|].
   - exact (proj1 (proj2 A)).
   - vm_compute. discriminate.
   - replace (S (C/2-1)) with (C/2) by lia. lia. }
 replace (S (C/2-1)) with (C/2) in T by lia.
 pose proof (mark_order d r C j C (C/2-1) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) as O. lia.
Qed.
Theorem even_layers k Q :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> S C<Q -> 0<wideMarker d r Q -> C mod 2=0 -> (AP (upperP k)<valueAt d r C (C/2)<lin3e227_upper.tollL (upperP k))%Z ->
 lin3v13_scan.guardsV d r (S C) (markerAt 2 C) (S (Q-S C)).
Proof.
 intros C d r K Sq Lm Ev XA.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (lin3xt2_site.next_any k C K F) as Ready. cbv zeta in Ready. fold d r in Ready.
 destruct (bottom_ready k K) as [V A]. fold d r in V.
 destruct (even_mark C Ev) as (Mh & _ & E2).
 assert (Pos:forall a,a<=Q-S C -> 0<wideMarker d r (S C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (S C+a) 0 (Q-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (S C+a+(Q-(S C+a))) with Q in I by lia. lia. }
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(lia))|]. split;[exact (Ready a)|]. split.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. apply lin3e725_tag.tags_before;[exact (lin3i49_form.plain_root k K)|lia|].
     intros j Hj. rewrite Mh in Hj. exact (even_prices k K Ev XA j Hj).
   + rewrite Nat.add_succ_r. exact (previous_valid k (S C+a) K).
 - destruct a as [|a];cbn [savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Ready 0) as (_ & Fit & _). cbn [savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d r (S C)) (markerAt 2 C)) as [Lt|Ge];[left;exact Lt|right].
     split;[lia|exact Y].
   + left. left. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia.
Qed.
