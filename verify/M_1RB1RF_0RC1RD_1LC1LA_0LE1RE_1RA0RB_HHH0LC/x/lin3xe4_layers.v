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
(* lin3xe4_layers: twin of lin3x05_guard.occ_layers; the cap is asked of the marker C/2 (the last one kept), not of the contact *)
Theorem miss_layers k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> 0<wideMarker d r q -> C mod 2=1 -> (valueAt d r C (C/2)<=AP (dP d))%Z ->
 S C<q /\ lin3v13_scan.guardsV d r (S C) (markerAt 2 (S C)) (S (q-S C)).
Proof.
 intros C d r q K Lm Odd XA.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C K F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 pose proof (room_past k C K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. fold q in Ts.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k K) as [V A]. fold d r in V.
 assert (Pos:forall a,a<=q-S C -> 0<wideMarker d r (S C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (S C+a) 0 (q-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (S C+a+(q-(S C+a))) with q in I by lia. lia. }
 assert (MC:markerAt 2 (S C)=markerAt 2 C) by exact (lin3x05_slot.mark_odd C Odd).
 assert (Mb:markerAt 2 C<=C /\ 2*markerAt 2 C<=C+1).
 { unfold markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (proj1 (Nat.div_exact (C+1) 2 ltac:(lia))).
   pose proof (Nat.Div0.mul_div_le (C+1) 2). pose proof (Nat.div_mod C 2 ltac:(lia)). lia. }
 split;[lia|].
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(lia))|]. split;[exact (Ready a)|]. split.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r,MC. apply lin3e725_tag.tags_before;[exact (lin3i49_form.plain_root k K)|exact (proj1 Mb)|].
     intros j Hj. pose proof V as (D & _ & Cap & _).
     assert (Mh:markerAt 2 C=C/2+1).
     { unfold markerAt. symmetry. apply (Nat.div_unique (C+1) 2 (C/2+1) 0);[lia|]. pose proof (Nat.div_mod_eq C 2). lia. }
     pose proof (Nat.Div0.mul_div_le C 2) as Hc.
     refine (Z.le_trans _ _ _ (mark_order d r C j C (C/2) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) XA).
   + rewrite Nat.add_succ_r. exact (previous_valid k (S C+a) K).
 - destruct a as [|a];cbn [savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Ready 0) as (_ & Fit & _). cbn [savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d r (S C)) (markerAt 2 (S C))) as [Lt|Ge];[left;exact Lt|right].
     split;[lia|exact Y].
   + left. left. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia.
Qed.
