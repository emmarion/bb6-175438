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
Definition contact k := let C:=rootDate k in valueAt (lowD k 3) (due k 0) C (markerAt 2 C).
Theorem occ_layers k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> 0<wideMarker d r q -> C mod 2=1 -> (contact k<=AP (dP d))%Z ->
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
     refine (Z.le_trans _ _ _ (mark_order d r C j C (markerAt 2 C) D Cap ltac:(lia) (proj1 Mb) (le_n _) ltac:(lia)) XA).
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
Lemma case_cap k : 7<=k -> lin3x05_site.occCase k -> (contact k<=AP (dP (lowD k 3)))%Z.
Proof.
 intros K [(_ & (_ & R))|(_ & (_ & _ & X) & _)];[|exact X].
 exact (lin3e772_bounds.below_ceiling _ _ _ (proj1 (proj2 (proj1 (bottom_ready k K)))) R).
Qed.
Theorem occ_slots k :
 let C:=rootDate k in 7<=k -> 12<=C -> C mod 2=1 -> (contact k<=4*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 (C mod 4=1 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3) \/
  C mod 4=3 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.FE,3)).
Proof.
 intros C K L Odd X. pose proof (root_date k K) as F. fold C in F.
 assert (XE:(lin3e505_pay.exitPay k C (markerAt 2 C)<=4*4^Z.of_nat (upperP k))%Z).
 { unfold lin3e505_pay.exitPay. rewrite <-(lin3e669_origin.bottom_cash k C ltac:(lia)). exact X. }
 assert (M:C mod 4=1 \/ C mod 4=3).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)). lia. }
 destruct M as [M|M].
 - destruct (lin3x05_slotg.slot_one k C K F L M XE) as [A B]. exact (conj A (or_introl (conj M B))).
 - destruct (lin3x05_slotg.slot_three k C K F L M XE) as [A B]. exact (conj A (or_intror (conj M B))).
Qed.
Theorem occ_guard k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> lin3x05_site.occCase k -> (contact k<=4*4^Z.of_nat (upperP k))%Z -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ markerAt 2 (S C)<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (markerAt 2 (S C)) (S q) (slots k (S C)) (fr,3) lo hi /\
 (C mod 4=1 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3) \/
  C mod 4=3 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.FE,3)).
Proof.
 intros C d r q K Case X4 Big Lq Nf Lo Hi.
 pose proof (lin3x05_site.case_odd k Case) as Odd. fold C in Odd.
 destruct (occ_slots k K ltac:(fold C;lia) Odd X4) as [Bg Fr].
 destruct (occ_layers k K Lq Odd (case_cap k K Case)) as (Cq & Sw). fold C d r q in Cq,Sw.
 split;[exact Cq|]. split;[exact (lin3v10_fold.marker_half (S C))|]. split;[|exact Fr].
 assert (Et:S q-S C=S (q-S C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (markerAt 2 (S C)) (S (q-S C))=wideMarker d r q).
 { unfold lin3e716_iter.savedCount. replace (S C+(q-S C)) with q by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r q);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r q)=(fr,3)).
 { destruct (wideMarker d r q);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
