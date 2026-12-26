(* lin3ya6_two (stage lin3ya6): THE OCCUPIED ROOT'S ROW GUARD AT ONE OR TWO VISITS UP TO THE SLOT'S OWN BOUND.
   lin3ya3_z_xs4_roots.occ_root had 11/2 X for one visit and 4 X for two.  The second visit asks nothing more of the slot: the 4 X came only from the older slot lemma
   (lin3x05_guard.occ_slots).  Here one proof for a stop q' = lastTurn or S lastTurn, with
     slotCap k : contact <= 6 X at C = 1 mod 4 (lin3xv5_root.slots_v), 2 contact <= 11 X at C = 3 mod 4 (lin3xh1_guard.slots_w).
     occ_rootT : RootOK at both visits;   occ_walk : WalkG;
     k6_closed : the band COUPLED_K6W of lin3xv5_cover (C = 1 mod 4, 16 X < A, 15 A <= 352 X, two visits) has a root part ROOT_OK.
   Level a variable. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xf1_root lin3x05_guard lin3xh1_guard lin3xv5_root lin3xv5_cover lin3ya8_z_xv2_cover lin3ya8_z_xt2_prod lin3ya3_z_xs4_product lin3xs4_product lin3xs4_parts lin3xs4_roots lin3xs6_z_v13_link lin3xs6_z_f10_guard lin3v10_fold lin3v13_scan lin3e725_tag lin3i09_trail lin3i49_form lin3i42_link lin3f27_link lin3i08_join lin3e716_iter lin3e720_land lin3e714_train lin3e773_lower lin3e772_index lin3w43_face lin3w43_root lin3w23_marker lin3w22_mid lin3x05_shape lin3e669_origin lin3ya3_z_xs4_stop lin3e83_law lin3xv2_cover.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e671_law lin3e699_guard.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter upperP.
Local Notation mk2 := (markerAt 2).
Local Notation slots := lin3e720_land.slots.
Local Notation contact := lin3x05_guard.contact.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Definition slotCap k : Prop := rootDate k mod 4=1 /\ (contact k<=6*4^Z.of_nat (upperP k))%Z \/ rootDate k mod 4=3 /\ (2*contact k<=11*4^Z.of_nat (upperP k))%Z.
Lemma odd_of C a : a=1 \/ a=3 -> C mod 4=a -> C mod 2=1.
Proof. intros H E. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia. Qed.
Lemma cap_slots k : 7<=k -> 12<=rootDate k -> slotCap k ->
 lin3i42_link.botOKG (upperP k) (FE,3) (slots k (S (rootDate k))) /\
 (rootDate k mod 4=1 /\ lin3i42_link.botG (FE,3) (slots k (S (rootDate k)))=(F1,3) \/ rootDate k mod 4=3 /\ lin3i42_link.botG (FE,3) (slots k (S (rootDate k)))=(FE,3)).
Proof.
 intros K L [(M & X)|(M & X)].
 - destruct (lin3xv5_root.slots_v k K L M X) as (A & B). exact (conj A (or_introl (conj M B))).
 - exact (lin3xh1_guard.slots_w k K L (odd_of _ 3 (or_intror eq_refl) M) X).
Qed.
(* the guard at any stop q' whose scan is known *)
Theorem guard_at k t (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> slotCap k -> 2*(8*k+64)<=C -> S C<t -> lin3v13_scan.guardsV d r (S C) (mk2 (S C)) (S t-S C) -> fr<>FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S t)+3<=lin3e714_train.limit (dP d) ->
 lin3xs6_z_v13_link.rowGuardV 9 d r (S C) (mk2 (S C)) (S t) (slots k (S C)) (fr,3) lo hi.
Proof.
 intros C d r K Cap Big Ct Sw Nf Lo Hi.
 destruct (cap_slots k K ltac:(fold C;lia) Cap) as (Bg & _). fold C in Bg.
 unfold lin3xs6_z_v13_link.rowGuardV. cbv zeta.
 assert (Et:S t-S C=S (t-S C)) by lia. rewrite Et in *.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (mk2 (S C)) (S (t-S C))=wideMarker d r t).
 { cbn [lin3e716_iter.savedCount]. replace (S C+(t-S C)) with t by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[unfold lin3xs6_z_f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d r t (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r t);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r t)=(fr,3)).
 { destruct (wideMarker d r t);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
Section Two.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Lemma t7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma tB : 2*(8*k+64)<=C. Proof. exact (lin3x05_shape.root_big n z Kz). Qed.
Lemma tM : 0<wideMarker d r q. Proof. exact (lin3w23_marker.last_marker k t7 P64). Qed.
Theorem occ_rootT f mm : (contact k<=lin3e9_unit.AP (dP d))%Z -> slotCap k -> lin3xs4_roots.occFront n0 f -> lin3xs4_parts.Vis n0 mm ->
 lin3ya3_z_xs4_product.RootOK n0 mm (lin3xs4_roots.occR n0 f).
Proof.
 intros XA Cap Ff V. pose proof t7 as K. pose proof tB as Big.
 assert (Od:C mod 2=1) by (destruct Cap as [(M & _)|(M & _)];[exact (odd_of _ 1 (or_introl eq_refl) M)|exact (odd_of _ 3 (or_intror eq_refl) M)]).
 destruct (lin3x05_guard.occ_layers k K tM Od XA) as (Cq & Sw).
 destruct (cap_slots k K ltac:(clear - Big;lia) Cap) as (_ & Sl).
 assert (Fr:lin3i42_link.botG (FE,3) (slots k (S C))=(f,3)).
 { destruct Ff as [(M & ->)|(M & ->)],Sl as [(M' & E)|(M' & E)];try exact E;exfalso;rewrite M in M';discriminate M'. }
 split;[split;[cbn;clear;lia|intro Xe;exfalso;exact (Xe eq_refl)]|]. split;[exact Cq|]. split;[exact (lin3v10_fold.marker_half (S C))|]. split;[exact Fr|]. split;[exact I|].
 intros fr lo hi Nf Lo Hi. rewrite <-(lin3i08_join.root_scale k) in Lo,Hi. destruct V as [->|(-> & Pos)].
 - apply (guard_at k q fr lo hi K Cap Big Cq);[|exact Nf|exact Lo|exact Hi].
   replace (S q-S C) with (S (q-S C)) by (clear - Cq;lia). exact Sw.
 - destruct (lin3xf1_root.occ_plusA k K Od XA Pos) as (_ & _ & Sw2 & _).
   exact (guard_at k (S q) fr lo hi K Cap Big (le_S _ _ Cq) Sw2 Nf Lo Hi).
Qed.
Theorem occ_walk f mm : (contact k<=lin3e9_unit.AP (dP d))%Z -> slotCap k -> lin3xs4_roots.occFront n0 f -> lin3ya3_z_xs4_stop.StopOK n z mm ->
 lin3ya8_z_xt2_prod.WalkG n0 mm (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 f)).
Proof.
 intros XA Cap Ff St. apply (lin3ya8_z_xv2_cover.old_walk n0 z Kz mm _ St). apply (occ_rootT f mm XA Cap Ff).
 destruct St as (M & fr & qe & h & [(-> & _)|(-> & J & _)] & _);[left;reflexivity|right;exact (conj eq_refl J)].
Qed.
(* K6, widened form of lin3xv5_cover, at every stop *)
Theorem high_ok mm : C mod 4=1 -> (16*X<A)%Z -> (15*A<=352*X)%Z -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm.
Proof.
 intros M Lo Hi. pose proof t7 as K. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as X0.
 pose proof (lin3ya8_z_xv2_cover.X_big n0 z Kz) as XB.
 pose proof (proj1 (lin3e669_origin.bottom_ready k K)) as V. pose proof (proj1 (proj2 V)) as Reg.
 assert (Sc:dP (lowD k 3)=P) by (symmetry;exact (lin3i08_join.root_scale k)).
 assert (X0':(0<=contact k)%Z).
 { pose proof (lin3w22_mid.upper_big k K) as G. change (2^20)%Z with 1048576%Z in G. lia. }
 assert (Pr:lin3e773_lower.retryPrice (lowD k 3) (contact k)).
 { split;[exact X0'|]. unfold lin3e773_lower.retryBand,lin3e772_index.chargeAt. cbv zeta. rewrite Sc. right. split;lia. }
 pose proof (proj1 (lin3e773_lower.retry_limits _ _ Reg Pr)) as XA.
 apply (lin3ya8_z_xv2_cover.old_ok n0 z Kz mm (S C) (lin3xs4_roots.occR n0 F1)).
 - intro Vi. apply (occ_rootT F1 mm XA);[left;split;[exact M|lia]|exact (or_introl (conj M eq_refl))|exact Vi].
 - exact (lin3xs4_roots.occ_law n0 F1 (lin3w43_face.enter_high n K M (conj (odd_of _ 1 (or_introl eq_refl) M) Pr))).
Qed.
Theorem k6_closed mm : lin3xv5_cover.COUPLED_K6W n0 mm -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm.
Proof. intros (M & (Lo & Hi & _) & _). exact (high_ok mm M Lo Hi). Qed.
End Two.
