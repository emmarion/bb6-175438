(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land
 e259_to_i38_budget e307_to_xi2_seed e343_to_e695_law e38_to_e772_index e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e450_to_xi2_site
 e477_to_f03_head e499_to_e512_hit e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e714_to_x04_gap
 e725_space_to_space e732_to_v12_mid e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e764_to_xy4_read
 e774_to_xf2_cut e774_to_xy4_slot2 e786_to_v10_fold e83_to_e89_tokj ex4_to_xv5_root f17_to_h93_rows i02_to_v14_face i03_to_v13_slot i03_to_zf0_contact
 i04_to_v06_grow i04_to_x47_face i12_to_w12_guards i47_to_v14_pinchs v15_to_x01_empty v18_to_w43_level v18_to_xf4_cut w12_to_w14_rootg
 w22_to_xh1_guard w27_to_xt0_tall w41_to_xt7_root x11_to_xt2_root x11_to_xv9_layers xf1_to_xz3_deep xi2_to_xt2_prod.
From L3 Require lin3xv2_cover.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xv5_cover.
(* Two numbers for an occupied root: the level is at least 6 and the root date is large. *)
Import List lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules
 lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Section Cover2.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis (Kz:k=z+7).
Lemma K7 : 6<=k. Proof. clear - Kz. lia. Qed.
Lemma Big : 2*(8*k+64)<=C. Proof. exact (lin3x05_shape.root_big n z Kz). Qed.

End Cover2.
End lin3xv5_cover.

Module lin3ya6_two.
(* The occupied root's row guard at one or two visits up to the slot's own bound.
   slotCap k : contact <= 6 X at C = 1 mod 4 (lin3xv5_root.slots_v), 2 contact <= 11 X at C = 3 mod 4 (lin3xh1_guard.slots_w). One proof serves a stop q'
   = lastTurn or S lastTurn. occ_rootT : the root part at both visits; occ_walk : WalkG. *)
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e671_law lin3e699_guard.
Local Notation mk2 := (markerAt 2).
Local Notation slots := lin3e720_land.slots.
Local Notation contact := lin3x05_guard.contact.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter upperP.
Definition slotCap k : Prop := rootDate k mod 4=1 /\ (contact k<=6*4^Z.of_nat (upperP k))%Z \/ rootDate k mod 4=3 /\ (2*contact k<=11*4^Z.of_nat (upperP k))%Z.
Lemma odd_of C a : a=1 \/ a=3 -> C mod 4=a -> C mod 2=1.
Proof. intros H E. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia. Qed.
Lemma cap_slots k : 6<=k -> 12<=rootDate k -> slotCap k ->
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
 6<=k -> slotCap k -> 2*(8*k+64)<=C -> S C<t -> lin3v13_scan.guardsV d r (S C) (mk2 (S C)) (S t-S C) -> fr<>FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S t)+3<=lin3e714_train.limit (dP d) ->
 lin3v13_link.rowGuardV 9 d r (S C) (mk2 (S C)) (S t) (slots k (S C)) (fr,3) lo hi.
Proof.
 intros C d r K Cap Big Ct Sw Nf Lo Hi.
 destruct (cap_slots k K ltac:(fold C;lia) Cap) as (Bg & _). fold C in Bg.
 unfold lin3v13_link.rowGuardV. cbv zeta.
 assert (Et:S t-S C=S (t-S C)) by lia. rewrite Et in *.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (mk2 (S C)) (S (t-S C))=wideMarker d r t).
 { cbn [lin3e716_iter.savedCount]. replace (S C+(t-S C)) with t by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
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
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Lemma t7 : 6<=k. Proof. clear - Kz. lia. Qed.
Lemma tB : 2*(8*k+64)<=C. Proof. exact (lin3x05_shape.root_big n z Kz). Qed.
Lemma tM : 0<wideMarker d r q. Proof. exact (lin3w23_marker.last_marker k t7 P64). Qed.
Theorem occ_rootT f mm : (contact k<=lin3e9_unit.AP (dP d))%Z -> slotCap k -> lin3xs4_roots.occFront n0 f -> lin3xs4_parts.Vis n0 mm ->
 lin3xs4_product.RootOK n0 mm (lin3xs4_roots.occR n0 f).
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
Theorem occ_walk f mm : (contact k<=lin3e9_unit.AP (dP d))%Z -> slotCap k -> lin3xs4_roots.occFront n0 f -> lin3xs4_stop.StopOK n z mm ->
 lin3xt2_prod.WalkG n0 mm (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 f)).
Proof.
 intros XA Cap Ff St. apply (lin3xv2_cover.old_walk n0 z Kz mm _ St). apply (occ_rootT f mm XA Cap Ff).
 destruct St as (M & fr & qe & h & [(-> & _)|(-> & J & _)] & _);[left;reflexivity|right;exact (conj eq_refl J)].
Qed.

End Two.
End lin3ya6_two.
