(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb e105_to_e107_skel e105_to_e707_train e110_to_h08_path e16_to_e16_chk e17_to_f74_low
 e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget
 e30_to_e40_chk e318_to_e675_turn e343_to_e695_law e395_to_e761_measure e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head
 e491_to_e706_join e499_to_e512_hit e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e714_to_x04_gap e715_to_v19_ctwo
 e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear
 e786_to_v10_fold f17_to_h93_rows i02_to_v14_face i03_to_v13_slot i03_to_zf0_contact i04_to_v06_grow i04_to_x47_face i12_to_w12_guards
 i47_to_v14_pinchs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v15_empty.
Import lin3e9_unit lin3e38_sz lin3e38_lvl lin3e105_skel lin3e714_train lin3e546_gate lin3e504_update lin3e718_law lin3b2_rle lin3e20_zone lin3e41_tow
 lin3e227_upper lin3e318_three lin3e525_tick lin3e570_row lin3e573_order lin3e659_bound lin3e663_drift lin3e9_inv lin3e716_iter lin3e223_place
 lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e669_origin lin3e716_empty lin3e695_law lin3e696_last lin3e670_initial lin3e715_saved
 lin3e787_seed lin3e787_visit lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3e720_land lin3e786_switch lin3f16_older
 lin3e93_sweep lin3f18_sweep.
Local Opaque valueAt rootDate wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Lemma mk_even C : C mod 2=0 -> markerAt 2 C=C/2.
Proof.
 intro E. unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia.
Qed.
Local Transparent valueAt.
Lemma empty_not_first k C : 6<=k -> rootEmpty k C -> ~rootFirst k C /\ ~rootFull k C.
Proof.
 intros K [Ev X].
 assert (NF:~rootFirst k C).
 { intro F. destruct (bottom_ready k K) as [V A]. change (rapid (lowD k 3)) in A.
   rewrite (mk_even C Ev) in X.
   destruct F as [T|[Od _]];[|lia].
   cbv zeta in T. unfold rowPrice in T. unfold valueAt in X.
   change (upperP k) with (dP (lowD k 3)) in X.
   destruct A as (_ & _ & _ & _ & T0 & _). lia. }
 split;[exact NF|]. intro Fu. exact (NF (lin3i09_seed.full_first k C Ev Fu)).
Qed.
Local Opaque valueAt.
Definition emptySlot k : lin3e257_budget.fields :=
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 let '(n,G,_,b):=slots k C in (n,sixGap (dP d),Some (lin3e716_empty.extraPay d r C (markerAt 2 C) G),b).
Theorem empty_layers k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 6<=k -> 0<wideMarker d r q -> rootEmpty k C ->
 S C<q /\ lin3h97_scan.guardsW d r (S C) (S (markerAt 2 C)) (S (q-S C)).
Proof.
 intros C d r q K Lm E.
 destruct (empty_not_first k C K E) as [NF _].
 assert (Gap:seedGap k) by (intro X;contradiction).
 assert (Case:seedCase k (S C) (S (markerAt 2 C))) by (right;right;split;[exact E|split;reflexivity]).
 destruct (seed_keep k _ _ K Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (room_past k C K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. fold q in Ts.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k K) as [V A].
 assert (Pos:forall a,a<=q-S C -> 0<wideMarker d r (S C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (S C+a) 0 (q-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (S C+a+(q-(S C+a))) with q in I by lia. lia. }
 split;[lia|].
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(lia))|]. split;[exact (Ready a)|]. split.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. pose proof (Pos 0 ltac:(lia)) as P0. rewrite Nat.add_0_r in P0.
     exact (proj2 (first_row k _ _ K Case Gap P0)).
   + rewrite Nat.add_succ_r. exact (previous_valid k (S C+a) K).
 - left. destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. pose proof (Pos 0 ltac:(lia)) as P0. rewrite Nat.add_0_r in P0.
     exact (proj1 (first_row k _ _ K Case Gap P0)).
   + destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia.
Qed.
Lemma hold_cap P (G:N) a :
 RegSz P -> (64*p4 P+4<=Z.of_N G)%Z -> (0<=a<=AP P)%Z ->
 (Z.of_N (lin3e288_reserve.hold P G a)=Z.of_N G-4+4*a-(KR P+tollL P) /\
  Z.of_N G-4-64*p4 P<=Z.of_N (lin3e288_reserve.hold P G a)<=Z.of_N G)%Z.
Proof.
 intros R Lo [A0 A1]. destruct (lin3f54_fee.cost_band P R) as [[C0 C1] _].
 pose proof (KR_R P R) as K. pose proof (UK_R P R) as U'. pose proof (AP_R P R) as Ap.
 pose proof (L_A P R) as L. pose proof (n_A P R) as N.
 unfold lin3e288_reserve.hold,gz. unfold tollL in *.
 revert Lo C0 C1 K U' Ap L N A0 A1.
 generalize (lin3d25_window.UoN P+lin3s6_kd.KdC P)%Z,(KR P),(AP P),(Z.of_N (lin3b1_jump.LpN P)),(4^Z.of_nat P)%Z,(p4 P),(Z.of_N G),(Z.of_nat P).
 intros u kr ap l x p g pp Lo C0 C1 K U' Ap L N A0 A1.
 rewrite Z2N.id by lia. split;lia.
Qed.
Lemma hold_res P (G:N) a :
 RegSz P -> (64*p4 P+4<=Z.of_N G)%Z -> (0<=a<=AP P)%Z ->
 lin3e105_skel.rN (lin3e288_reserve.hold P G a)=lin3e105_skel.rN G.
Proof.
 intros R Lo A. destruct (hold_cap P G a R Lo A) as [E _].
 destruct (lin3f54_fee.cost_band P R) as [_ Cm].
 apply Z.mod_divide in Cm;[|lia]. destruct Cm as [c Cm].
 unfold lin3e105_skel.rN. f_equal. apply N2Z.inj. rewrite !N2Z.inj_mod. change (Z.of_N 4) with 4%Z.
 rewrite E,Cm.
 replace (Z.of_N G-4+4*a-c*4)%Z with (Z.of_N G+(a-1-c)*4)%Z by ring.
 apply Z_mod_plus_full.
Qed.
Lemma top_value k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> (0<=valueAt d r C (markerAt 2 C))%Z.
Proof.
 intros C d r K. pose proof (root_date k K) as F. fold C in F.
 destruct (bottom_ready k K) as [V A]. change (rapid d) in A.
 assert (Mj:markerAt 2 C<S C).
 { pose proof (bottom_age k C K F). unfold markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. }
 assert (Lim:(dM d<valueAt d r C (markerAt 2 C))%Z).
 { pose proof (proj2 F) as NL. rewrite (limit_iff k C ltac:(lia)) in NL.
   unfold d,r. rewrite bottom_price by lia. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
   apply Z.nle_gt. exact NL. }
 destruct A as (_ & _ & M0 & _). lia.
Qed.
Lemma extra_hold d r u m G :
 lin3e716_empty.extraPay d r u m G=lin3e288_reserve.hold (dP d) G (valueAt d r u m).
Proof. reflexivity. Qed.
Theorem empty_slots_zero k :
 let C:=rootDate k in
 6<=k -> rootEmpty k C -> 12<=C -> C mod 4=0 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (emptySlot k) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.FV,3).
Proof.
 intros C K E L M. pose proof (root_date k K) as F. fold C in F.
 pose proof (top_value k K) as X0. cbv zeta in X0. fold C in X0.
 destruct E as [_ X1].
 unfold emptySlot. cbv zeta. fold C. rewrite (lin3i20_kinds.slots_zero k C L M). cbv zeta.
 set (u:=S (finalCall C)).
 assert (V:4*u+7<C).
 { unfold u,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 pose proof (lin3i20_kinds.rich_tagged _ _ (lin3e724_origin.return_price k C u K F V)) as T.
 rewrite extra_hold. change (dP (lowD k 3)) with (upperP k).
 match type of T with lin3e715_saved.taggedGap _ ?g => set (G:=g) in * end.
 set (x:=valueAt (lowD k 3) (due k 0) C (markerAt 2 C)) in *.
 pose proof (regPL k 1 ltac:(lia)) as R. change (RegSz (upperP k)) in R.
 pose proof (lin3f54_fee.next_scale (upperP k)) as S4.
 pose proof (lin3e714_train.big_price (upperP k) ltac:(pose proof (proj1 R);lia)) as B.
 destruct T as [[G0 G1] Gr].
 assert (Lo:(64*p4 (upperP k)+4<=Z.of_N G)%Z) by lia.
 destruct (hold_cap (upperP k) G x R Lo (conj X0 X1)) as [_ [H0 H1]].
 pose proof (hold_res (upperP k) G x R Lo (conj X0 X1)) as Hr.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
   unfold lin3i42_link.feeRange. lia.
 - cbn [lin3i42_link.botG fst snd]. rewrite Hr,Gr. reflexivity.
Qed.
Theorem empty_slots_two k :
 let C:=rootDate k in
 6<=k -> rootEmpty k C -> 12<=C -> C mod 4=2 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (emptySlot k) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.F1,3).
Proof.
 intros C K E L M. pose proof (root_date k K) as F. fold C in F.
 pose proof (top_value k K) as X0. cbv zeta in X0. fold C in X0.
 destruct E as [_ X1].
 pose proof (lin3i09_slots.root_slots_two k C K F L M) as W.
 pose proof (lin3v15_mid.two_gap_big k C K F L M) as Lo.
 unfold emptySlot. cbv zeta. fold C.
 rewrite (lin3i09_slots.slots_two k C L M) in W,Lo |- *. cbv zeta in W,Lo |- *.
 destruct W as (_ & D4 & Ga & Pb & Ch & Rb).
 rewrite extra_hold. change (dP (lowD k 3)) with (upperP k).
 set (x:=valueAt (lowD k 3) (due k 0) C (markerAt 2 C)) in *.
 match type of Ga with lin3e722_place.priceA _ ?g => set (G:=g) in * end.
 pose proof (regPL k 1 ltac:(lia)) as R. change (RegSz (upperP k)) in R.
 pose proof (lin3e714_train.big_price (upperP k) ltac:(pose proof (proj1 R);lia)) as B.
 destruct Ga as [[G0 G1] Gr].
 destruct (hold_cap (upperP k) G x R ltac:(lia) (conj X0 X1)) as [_ [H0 H1]].
 pose proof (hold_res (upperP k) G x R ltac:(lia) (conj X0 X1)) as Hr.
 split;[|reflexivity].
 split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (conj Pb (conj Ch Rb))].
 split;[lia|]. rewrite Hr. exact Gr.
Qed.
Theorem empty_guardV k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 6<=k -> rootEmpty k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 lin3i42_link.botOKG (dP d) (lin3f27_link.FE,3) (emptySlot k) ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ S (markerAt 2 C)<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (S (markerAt 2 C)) (S q) (emptySlot k) (fr,3) lo hi.
Proof.
 intros C d r q K E Big Lq Nf Bg Lo Hi.
 destruct (empty_layers k K Lq E) as (Cq & Sw). fold C d r q in Cq,Sw.
 split;[exact Cq|].
 split.
 { destruct E as [Ev _]. rewrite (mk_even C Ev).
   pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (S C) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S C) 2 ltac:(lia)). lia. }
 assert (Et:S q-S C=S (q-S C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (S (markerAt 2 C)) (S (q-S C))=wideMarker d r q).
 { unfold lin3e716_iter.savedCount. replace (S C+(q-S C)) with q by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact (lin3v13_scan.guards_V _ _ _ _ _ Sw)|].
 split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r q);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r q)=(fr,3)).
 { destruct (wideMarker d r q);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
Theorem empty_slots k :
 let C:=rootDate k in
 6<=k -> rootEmpty k C -> 12<=C ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (emptySlot k) /\
 (C mod 4=0 /\ lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.FV,3) \/
  C mod 4=2 /\ lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.F1,3)).
Proof.
 intros C K E L. pose proof E as [Ev _].
 assert (M:C mod 4=0 \/ C mod 4=2).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)).
   pose proof (Nat.div_mod C 2 ltac:(lia)). lia. }
 destruct M as [M|M].
 - destruct (empty_slots_zero k K E L M) as [A B]. exact (conj A (or_introl (conj M B))).
 - destruct (empty_slots_two k K E L M) as [A B]. exact (conj A (or_intror (conj M B))).
Qed.
Theorem empty_guard k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 6<=k -> rootEmpty k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ S (markerAt 2 C)<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (S (markerAt 2 C)) (S q) (emptySlot k) (fr,3) lo hi /\
 (C mod 4=0 /\ lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.FV,3) \/
  C mod 4=2 /\ lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(lin3f27_link.F1,3)).
Proof.
 intros C d r q K E Big Lq Nf Lo Hi.
 destruct (empty_slots k K E ltac:(lia)) as [Bg Fr].
 destruct (empty_guardV k fr lo hi K E Big Lq Nf Bg Lo Hi) as (A & B & G).
 exact (conj A (conj B (conj G Fr))).
Qed.
End lin3v15_empty.

Module lin3v16_mfour.
Import List lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e257_measured lin3e259_index lin3e41_tow lin3e221_loop
 lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e787_visit lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt
 lin3e91_chain lin3e787_site lin3e705_gate lin3e716_turn lin3e716_rear lin3e716_iter.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition uWide n : nat := turnsLeft (S n) (tailPairs (lastTurn (level n))).
Lemma turns_wide n :
 lin3v08_fold.uT n<=uWide n+2 /\ uWide n<=lin3v08_fold.uT n+2.
Proof.
 unfold uWide,lin3v08_fold.uT,lin3e705_end.turnsLeft,lin3e705_gate.tailPairs.
 generalize (cntA (S n) false),(lin3e705_end.leftCount (S n)),(lastTurn (level n)). intros c l q.
 pose proof (Nat.div_mod_eq (c-2*(18+4*q+2)-l) 2) as E1.
 pose proof (Nat.mod_upper_bound (c-2*(18+4*q+2)-l) 2 ltac:(lia)) as E2.
 pose proof (Nat.div_mod_eq (c-2*(18+4*S q)-l) 2) as E3.
 pose proof (Nat.mod_upper_bound (c-2*(18+4*S q)-l) 2 ltac:(lia)) as E4.
 revert E1 E2 E3 E4.
 generalize ((c-2*(18+4*q+2)-l)/2),((c-2*(18+4*q+2)-l) mod 2),((c-2*(18+4*S q)-l)/2),((c-2*(18+4*S q)-l) mod 2).
 intros. lia.
Qed.
End lin3v16_mfour.

Module lin3x01_empty.
Import lin3e714_train lin3e20_zone lin3e41_tow lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e716_turn lin3e716_iter
 lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e670_initial lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law
 lin3e663_rate lin3f16_older lin3f18_sweep.
Local Notation mk2 := (markerAt 2).
Local Opaque lin3e573_order.valueAt rootDate wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Theorem layer_plus k u m :
 let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 6<=k -> u<=q -> lin3h97_scan.guardsW d r u m (S (q-u)) ->
 lin3e716_iter.canKeep d r (S q) (wideMarker d r q) -> 0<wideMarker d r (S q) ->
 lin3h97_scan.guardsW d r u m (S (S q)-u).
Proof.
 intros d r q K U Sw Kp Pos. replace (S (S q)-u) with (S (S (q-u))) by lia.
 intros a A. destruct (Nat.eq_dec a (S (q-u))) as [E|E].
 - subst a. cbv zeta.
   change (savedCount d r u m (S (q-u))) with (wideMarker d r (u+(q-u))).
   replace (u+S (q-u)) with (S q) by lia. replace (u+(q-u)) with q by lia.
   split;[exact Pos|]. split;[exact Kp|].
   split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|]. left.
   destruct (Sw (q-u) ltac:(lia)) as (_ & Kq & _). cbv zeta in Kq.
   destruct Kq as (_ & _ & Fo & _). replace (u+(q-u)) with q in Fo by lia.
   destruct (bottom_ready k K) as [(D & _ & C & _) _].
   pose proof (proj2 (next_bar d r q 0 D C eq_refl Fo)) as B.
   change (retreat 0) with 17 in B. lia.
 - exact (Sw a ltac:(lia)).
Qed.
Lemma empty_keep k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> rootEmpty k C ->
 forall t,lin3e716_iter.canKeep d r (S C+t) (savedCount d r (S C) (S (mk2 C)) t).
Proof.
 intros C d r K E.
 assert (Case:seedCase k (S C) (S (mk2 C))) by (right;right;split;[exact E|split;reflexivity]).
 exact (proj2 (seed_keep k _ _ K Case)).
Qed.
Lemma empty_before k : 6<=k -> S (rootDate k)<=lastTurn k.
Proof.
 intro K. pose proof (root_date k K) as F.
 pose proof (room_past k _ K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. pose proof (last_small k) as Ls. lia.
Qed.
Theorem empty_plus k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 6<=k -> rootEmpty k C -> 0<wideMarker d r (S q) ->
 S C<q /\ 0<wideMarker d r q /\ lin3e716_iter.canKeep d r (S q) (wideMarker d r q) /\
 lin3h97_scan.guardsW d r (S C) (S (mk2 C)) (S (S q)-S C).
Proof.
 intros C d r q K E Pos.
 pose proof (empty_before k K) as U. fold C q in U.
 pose proof (empty_keep k K E) as Ready. cbv zeta in Ready. fold C d r in Ready.
 assert (Lq:0<wideMarker d r q).
 { destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
   destruct (bottom_ready k K) as [(D & _ & B0 & _) _].
   pose proof (proj2 (next_bar d r q 0 D B0 eq_refl Fo)) as B. lia. }
 destruct (lin3v15_empty.empty_layers k K Lq E) as (Cq & Sw). fold C d r q in Cq,Sw.
 pose proof (Ready (S (q-S C))) as Kp. cbn [savedCount] in Kp.
 replace (S C+S (q-S C)) with (S q) in Kp by lia. replace (S C+(q-S C)) with q in Kp by lia.
 split;[exact Cq|]. split;[exact Lq|]. split;[exact Kp|].
 exact (layer_plus k (S C) (S (mk2 C)) K U Sw Kp Pos).
Qed.
Theorem empty_guard2 k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 let sv:=lin3v15_empty.emptySlot k in
 6<=k -> rootEmpty k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r (S q) -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S (S q))+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ S (mk2 C)<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (S (mk2 C)) (S (S q)) sv (fr,3) lo hi /\
 (C mod 4=0 /\ lin3i42_link.botG (lin3f27_link.FE,3) sv=(lin3f27_link.FV,3) \/
  C mod 4=2 /\ lin3i42_link.botG (lin3f27_link.FE,3) sv=(lin3f27_link.F1,3)).
Proof.
 intros C d r q sv K E Big Pos Nf Lo Hi.
 destruct (lin3v15_empty.empty_slots k K E ltac:(fold C;lia)) as [Bg Fr].
 destruct (empty_plus k K E Pos) as (Cq & Lq & _ & Sw). fold C d r q in Cq,Lq,Sw.
 split;[exact Cq|].
 split.
 { destruct E as [Ev _]. rewrite (lin3v15_empty.mk_even C Ev).
   pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (S C) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S C) 2 ltac:(lia)). lia. }
 split;[|exact Fr].
 assert (Et:S (S q)-S C=S (S q-S C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et in *.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (S (mk2 C)) (S (S q-S C))=wideMarker d r (S q)).
 { unfold lin3e716_iter.savedCount. replace (S C+(S q-S C)) with (S q) by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact (lin3v13_scan.guards_V _ _ _ _ _ Sw)|].
 split;[exact (lin3e725_tag.emitted_tags d r (S q) (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r (S q));[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r (S q))=(fr,3)).
 { destruct (wideMarker d r (S q));[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
End lin3x01_empty.
