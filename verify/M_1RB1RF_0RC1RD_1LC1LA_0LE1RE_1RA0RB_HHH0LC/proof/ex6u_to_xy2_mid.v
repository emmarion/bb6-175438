(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e126_to_e402_gate
 e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e208_to_e371_end e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial
 e224_to_e483_uniform e226_to_e354_exit e227_to_e335_child e227_to_e610_mature e229_to_e302_slope e22_to_e55_even e231_to_x06_open e232_to_e493_land
 e234_to_h08_back e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e272_to_e317_one e272_to_h69_last
 e27_to_e38_up e289_to_f80_f31_ten e290_to_e549_weight e30_to_e40_chk e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e38_to_e772_index
 e395_to_e761_measure e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head
 e491_to_e706_join e492_to_e500_up e493_to_e497_balance e495_to_e498_late e499_to_e512_hit e558_to_h89_step e570_to_e617_path e586_to_e762_edge
 e610_to_h07_all e630_to_e674_lift e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e679_to_e695_base
 e687_to_x04_spent e697_to_h22_four e714_to_x04_gap e725_space_to_space e72_to_e76_stop e734_to_x03_tape e736_to_x05_slot e741_to_v11_wordall
 e74_to_e196_spill e756_to_i22_rear e76_to_e121_irr e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range
 e92_to_e509_factor ex1_to_ya1_cond ex6_to_h24_blank ex6u_c_i35_to_x03_v_i35_chain ex6u_to_i31_laws ex6u_to_i31_tower ex6u_to_xb1_scan
 ex6u_to_xt1_lroot ex6u_to_xt1_lscan ex6u_to_xw8_marg f17_to_h93_rows f29_to_v23_size h09_to_h50_depth h18_to_h32_touch h20_to_h30_restart
 h32_to_x21_row h68_to_x12_v_i40_rows i03_to_v13_slot i03_to_zf0_contact i12_to_w12_guards i32_to_i35_ten i42_to_xy3_slot w27_to_xt0_tall
 x07_to_x29_debris x11_to_xx1_num x28_to_ya7_exit.
From L3 Require lin3x32_rootp.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.

Module lin3x17_rootq.
Import Znumtheory Zpow_facts lin3e35_kap lin3e9_unit lin3f10_guard lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow
 lin3e20_zone lin3e288_reserve lin3e42_fast lin3e525_tick lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Opaque lin3e227_relay.balanceAt.
Local Transparent lin3e675_zero.fitsRow.
Section Line.
Variables (n m L:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation C := (4*m+14).
Hypothesis K : 7<=ka.
Hypothesis Ready : lin3x08_ready.rootReady n (S C).
Hypothesis Lim : forall Q, Q<=C -> RLt ka Q.
Hypothesis Late : S C<=L.
Hypothesis Zero : (valueAt d0 r0 L 0<=APz (dP d0))%Z.
Lemma pl0 : lin3e725_tag.plainRow d0 r0. Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 (PeanoNat.Nat.lt_le_incl _ _ K) x).
Qed.
Lemma mark_c : markerAt 2 C=2*m+7.
Proof. unfold lin3e259_index.markerAt. rewrite <-(Nat.div_unique (C+1) 2 (2*m+7) 1) by (clear;lia). clear. lia. Qed.
Lemma mark_s : markerAt 2 (S C)=2*m+8.
Proof. unfold lin3e259_index.markerAt. replace (S C+1) with ((2*m+8)*2) by (clear;lia). rewrite Nat.div_mul by (clear;lia). clear. lia. Qed.
Lemma pos_all a : a<=L-S C -> 0<wideMarker d0 r0 (S C+a).
Proof.
 intro Le. destruct Ready as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 assert (Pq:0<wideMarker d0 r0 L) by (apply lin3i43_root.pos_wide;[clear - Late;lia|exact Zero]).
 destruct (Keep a) as (_ & _ & Fo & _).
 pose proof (proj2 (lin3e663_drift.drift d0 r0 (S C+a) 0 (L-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I0.
 replace (S C+a+(L-(S C+a))) with L in I0 by (clear - Le Late;lia). clear - I0 Pq. lia.
Qed.
Theorem root_layers : lin3v13_scan.guardsV d0 r0 (S C) (markerAt 2 (S C)) (S (L-S C)).
Proof.
 destruct Ready as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 intros a J. cbv zeta.
 split;[exact (pos_all a ltac:(clear - J;lia))|]. split;[exact (Keep a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r,mark_s. apply lin3e725_tag.tags_before;[exact pl0|clear;lia|].
     intros j Hj. exact (lin3h98_mass.limit_under true ka C j K (Lim C (le_n _)) ltac:(rewrite mark_c;clear - Hj;lia)).
   + rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags d0 r0 (S C+a) pl0).
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Keep 0) as (_ & Fit & _). cbn [lin3e716_iter.savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d0 r0 (S C)) (markerAt 2 (S C))) as [Lt|Ge];[left;exact Lt|right].
     split;[apply Nat.le_antisymm;assumption|exact Y].
   + left. left. destruct (Keep a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar d0 r0 (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof (pos_all (S a) ltac:(clear - J;lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. clear - Dn Z. lia.
Qed.
Lemma three_adv Q1 Q2 Q3 (d:nat) (G:N) :
 @advance true ka Q3 (@advance true ka Q2 (@advance true ka Q1 (startRow d G)))=
 (S (S d),lin3e525_tick.sixGap (upperP ka),
  Some (lin3e271_full.train_cost (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka Q2) (S d)) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka Q3) (S d))),
  Some (lin3e288_reserve.save (upperP ka) G (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka Q1) d) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka Q2) (S d)))).
Proof. rewrite lin3h99_nine.two_adv. reflexivity. Qed.
Theorem root_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_mid.cutRow n m 3) /\ lin3x07_lend.frontV (lin3x03_mid.cutRow n m 3)=(F1,3).
Proof.
 assert (E:lin3x03_mid.cutRow n m 3=@advance true ka (S (S (2*((2*m+4)+2)))) (@advance true ka (S (2*((2*m+4)+2))) (@advance true ka (2*((2*m+4)+2))
   (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))))) by reflexivity.
 rewrite three_adv in E. rewrite E. clear E.
 assert (H:forall Q,Q<=2*(2*m+4)+6 -> RLt ka Q) by (intros Q HQ;apply Lim;clear - HQ;lia).
 split;[|reflexivity].
 assert (R:lin3e42_fast.RegA (upperP ka)) by exact (lin3e42_fast.regA_PL ka 1 ltac:(clear - K;lia)).
 assert (D:upperP ka mod 4=0) by (replace (upperP ka) with ((PK ka+2)*4) by (unfold upperP,Pnx;clear;lia);apply Nat.Div0.mod_mul).
 assert (Ea:forall v j,2<=v -> v<=2*(2*m+4)+6 -> j=markerAt 2 v ->
   lin3e722_price.earlyPrice (upperP ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka v) j)).
 { intros v j L1 U ->. exact (lin3h99_price.early_gen ka v K L1 (H v U)). }
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5).
 destruct (lin3h99_price.tops ((2*m+4)+2)) as (_ & T6 & _).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) R D (Ea (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (Ea (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2) (Ea (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (Ea (2*((2*m+4)+2)) ((2*m+4)+2) ltac:(clear;lia) ltac:(clear;lia) T4) as Pa.
 pose proof (Ea (S (2*((2*m+4)+2))) (S ((2*m+4)+2)) ltac:(clear;lia) ltac:(clear;lia) ltac:(rewrite T5;f_equal;clear;lia)) as Pb.
 pose proof (Ea (S (S (2*((2*m+4)+2)))) (S ((2*m+4)+2)) ltac:(clear;lia) ltac:(clear;lia) ltac:(rewrite T6;f_equal;clear;lia)) as Pc.
 pose proof (lin3e724_save.saved_price (upperP ka) _ _ _ R D Pa Pb Zr) as S0. cbv zeta in S0. rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[reflexivity|]. change (dP d0) with (upperP ka).
 split;[exact (lin3e722_place.good_fee (upperP ka) _ _ R D Pb Pc)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
End Line.
End lin3x17_rootq.

Module lin3x32_line.
Import lin3e573_order lin3e257_measured lin3e259_index lin3e41_tow lin3e221_loop lin3e9_unit lin3e20_zone lin3e716_iter.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lin3e699_guard.lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition slotFront (t0:nat) : lin3f27_link.front := match t0 with 0=>FE | 1=>FV | _=>F1 end.
End lin3x32_line.

Module lin3ex6u_c_x06_open.
Import Individual62 lin3r_rules lin3e96_ind lin3e17_val lin3e72_ind lin3e91_irr lin3e112_cls lin3e112_join lin3e202_path lin3e216_room
 lin3e226_descent lin3e213_train lin3e36_res lin3e203_ret lin3e213_pair lin3e203_parent lin3e201_apply lin3e201_law lin3e216_five lin3e218_space
 lin3e218_zero lin3e218_return lin3e221_loop lin3e92_inv lin3e370_prime lin3h04_relay lin3e225_path lin3e226_space lin3e227_start lin3e25_body
 lin3e20_zone lin3h05_relay lin3e354_exit lin3e354_rear lin3e532_budget lin3e93_sweep lin3h07_width lin3h04_contact lin3h03_start lin3e498_cross
 lin3e494_front lin3e494_place lin3e495_res lin3e492_quick lin3e225_contact lin3e360_open lin3e493_land lin3e223_return lin3e223_cycle lin3e224_class
 lin3e221_place lin3e223_place lin3h21_width lin3i26_tests lin3i26_chain lin3i26_open lin3x06_open.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma tests26 ka : 20<=ka /\ lin3x21_open.openTest ka=true ->
 next_test_at ka 9 2 6=true /\ next_test_at ka 17 4 6=true /\
 lin3e498_short.high_test ka 9 0 (widthY ka)=(true,true) /\ upper_res ka 9 0 1=3%Z.
Proof.
 intros [K A]. unfold lin3x21_open.openTest in A. apply Bool.andb_true_iff in A. apply proj1 in A. unfold youngTest in A. destruct (lin3e498_short.high_test ka 9 0 (widthY ka)) as [a b].
 rewrite !Bool.andb_true_iff in A. destruct A as (((A1 & A2) & A3 & A4) & A5).
 subst a b. split;[exact A1|]. split;[exact A2|]. split;[reflexivity|].
 apply Z.eqb_eq. exact A5.
Qed.
Lemma window26 ka : 20<=ka /\ lin3x21_open.openTest ka=true ->
 lin3e498_cross.highWindow ka (widthY ka) (ka+5) (upper_res ka 9 0 (S (widthY ka))).
Proof.
 intro K. apply (proj1 (lin3e498_num.high_numeric ka 9 0 (widthY ka) ltac:(lia)
   ltac:(unfold upperP,widthY;pose proof (lin3e38_win.P2_ka ka ltac:(lia));destruct (ka =? 22);[lia|];destruct (ka =? 23);lia))).
 exact (proj1 (proj2 (proj2 (tests26 ka K)))).
Qed.
Theorem open_from_contactY n Fb g r src e b Y Hh :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in
 let V:=contactV n e b Y in let m:=count0 z V (contactB n e b Y) in
 20<=ka /\ lin3x21_open.openTest ka=true -> lin3e25_body.Fin r -> lin3e218_space.ample (exitSize n) g ->
 (0<=V)%Z -> (Z.of_nat m<=110*p4 z)%Z -> (196*p4 z<=Z.of_nat (residue0 z V Hh))%Z ->
 (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g ->
    lin3e218_space.slack z2 Hh) ->
 (Z.of_nat (residue0 z V Hh)<=Z.of_nat g)%Z -> (3*p4 z<=Z.of_nat m)%Z ->
 src -[tm]->+ lin3e494_place.returned ka 7 0 (from_index (S n) Fb 9) m (frozen0 z (residue0 z V Hh) r) ->
 irr_taggedY n Fb g r src.
Proof.
 intros ka z0 V0 m0 (K8 & K17) Rf Big Vp Mup Res Sl2 Up M Run.
 subst m0 V0 z0.
 assert (K:3<=ka) by (unfold ka;lia).
 destruct (exit_scale n) as (_ & _ & Es).
 set (z:=lin3e218_return.depth n) in *.
 set (V:=contactV n e b Y) in *.
 set (m:=count0 z V (contactB n e b Y)) in *.
 set (G:=residue0 z V Hh) in *.
 set (R:=frozen0 z G r) in *.
 destruct (tests26 ka (conj K8 K17)) as (T1 & T2 & _ & R4).
 destruct (early_data ka 9 2 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & [A0 _] & Cap9 & _).
 assert (Rm:(0<=remT ka 9 2)%Z) by lia.
 pose proof (lin3h04_relay.placed_gap n 9 m M Rm) as Wb. fold ka z in Wb.
 pose proof (placed_cap_exp n m Mup
   (small_rem_exp ka 9 K ltac:(unfold lin3e92_inv.expOK;lia) Cap9)) as Wcap. fold ka z in Wcap.
 set (l:=from_index (S n) Fb 25).
 assert (Z1:S (S (sizeM ka))<=z)
   by (unfold z,lin3e218_return.depth,lin3e216_five.height,lin3e203_parent.sizeV,sizeM,PEof,ka;lia).
 destruct (open_chain ka m l R z 6 6 (widthY ka) ltac:(clear - K8 ka;lia) Z1 (deep_upper n)
   (train_funds n m M) Wb (open_width ka 6 ltac:(clear - K8 ka;lia) ltac:(clear;lia)) T1
   (open_width ka 6 ltac:(clear - K8 ka;lia) ltac:(clear;lia)) T2 (height26 ka ltac:(clear - K8 ka;lia)) (window26 ka (conj K8 K17)))
   as (s & x & u & v & rho & aa & C1 & C2 & (Ylo & Yeq) & YW & Bd & Z0 & Resid & Chain).
 cbv zeta in C1,C2,Ylo,Yeq,YW,Bd,Z0,Resid,Chain.
 set (y:=upperRemainder ka s (cycleRear ka 9 0 (gapAfter ka 9 0 m))) in *.
 set (dd:=balanced ka (remT ka 9 2)) in *.
 assert (Yup:(Z.of_nat y<=120*p4 z)%Z) by lia.
 assert (M4:(dd mod 4=3)%Z).
 { pose proof (Resid 1 ltac:(pose proof (open_width ka 6 ltac:(clear - K8 ka;lia) ltac:(clear;lia));(clear - H K8 ka;lia))) as Q.
   rewrite R4 in Q. exact Q. }
 destruct (high_width_band n dd y rho aa l (stripe ka 23 4) (bigToken u v) G r Bd Z0 (conj Ylo Yup) Res)
   as (Rdy & Dd & A1 & t & cost & Wd & h & J & Len & Vv & Gh & Width & Run4 & Ret).
 assert (C4:cost<=4) by (destruct J as (? & ? & ? & ? & _ & _ & C4 & _);exact C4).
 pose proof (exit_funds2 n V Hh cost h Vp
   (Sl2 (exitSize n) ltac:(unfold z,lin3e218_return.depth in Es;(clear - Es;lia)) Big) C4 Gh) as Funds.
 pose proof (stop_limit_band n _ _ _ _ _ Bd Yup J) as Z9.
 destruct (exit_width n _ Wd h Dd Len Vv ltac:(clear - Funds;lia)
    (lin3e225_contact.highLeft l (stripe ka 23 4) (bigToken u v)) (3+t) r Z9)
   as (y2 & b2 & End & Token & Price & Bound & Sum).
 match type of Price with (_=_-?cc)%Z => assert (Cost:(cc<=16*p4 (exitSize n))%Z) end.
 { pose proof (four_pos (exitSize n)) as P4.
   destruct (exit_width n _ Wd (Z.to_nat (32*p4 (exitSize n))) Dd Len Vv ltac:(clear - P4;lia)
    (lin3e225_contact.highLeft l (stripe ka 23 4) (bigToken u v)) (3+t) r Z9)
    as (y3 & b3 & _ & _ & Pr3 & Bd3 & _). clear - Bd3 P4 Pr3 dd y;lia. }
 pose proof (exit_funds3 n V Hh cost h Vp
   (Sl2 (exitSize n) ltac:(unfold z,lin3e218_return.depth in Es;(clear - Es;lia)) Big) C4 Gh) as Funds3.
 destruct (lin3x06_young.start_young n Fb b2 y2 r u v (conj K8 K17) C2 (proj1 Token) Rf)
   as (Rt & dst2 & Tl & P1 & Rel). change (level n) with ka in P1.
 exists y2,b2,Rt,dst2. exists e. exists b,Y,Hh,s. cbv zeta. fold z V m. change (level n) with ka.
 unfold remainderAt. fold y.
 split;[exact Token|]. split;[exact Bound|]. split.
 { pose proof (lin3e226_descent.train_floor _ _ _ (parent_range n _ Dd)) as Tf.
   pose proof (charge_floor (childP n) cost ltac:(destruct (exit_scale n) as (P1' & _);unfold childP in *;(clear - P1';lia))) as Cf.
   pose proof (four_pos (S (exitSize n))) as P4.
   unfold lin3e226_descent.exitCost in Price. fold G in Up. clear - Tf Cf P4 Price Gh Up. lia. }
 split.
 { pose proof (incoming_mod3 ka dd y K M4 Bd) as Mass.
   assert (Pos:0<G) by (pose proof (four_pos z);(clear - G H Res z;lia)).
   destruct J as (? & ? & ? & ? & _ & Born & _).
   pose proof (after_fee z V Hh cost h Born Pos Gh) as Gap.
   rewrite Width in Sum. change (level n) with ka in *. clearbody y. clear - Sum Mass Gap. lia. }
 split.
 { intros res Le0 Am.
   pose proof (Sl2 res ltac:(unfold z,lin3e218_return.depth in Es;(clear - Es Le0;lia)) Am) as Sl3.
   pose proof (compare_p4 _ _ Le0) as Cp. pose proof (four_pos (exitSize n)) as P4.
   assert (Pw:(0<=lin3e203_ret.power (exitSize n))%Z) by (unfold lin3e203_ret.power;apply Z.pow_nonneg;(clear;lia)).
   unfold lin3e532_budget.creditAt,lin3e218_space.slack in *. clear - Sl3 Cp P4 Pw Funds3 Cost Price. lia. }
 split;[exact Tl|]. split.
 - eapply progress_trans;[exact Run|].
   rewrite peel_open. change (level n) with ka.
   eapply progress_trans;[exact Chain|].
   eapply progress_trans;[exact Run4|]. eapply progress_trans;[exact Ret|].
   eapply progress_trans;[exact End|exact P1].
 - exact Rel.
Qed.
Theorem irr_openY n Fb g r src :
 let ka:=S (S n)+2 in
 8<=i0K ka -> 20<=ka /\ lin3x21_open.openTest ka=true -> lin3e25_body.Fin r ->
 lin3e218_space.ample (exitSize n) g ->
 irr_started n Fb g r src -> irr_taggedY n Fb g r src.
Proof.
 intros ka J8 K17 Rf Big Start.
 destruct (exit_scale n) as (_ & _ & Es).
 assert (Room:lin3e218_space.ample (lin3e218_return.depth n) g).
 { pose proof (compare_p4 _ _ (proj1 Es)). unfold lin3e218_space.ample in *. lia. }
 destruct (early_exact3 n Fb g r src J8 Room Start)
   as (e & b & Y & Hh & (Vp & Mup & Res & Sl2 & Up) & M & Run).
 exact (open_from_contactY n Fb g r src e b Y Hh K17 Rf Big Vp Mup Res Sl2 Up M Run).
Qed.
Theorem open_entryY n u Fb gd g r src :
 let ka:=S (S n)+2 in
 Nat.even n=false -> 8<=ka<=17 \/ 20<=ka /\ lin3x21_open.openTest ka=true ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 lin3e201_law.needed (t0 n)<=g -> roomV (t0 n) g ->
 lin3e218_space.ample (exitSize n) g -> lin3e25_body.Fin r ->
 src -[tm]->+ DthAt (S n) Fb true gd (at_B n g r) ->
 irr_taggedY n Fb g r src.
Proof.
 intros ka Odd [K|K] D F Gr Big Rf B.
 - apply tagged_young;[change (level n) with ka;(clear - K ka;lia)|]. exact (open_entry n u Fb gd g r src Odd K D F Gr Big Rf B).
 - pose proof (irr_start n u Fb gd g r src Odd D F Gr B) as Start.
   apply (irr_openY n Fb g r src);[|exact K|exact Rf|exact Big|exact Start].
   fold ka. unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia.
Qed.
Theorem open_far26 n u Fb gd g res r src :
 let ka:=S (S n)+2 in let e:=exitSize n in
 Nat.even n=false -> 8<=ka<=17 \/ 20<=ka /\ lin3x21_open.openTest ka=true ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 lin3e201_law.needed (t0 n)<=g -> roomV (t0 n) g ->
 lin3e218_space.ample (exitSize n) g -> lin3e25_body.Fin r ->
 src -[tm]->+ DthAt (S n) Fb true gd (at_B n g r) ->
 exitSize n<=res -> lin3e218_space.ample res g ->
 exists c y b, src -[tm]->+ c /\
 (p4 e<=Z.of_nat y<=16*p4 e)%Z /\ (16*p4 e<=Z.of_nat b)%Z /\
 (Z.of_nat b<=Z.of_nat g+5*Z.of_nat (childP n))%Z /\ lin3e532_budget.creditAt res e b /\
 lin3h09_side.irrFar n Fb true e b r 0 (zStart (level n) y) c.
Proof.
 intros ka e Odd K D F Gr Big Rf B Le Am.
 destruct (open_entryY n u Fb gd g r src Odd K D F Gr Big Rf B)
   as (y & b & Rt & dst & e0 & b0 & Y & Hh & s & Yb & Bb & Ub & _ & Cr & T & Run & Relay).
 exists dst,y,b. split;[exact Run|]. split;[exact Yb|]. split;[exact Bb|]. split;[exact Ub|].
 split;[exact (Cr res Le Am)|]. split;[exact Rf|]. exists Rt. split;[exact T|].
 exact Relay.
Qed.
End lin3ex6u_c_x06_open.

Module lin3i28_inst.
Import Znumtheory Zpow_facts lin3e221_loop lin3e226_space lin3e20_zone lin3e223_place lin3i25_sizes lin3i25_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma farE_up e C J k : 2<=e -> farE e C J<=farE e C (J+k).
Proof.
 intro H. induction k as [|k IH];[rewrite Nat.add_0_r;apply le_n|].
 replace (J+S k) with (S (J+k)) by lia. destruct (farE_mono e C (J+k) H). lia.
Qed.
Lemma band_first n res : 9<=level n -> irrBand n res ->
 exitSize n<=res /\ farX (exitSize n) (Pnx (upperP (level n))) 1+3<=res.
Proof.
 intros K B. unfold irrBand in B. pose proof (exit_ten n) as T.
 assert (H:2<=exitSize n) by lia.
 pose proof (farE_up (exitSize n) (Pnx (upperP (level n))) 2 (level n-6) H) as U.
 replace (2+(level n-6)) with (level n-4) in U by lia.
 destruct (farE_mono (exitSize n) (Pnx (upperP (level n))) 1 H) as (A1 & A2).
 pose proof (farE_up (exitSize n) (Pnx (upperP (level n))) 0 1 H) as U0. change (0+1) with 1 in U0.
 change (farE (exitSize n) (Pnx (upperP (level n))) 0) with (exitSize n) in U0.
 revert B U A1 A2 U0. generalize (farE (exitSize n) (Pnx (upperP (level n))) 1). generalize (farE (exitSize n) (Pnx (upperP (level n))) (level n-4)).
 generalize (farE (exitSize n) (Pnx (upperP (level n))) 2). generalize (farX (exitSize n) (Pnx (upperP (level n))) 1).
 intros. lia.
Qed.
End lin3i28_inst.

Module lin3i31_inst.
Import Znumtheory Zpow_facts lin3e221_loop lin3e532_budget lin3e226_space lin3h30_ladder lin3h17_e546_gate lin3h22_values.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Theorem rect_law n kc jc kk : 9<=level n ->
 lin3i28_link.rectLaw n kc jc kk (72*4^(level n-6)-6) (36*4^(level n-6)).
Proof. intros K. exact (lin3i31_line.two_window (level n) kc jc kk K). Qed.
End lin3i31_inst.

Module lin3i41_tenc.
Import lin3e83_law Znumtheory Zpow_facts lin3r_rules lin3f07_parent lin3e221_loop lin3e532_budget lin3e93_sweep lin3e92_crossz lin3e41_tow
 lin3e226_space lin3h30_ladder lin3e39_inst lin3e20_zone lin3e223_place lin3h17_e546_gate lin3h22_values lin3e41_fin lin3e302_pure lin3h32_line
 lin3h32_rows lin3h36_four lin3i27_grow lin3i27_rect lin3i31_tower lin3i34_ten lin3i25_sizes lin3i25_band.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Section Rows.
Variables (n kc jc kk:nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K ka kc jc kk).
Local Notation C := (Pnx (lin3e223_place.upperP ka)).
Local Notation W5 := (factor (dP (e4 (level n) 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 (level n) (coefAt 4 1))).
Local Notation WG := (WT (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) W5).
Theorem ten_closedF FbN res fc m0 y (mid:Q*tape) v r0 X kd hd bb st :
 let M:=(ka-6)%nat in let f:=farX (exitSize n) C (ka-4) in let e1:=(2+v+f)%nat in
 (9<=ka)%nat -> liftsAt ka -> (m0<=ka-6)%nat ->
 creditAt res (exitSize n) fc -> irrBand n res -> (Z.of_nat fc<p4 (f-3))%Z -> lin3e249_guard.scales5 f v ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 gapOK n fc m0 y ->
 (2*rowP C (S (S M))+9<=e1)%nat -> (e1+5<=rowP C (S (S (S M))))%nat ->
 irrGrown n d2 (dscG ka) FbN (lin3f07_parent.endTail st) m0 y mid ->
 exists dst, mid -[tm]->+ dst /\ lin3i41_tenf.irrTenF n d2 (dscG ka) FbN M kd e1 dst.
Proof.
 intros M f e1 K Lf Hm Cr Band Top K5 Mg Kn GO He1 He2 G.
 pose proof (t_big ka ltac:(lia)) as T.
 apply (lin3i41_tenf.irr_grown_tenF n d2 (W2 ka) (208*4^(ka-6)+48) (104*4^(ka-6)+24) (dscG ka) FbN res fc m0 y mid v r0 X kd hd bb st
   (WG (ka-6)%nat) 9 4 Hm).
 - intros i Hi. split;[|exact (lin3i31_tower.tower_ok n kc jc kk i K Lf ltac:(lia))].
   apply (lin3i34_ten.line_ten n kc jc kk _ _ K).
   pose proof (Nat.pow_le_mono_r 4 i (ka-6) ltac:(lia) ltac:(lia)) as Pi. lia.
 - apply (lin3i34_ten.line_ten n kc jc kk _ _ K). lia.
 - exact (lin3i31_tower.tower_ok n kc jc kk _ K Lf (le_n _)).
 - exact (lin3i35_ten.tower_ten n kc jc kk K Lf).
 - pose proof (lin3e92_crossz.pK_big ka ltac:(lia)) as B. unfold lin3e83_law.pK in B. lia.
 - exact Cr.
 - exact Band.
 - exact Top.
 - exact K5.
 - exact Mg.
 - exact Kn.
 - exact GO.
 - exact (regA_row ka _ ltac:(lia)).
 - exact He1.
 - exact He2.
 - exact G.
Qed.
End Rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3i35_chain.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation childClock := lin3e570_ready.childClock.
Section Rows.
Variables (n kc jc kk:nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K ka kc jc kk).
Local Notation x3 := (childClock (d3K (level n) 17 17 0) (am (level n) 0)).
Local Notation W5 := (factor (dP (e4 (level n) 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 (level n) (coefAt 4 1))).
Local Notation WG := (WT (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) W5).
Theorem rects_ten : (9<=ka)%nat -> liftsAt ka ->
 forall i, (i<=ka-6)%nat -> rowRect (dscG ka (S i)) (WG i)
   (childClock (lowD d2 (dscG ka) (S i)) (lowR n d2 (dscG ka) (S i))) (UfN (ka-6) i) (KfN (ka-6) i).
Proof.
 intros K Lf. pose proof (t_big ka ltac:(lia)) as T.
 pose proof (lin3i35_ten.three_exact ka K Lf) as R3.
 set (M:=(ka-6)%nat) in *.
 assert (PM:(2*M<=4^M)%nat) by (clear;generalize M;intro m;induction m as [|m IH];[cbn;lia|rewrite Nat.pow_succ_r';pose proof (Nat.pow_nonzero 4 m ltac:(lia));lia]).
 assert (RL1:RL ka (4*(211*4^M)+24)) by (apply (lin3i34_line.root_wide ka _ K);fold M;lia).
 assert (RL2:RL ka (4*(211*4^M+9)+24)) by (apply (lin3i34_line.root_wide ka _ K);fold M;lia).
 pose proof (lin3ex6u_c_x03_v_i35_chain.tower_exact ka 0 M (3*4^M) (211*4^M) x3 K ltac:(unfold M;lia)
   ltac:(rewrite !Nat.pow_succ_r';lia) ltac:(rewrite !Nat.pow_succ_r';lia) RL1 RL2 R3) as TR.
 cbv zeta in TR.
 intros i Hi. destruct (TR i Hi) as (R & _). rewrite (clock_eq n kc jc kk i) in R. exact R.
Qed.
End Rows.
End lin3i41_tenc.

Module lin3x06_line.
Import Znumtheory Zpow_facts lin3r_rules lin3f07_parent lin3e203_parent lin3e221_loop lin3e218_return lin3e218_space lin3e532_budget lin3e226_space
 lin3e201_apply lin3h12_join lin3h30_ladder lin3e20_zone lin3e223_place lin3h17_e546_gate lin3h22_values lin3e216_room lin3e41_fin lin3i25_sizes
 lin3i25_band lin3i28_inst lin3i31_tower.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation handFacts := lin3v17_lopen.handFacts.
Theorem line_open_ten26 n j Pr (res:nat) (src dst0:Q*tape) :
 let ka:=level n in let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in
 let M:=ka-6 in let f:=farX e C (ka-4) in
 Nat.even n=false -> 9<=ka -> lin3ex6u_c_x06_base.openLevel ka -> liftsAt ka -> irrBand n res ->
 handFacts n Pr ->
 src -[tm]->+ dst0 -> lin3f85_top.endStateM n Pr res dst0 ->
 exists (FbN:N) kd hd v len st r X b0 (dst:Q*tape),src -[tm]->+ dst /\ Pr kd hd (S v) len /\
  lin3e714_reserve.margin r X kd hd (S v) b0 st /\
  lin3i41_tenf.irrTenF n (lin3e41_fin.d3K ka j j 0) (dscG ka) FbN M kd (2+v+f) dst.
Proof.
 intros ka e C M f Odd K Op Lf Band HF Run End.
 pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 destruct (band_first n res ltac:(clear - K T ka;lia) Band) as (Le & Fit).
 destruct End as (G & gd & len & st & r & X & kd & hd & y0 & b0 & Eg & -> & F & Am & EG & R & HX & Mg & HP).
 pose proof (proj1 (lin3e201_apply.sizes n)) as T20.
 assert (Sz:lin3e203_parent.sizeV (lin3e201_apply.t0 n)<=res).
 { pose proof (proj2 (proj2 (lin3e226_space.exit_scale n))) as D. unfold lin3e218_return.depth in D. lia. }
 destruct (lin3h12_join.ample_room (lin3e201_apply.t0 n) res G T20 Sz Am) as (Need & Room).
 assert (Big:lin3e218_space.ample (exitSize n) G).
 { pose proof (lin3e216_room.compare_p4 _ _ Le). unfold lin3e218_space.ample in *. clear - Am EG H K T ka;lia. }
 destruct (lin3ex6u_c_x06_open.open_far26 n _ _ gd G res _ src Odd ltac:(change (S (S n)+2) with ka;unfold lin3ex6u_c_x06_base.openLevel in Op;destruct Op as [Op|[Op1 Op2]];[left;lia|right;split;[lia|exact Op2]]) Eg Need Room Big F Run Le Am)
   as (c & y & b & R1 & Yb & Bb & Ub & Cr & Far).
 assert (E:(Z.of_nat G=Z.of_nat len+lin3f07_parent.endGap st+lin3f77_gap.entryK n)%Z).
 { rewrite <-lin3f77_gap.gap_split. apply lin3f77_gap.tonat_pos;[exact EG|].
   pose proof (lin3e111_conv.p4_pos res) as P. unfold lin3e218_space.ample in Am. clear -Am P. lia. }
 pose proof (lin3f77_gap.endGap_high r X kd hd y0 b0 st R HX Mg) as Hg.
 destruct (lin3i31_laws.carry_law n K) as [jc Ca].
 destruct (lin3i28_link.open_to_grown n jc jc 0 j j 0 (dscG ka) _ (lin3f07_parent.endTail st) y b res _ _ c K Op
   Ca (lin3i31_laws.birth_law n K) (lin3i31_inst.rect_law n j j 0 K) ltac:(fold ka;(clear - K T ka;lia)) ltac:(fold ka;(clear - K T ka;lia))
   Yb Cr Fit Far) as (g & mid & Run2 & Gr & Gp).
 destruct (HF kd hd y0 len HP) as (Kn & v & -> & (K5 & _) & He1 & He2 & Cap).
 pose proof (Cap G b ltac:(clear -E Hg;lia) Ub) as CapB.
 destruct (lin3i41_tenc.ten_closedF n j j 0 _ res b 0 g mid v r X kd hd b0 st K Lf (Nat.le_0_l _) Cr Band CapB K5 Mg Kn Gp He1 He2 Gr)
   as (dst & Run3 & Tn).
 eexists. exists kd. exists hd. exists v. exists len. exists st. exists r. exists X. exists b0. exists dst.
 split;[exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R1 Run2) Run3)|].
 split;[exact HP|]. split;[exact Mg|exact Tn].
Qed.
Lemma open_mod ka : lin3ex6_open.openReady ka -> ka mod 4=1 -> lin3ex6u_c_x06_base.openLevel ka.
Proof.
 intros K H. unfold lin3ex6u_c_x06_base.openLevel. destruct (le_gt_dec ka 17) as [L|L];[left;exact L|right]. split;[pose proof (Nat.div_mod_eq ka 4);lia|].
 pose proof (Nat.div_mod_eq ka 4) as E. rewrite H in E.
 destruct (le_gt_dec ka (70+4)) as [L7|L7].
 - assert (A:In ka (seq 20 11++seq 33 6++seq 40 22++seq 63 4++seq 68 10)).
   { rewrite !in_app_iff,!in_seq. assert (D:ka<>31 /\ ka<>32 /\ ka<>39) by lia. lia. }
   exact (proj1 (forallb_forall _ _) lin3x21_open.open_test_all ka A).
 - exact (K ltac:(lia) H).
Qed.
End lin3x06_line.

Module lin3xg2_call.
(* the stack as one fact (endsCall) and the orbit record midOrbitG *)
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3h05_origin lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr
 lin3e41_fin lin3e525_tick lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h18_cycle lin3h22_values lin3v20_mid.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Section Call.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation DL := (2*m+4).
Hypothesis Lim : forall Q, Q<=4*m+11 -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Lemma lim0 : forall Q, Q<2*(DL+2)+0 -> @rootLimit true ka Q.
Proof. intros Q H. apply Lim. clear - H. lia. Qed.
Lemma room0 : forall Q, Q<2*(DL+2)+0 -> lin3h05_origin.roomAtO true n Q.
Proof. intros Q H. apply Room. clear - H. lia. Qed.
End Call.
End lin3xg2_call.

Module lin3ya7_step.
(* One line step, with the root as a law and the rows as links.
   guard_any : the root row's guard at any root whose dates are ready; one proof for ordinary, empty, lean, Low and High roots. Only the price tags at
   the first turn are asked of the root. rootLaw n m CR h Br f : what a root kind has to give: dates, first tags, the way from the child call to the
   refusal, and the foot of the root row (slot or debris Br, front f above it). winOK : the sizes the stop needs; win_pass, win_late give them for the
   endings. *)
Import lin3r_rules lin3b2_rle lin3e35_kap Znumtheory Zpow_facts lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3ya7_exit.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation limit := lin3e714_train.limit.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Definition footConc n CR h (Br:list run->list run) (f:lin3i42_link.gfront) mm q s : Prop :=
 exists obj len e q',lin3i03_meter.StepM s obj len e /\ lin3i42_link.stateG 10 (Pnx (upn n)) f q' e /\
  q<=q'+1 /\ q'<=q+rowGrow (d0 n) (r0 n) CR mm /\ q+(mm-CR)*(upn n+3)<=q'+1 /\
  forall T,den (rearAfter (d0 n) (r0 n) CR h (mm-CR) (Br T)) 0inf=obj (den T 0inf).
(* the foot of the root row, below its passes *)
Definition rootFoot (n CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop := forall mm fr lo hi q s,
 CR<mm -> fr<>FV -> lin3x11_rowm.rowGuardM 9 (d0 n) (r0 n) CR h mm (fr,3) lo hi -> lo<=q<=hi ->
 lin3h97_link.frontS 9 (upn n) fr (q+savedAt n CR h mm) s -> footConc n CR h Br f mm q s.
Definition rootLaw (n m CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop :=
 readyAt n CR h /\ h<=CR/2+1 /\ lin3e725_tag.pricesFit (d0 n) (r0 n) CR h /\
 (forall FbN ws X c,lin3w09_root.callEnd n m FbN ws X c -> exists c1,c -[tm]->* c1 /\ refusedAt n CR h (Br (rowsRuns ws X)) FbN c1) /\
 rootFoot n CR h Br f.
Section Guard.
Variables (n CR h L:nat).
Local Notation ka := (level n).
Hypothesis K : 7<=ka.
Hypothesis RR : readyAt n CR h.
Hypothesis Tags : lin3e725_tag.pricesFit (d0 n) (r0 n) CR h.
Hypothesis Late : CR<=L.
Hypothesis Zero : (valueAt (d0 n) (r0 n) L 0<=lin3e9_unit.AP (upn n))%Z.
Hypothesis Big : 2*(8*ka+64)<=CR.
Local Transparent lin3e675_zero.fitsRow.
Lemma pl0 : lin3e725_tag.plainRow (d0 n) (r0 n).
Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 (PeanoNat.Nat.lt_le_incl _ _ K) x).
Qed.
Lemma pos_last : 0<wideMarker (d0 n) (r0 n) L.
Proof. apply lin3i43_root.pos_wide;[clear - Late Big;lia|exact Zero]. Qed.
Lemma pos_all a : a<=L-CR -> 0<wideMarker (d0 n) (r0 n) (CR+a).
Proof.
 intro Le. destruct RR as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A]. pose proof pos_last as Pq.
 destruct (Keep a) as (_ & _ & Fo & _).
 pose proof (proj2 (lin3e663_drift.drift (d0 n) (r0 n) (CR+a) 0 (L-(CR+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I0.
 replace (CR+a+(L-(CR+a))) with L in I0 by (clear - Le Late;lia). clear - I0 Pq. lia.
Qed.
Theorem layers_any : lin3v13_scan.guardsV (d0 n) (r0 n) CR h (S (L-CR)).
Proof.
 destruct RR as (_ & Keep & _). destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 intros a J. cbv zeta.
 split;[exact (pos_all a ltac:(clear - J;lia))|]. split;[exact (Keep a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r. exact Tags.
   + rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags (d0 n) (r0 n) (CR+a) pl0).
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Keep 0) as (_ & Fit & _). cbn [lin3e716_iter.savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker (d0 n) (r0 n) CR) h) as [Lt|Ge];[left;exact Lt|right].
     split;[apply Nat.le_antisymm;assumption|exact Y].
   + left. left. destruct (Keep a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar (d0 n) (r0 n) (CR+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof (pos_all (S a) ltac:(clear - J;lia)) as Z.
     rewrite (Nat.add_succ_r CR a) in Z |- *. clear - Dn Z. lia.
Qed.
Lemma saved_last : savedAt n CR h (S L)=wideMarker (d0 n) (r0 n) L.
Proof. exact (saved_next n CR h L Late). Qed.
Theorem guard_any (fr:lin3f27_link.front) lo hi : fr<>FV -> Pnx (upn n)+39<=lo -> hi+rowGrow (d0 n) (r0 n) CR (S L)+3<=limit (upn n) ->
 lin3x11_rowm.rowGuardM 9 (d0 n) (r0 n) CR h (S L) (fr,3) lo hi /\ 0<savedAt n CR h (S L) /\ lin3e725_tag.pricesFit (d0 n) (r0 n) (S L) (savedAt n CR h (S L)).
Proof.
 intros Nf Lo Hi. pose proof layers_any as Sw. pose proof pos_last as Pq. pose proof saved_last as Sv. unfold savedAt in Sv.
 assert (Et:S L-CR=S (L-CR)) by (clear - Late;lia).
 assert (Ok:lin3h97_row.rowOK (d0 n) (r0 n) CR).
 { destruct (lin3h95_scale.root_lean (d0 n) (r0 n) ka CR (PeanoNat.Nat.lt_le_incl _ _ K) (lin3h95_root.root_sizeL ka 3) (lin3h95_root.root_lam ka 3)
     (lin3h95_root.root_kap ka 3) pl0 (proj2 (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K))) Big) as (_ & HA & HB & HC).
   split;[|exact (conj (lin3e695_base.root_lined ka (PeanoNat.Nat.lt_le_incl _ _ K)) (conj HA (conj HB HC)))]. exact (big_up n K). }
 split;[|rewrite saved_last;split;[exact Pq|exact (lin3e725_tag.emitted_tags (d0 n) (r0 n) L pl0)]].
 unfold lin3x11_rowm.rowGuardM. cbv zeta. rewrite Sv. rewrite Et.
 split;[unfold lin3f10_guard.rOK;clear;lia|]. split;[unfold lin3f10_guard.rOK;clear;lia|].
 split;[exact (proj1 Ok)|]. split;[intros _;exact Ok|]. split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags (d0 n) (r0 n) L pl0)|].
 split;[destruct (wideMarker (d0 n) (r0 n) L);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker (d0 n) (r0 n) L)=(fr,3)).
 { destruct (wideMarker (d0 n) (r0 n) L);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Lo|exact Hi].
Qed.
End Guard.
(* the two feet *)
Theorem foot_slot n CR h v : h<=CR/2+1 -> lin3i42_link.botOKG (upn n) (FE,3) v -> rootFoot n CR h (lin3e729_slots.slotRuns (upn n) v) (lin3i42_link.botG (FE,3) v).
Proof.
 intros Hh Sl mm fr lo hi q s Um Nf G Q F.
 assert (Gv:lin3v13_link.rowGuardV 9 (d0 n) (r0 n) CR h mm v (fr,3) lo hi).
 { destruct G as (R0 & R1 & L & Ok & Gd & Pf & Ga & Gb & Lo & Hi). unfold lin3v13_link.rowGuardV. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[exact L|]. split;[exact Ok|]. split;[exact Gd|]. split;[exact Pf|]. split;[exact Ga|]. split;[exact Gb|].
   split;[|exact (conj Lo Hi)]. remember (mm-CR) as t eqn:Et. destruct t as [|t];[exfalso;clear - Et Um;lia|exact Sl]. }
 exact (lin3v13_link.row_afterV_lo 9 (d0 n) (r0 n) CR h mm v fr lo hi q s Gv Um Hh Q Nf F).
Qed.
Theorem foot_lean n CR h A Y : 7<=level n -> h<=CR/2+1 -> lin3x29_debris.leanOK (upn n) A Y -> rootFoot n CR h (lin3x29_debris.leanRear (upn n) A Y) (FV,lin3e105_skel.rN Y).
Proof.
 intros K Hh Dg mm fr lo hi q s Um Nf G Q F.
 assert (B:129<=upn n).
 { pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K (level n)). clear. intros. lia. }
 exact (lin3x29_debris.row_afterL 9 (d0 n) (r0 n) CR h mm A Y fr lo hi q s G B Dg Um Hh Q Nf F).
Qed.
(* the sizes a stop needs: g = growth of the rows and of the root row *)
Definition winOK (n z CR mm qe g:nat) : Prop := let T:=topT n z in
 Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe /\ 2*T+(2*(3+z)+1)<=qe+(mm-CR)*(upn n+3) /\ qe+g<=16*T /\ qe+g+16<=limit (upn n).

(* The sizes of the endings, from the sizes of the level. *)
Local Notation QLn n := (lastTurnL (level n)).
Theorem win_pass n z CR qe ws : level n=z+7 -> lin3x31_line.sizesFull n z CR -> lin3x07_short.qeShort n<=qe<=lin3x07_short.qeShort n+8 ->
 rowsGrow ws+rowGrow (d0 n) (r0 n) CR (S (QLn n))<=8*topT n z -> winOK n z CR (S (QLn n)) qe (rowsGrow ws+rowGrow (d0 n) (r0 n) CR (S (QLn n))).
Proof.
 intros K N E G. destruct (lin3x31_line.high_full n z CR qe ws K N G E) as (A & B).
 exact (conj (lin3x31_line.floor_full n z CR qe ws K N G E) (conj (lin3x31_line.low_full n z CR qe ws K N G E) (conj A B))).
Qed.
Theorem win_late n z CR ws : level n=z+7 -> lin3x14_line.sizesLift n z CR ->
 rowsGrow ws+rowGrow (d0 n) (r0 n) CR (S (S (QLn n)))<=8*topT n z -> winOK n z CR (S (S (QLn n))) (lin3x07_four.qeLift n) (rowsGrow ws+rowGrow (d0 n) (r0 n) CR (S (S (QLn n)))).
Proof.
 intros K N G. destruct (lin3x14_line.high_lift n z CR ws K N G) as (A & B).
 exact (conj (lin3x14_line.floor_lift n z CR ws K N G) (conj (lin3x14_line.low_lift n z CR ws K N G) (conj A B))).
Qed.
End lin3ya7_step.

Module lin3xy2_mid.
(* The orbit of the line's rows, with the word they leave given as a map B of the free tail, because a leaning row is not a rowD. endsCallM: the call
   that ends the rows; midOrbitM: the orbit; lineMidM: the run of the level up to the sweep; line_midM: the orbit gives that run. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3e223_place lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin lin3e226_space
 lin3e288_reserve lin3e525_tick lin3h17_e512_turn lin3h18_touch lin3h22_values lin3h36_four lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation rowP := lin3i25_sizes.rowP.
Local Notation profile := lin3e584_row.profile.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Import lin3v20_mid lin3xg2_call lin3r_rules lin3b2_rle.
Local Notation liftP := lin3f27_fold.liftP.
Definition endsCallM (n m:nat) (l:list (ldat*Z)) (h:nat) (B:list run->list run) : Prop :=
 forall (FbN:N) (R:list run) (t:list lev) (c:Q*tape), lin3i36_visit.stackV (lin3i36_line.callV n FbN) l R h t c ->
 exists dst, c -[tm]->+ dst /\ lin3w09_root.callEnd n m FbN [] (B (lin3e20_zone.runsZ (lin3i38_kept.topP (Pnx (lin3e223_place.upperP (level n))) l) t R)) dst.
Definition midOrbitM n m j (lc lt:rowsT) (qs:list nat) (hc P:nat) (g:nat->Z) (B:list run->list run) : Prop :=
 let ka:=level n in let M:=ka-6 in let d2:=lin3e41_fin.d3K ka j j 0 in
 let amK:=@lin3h22_values.amountAt true ka 0 in let C:=Pnx (lin3e223_place.upperP ka) in
 let h:=hc+lin3i37_bridge.tcnt lt qs in
 lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 (dscG ka) 0 (S M)) 10=lc++lt /\
 lin3i36_line.aligned ((d2,amK,13*4^(S M)-3)::lc) hc /\
 lin3i38_kept.topP C ((d2,amK)::lin3i36_line.rowsOf lc)=P /\ P=rowP C (S (length lc)) /\ length lc+length lt=S M /\
 0<lin3i37_bridge.tcnt lt qs /\
 (forall FbN,lin3i36_visit.visitsV P g h (lin3i36_visit.stackV (lin3i36_line.callV n FbN) ((d2,amK)::lin3i36_line.rowsOf lc))) /\
 lin3i37_bridge.tieOK lt qs P g hc /\
 (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q) /\
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) /\
 endsCallM n m ((d2,amK)::lin3i36_line.rowsOf lc) h B.
(* The tied rows above. *)
Definition midT (lt:rowsT) (qs:list nat) (tz:list lin3f27_fold.rowD) : Prop := tz=tieC lt qs /\ exists t w,lin3i41_bridge.risenOver lt qs t w.
Definition lineMidM n m j (B:list run->list run) (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let ka:=level n in let z:=ka-7 in let T:=dP (profile ka (S z)) in let Cc:=Pnx T in
 let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in let f:=lin3i25_sizes.farX e C (ka-4) in let M:=ka-6 in
 forall (FbN:N) kd v (c:Q*tape),
  c0 -[tm]->+ c ->
  2*rowP C (S (S M))+9<=2+v+f -> 2+v+f+5<=rowP C (S (S (S M))) ->
  lin3i41_tenf.irrTenF n (lin3e41_fin.d3K ka j j 0) (dscG ka) FbN M kd (2+v+f) c ->
  exists l P0 zn (R:list run) (c1:Q*tape) gs y g u s p,
   c -[tm]->+ c1 /\
   lin3w09_root.callEnd n m FbN [] (B (runsZ P0 zn R)) c1 /\ lin3i42_end.presentAll P0 l zn /\
   RowsP (lin3i42_end.tieRows l zn) /\ liftP (length l) P0=T /\
   skipn (length l) zn=(gs++[lin3e525_tick.sixGap T],Some y,Some g)::lin3e572_start.singleton Cc u /\ length gs=5 /\
   Forall (lin3h100_zone.between T T) gs /\ lin3h100_zone.between T (2*T+6) y /\
   (lin3e105_skel.rN y=1 \/ lin3e105_skel.rN y=3) /\
   lin3e51_wakef.bchk (2*T+3) g=true /\ lin3h100_zone.between T (Pnx T) (g-lin3e51_wakef.bneed (2*T+3)) /\
   lin3e105_skel.rN (g-lin3e51_wakef.bneed (2*T+3))=3 /\
   lin3e739_pay.looseBand Cc (Z.to_N (u-lin3e227_upper.tollL Cc)) /\
   lin3e626_kind.suffix s p=den R 0inf /\ (forall one,s<>lin3e626_kind.Swept one) /\
   Cc+(2+v+f)<=p<=Cc+(2+v+f)+2.
Theorem line_midM n m j (lc lt:rowsT) (qs:list nat) (hc P:nat) (g:nat->Z) (B:list run->list run) :
 9<=level n -> liftsAt (level n) ->
 midOrbitM n m j lc lt qs hc P g B ->
 lineMidM n m j B (midT lt qs).
Proof.
 intros K Lf (Sh & Al & EP0 & EP & Ln & Tp & Vis & Tie & Lim & Room & Ends).
 unfold lineMidM.
 intros FbN kd v c Start He1 He2 Ten.
 set (C:=Pnx (lin3e223_place.upperP (level n))) in *. set (M:=level n-6) in *.
 set (T:=dP (profile (level n) (S (level n-7)))) in *. set (Cc:=Pnx T) in *.
 set (d2:=lin3e41_fin.d3K (level n) j j 0) in *.
 set (ff:=dscG (level n) (S (level n-6))) in *.
 destruct (lin3i41_zone.ten_startNF n d2 (dscG (level n)) FbN (level n-6) kd _ c lc lt qs hc P g _ Ten Sh Al (Vis FbN) Tie (le_n _) Tp)
   as (R & v' & w & t & mid & Run1 & St & Far & Rs & AT & VF).
 destruct (Ends FbN R t mid St)
   as (c0' & Run2a & CE).
 rename c0' into c1. pose proof Run2a as Run2. pose proof CE as Ref.
 fold C in Ref. rewrite EP0 in Ref.
 destruct (tie_present lt qs P g hc t w Tie Rs) as (Pall & Sk & TE).
 pose proof (lin3i41_tenc.rects_ten n j j 0 K Lf (level n-6) (le_n _)) as Rc.
 fold d2 ff in Rc. unfold lin3i35_chain.UfN,lin3i35_chain.KfN in Rc. rewrite Nat.sub_diag in Rc.
 change (13*4^0-4) with 9 in Rc. change (7*4^0-3) with 4 in Rc.
 pose proof (eq_sym (lin3i27_grow.baseT_low n d2 (dscG (level n)) (S (level n-6)))) as E0.
 revert Rc E0 AT VF.
 generalize (lin3i27_grow.baseT n d2 (dscG (level n)) (S (level n-6))).
 generalize (lin3e570_ready.childClock (lin3i27_grow.lowD d2 (dscG (level n)) (S (level n-6))) (lin3i27_grow.lowR n d2 (dscG (level n)) (S (level n-6)))).
 match goal with |- context[rowRect ff ?W _ _ _] => generalize W end.
 intros W x r Rc E0 AT VF.
 pose proof (proj1 (proj2 Rc)) as RA.
 pose proof (lin3i41_zone.pair_row ff W x 9 4 Rc (lin3i41_zone.res_row (level n) (level n-6) ltac:(clear - K;lia))
   (lin3i41_zone.mod_row (level n) (S (level n-6))) r w E0 (le_n _) (le_n _) VF) as PR.
 pose proof (lin3i41_eleven.eleven_word ff r v' w RA AT PR) as EW.
 unfold lin3i41_eleven.elevenWord in EW. cbv zeta in EW.
 destruct EW as (Ew & Len & L128 & Gs & Yb & Yr & Chk & Wb & Wr & NS & _).
 assert (FF:lin3e630_seed.fourFund ff r 3).
 { split.
   - intros i Hi. rewrite <-E0. apply (lin3ex6u_c_h50_bridge.rect_fund _ W _ _ _ Rc i);[clear - Hi;lia|].
     pose proof (Nat.Div0.div_le_mono i 6 2 ltac:(clear - Hi;lia)) as Hd. change (6/2) with 3 in Hd. clear - Hd. lia.
   - rewrite <-E0. exact (proj1 (lin3ex6u_c_h50_bridge.rect_hit _ W _ _ _ Rc 1 ltac:(clear;lia) ltac:(clear;lia))). }
 assert (ET:dP ff=T) by exact (top_scale (level n) ltac:(clear - K;lia)).
 assert (ES:dP ff=rowP C (S (S M))) by exact (lin3i34_ten.dsc_size (level n) (S (level n-6))).
 assert (EC:rowP C (S (S (S M)))=Pnx (dP ff)) by (rewrite ES;reflexivity).
 destruct Far as (sk & pk & tt & rho & KC & Hr & PB & Suf).
 fold C M in PB,Suf. rewrite EC in PB,Suf. rewrite EC in He2. rewrite <-ES in He1.
 destruct (far_window kd sk pk tt _ (Pnx (dP ff)) rho KC) as (NS' & Pw).
 assert (Band:lin3e739_pay.looseBand (Pnx (dP ff))
   (Z.to_N (lin3e570_slots.sentAt ff r 3 (N.of_nat v')-lin3e227_upper.tollL (Pnx (dP ff))))).
 { refine (lin3e739_lower.paid_loose ff r 3 v' pk RA _ PB FF NS).
   clear - KC He1 L128. destruct KC as [(_ & _ & X & _)|[(_ & _ & X & _)|(_ & _ & X & _)]];lia. }
 assert (LL:liftP (length (tieL lt qs)) P=dP ff).
 { rewrite tie_len,EP,lift_row,ES. f_equal. clear - Ln. fold M in Ln. lia. }
 rewrite <-(tie_len lt qs) in Sk. rewrite Ew in Sk.
 revert Ref Pall Sk LL Gs Yb Yr Chk Wb Wr Band Suf Pw Len TE.
 unfold Cc. rewrite <-ET. intros.
 eexists (tieL lt qs),P,t,R,c1.
 eexists _,_,_,_,_,_.
 split;[exact (progress_trans _ _ _ _ Run1 Run2)|].
 split;[exact Ref|]. split;[exact Pall|]. split;[split;[rewrite TE;reflexivity|exists t,w;exact Rs]|]. split;[exact LL|].
 split;[exact Sk|]. split;[exact Len|]. split;[exact Gs|]. split;[exact Yb|]. split;[exact Yr|].
 split;[exact Chk|]. split;[exact Wb|]. split;[exact Wr|]. split;[exact Band|]. split;[exact Suf|].
 split;[exact NS'|exact Pw].
Qed.
End lin3xy2_mid.
