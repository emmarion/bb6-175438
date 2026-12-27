(* 23 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial e101_to_e121_lev e103_to_xv8_ftr
 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e115_to_e362_gate e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low
 e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial e227_to_e335_child e227_to_e610_mature
 e232_to_e493_land e239_to_e506_start e246_to_h10_exit e252_to_e391_range e259_to_i38_budget e27_to_xv8_fall e308_factor_to_test e30_to_e40_chk
 e318_to_e675_turn e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law e36_to_e78_old e395_to_e761_measure e39_to_w08_pow e437_to_e566_core
 e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e491_to_e706_join e499_to_e512_hit e610_to_h07_all
 e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e679_to_e695_base e687_to_x04_spent e697_to_e698_second e697_to_h22_four
 e702_to_xs8_enter e708_to_x04_series e713_to_e722_cap e714_to_x04_gap e715_to_v19_ctwo e725_space_to_space e734_to_x03_tape e741_to_v11_wordall
 e74_to_e196_spill e756_to_i22_rear e758_to_i03_fold e764_to_xy4_read e774_to_xf2_cut e775_to_xu2_fall e786_to_v10_fold e82_to_e456_cap
 e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor ex1_to_ya1_cond ex4_to_xf1_pass ex4_to_xt6_kid ex4_to_xv5_root
 ex6u_to_xb1_scan ex7_to_xu3_back ex7_to_ya4_car2 exv_to_exv_rows exw_to_xz3_num f02_to_zq_fold f11_to_f80_f12_child f14_to_v04_gain f14_to_v07_marg
 f15_to_w59_price f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop h92_to_x75_band h94_to_x28_fser i03_to_v13_slot i03_to_zf0_contact i04_to_v06_grow
 i05_to_w59_pinchs i24_to_x05_three i42_to_xy3_slot i47_to_v14_pinchs v04_band_to_bsite v06_to_v06_dates v14_to_v15_turn v16_foldg_to_modes
 v16_to_xt6_lser v18_to_w43_level v20_to_xm9_room v20_to_xt6_lnum v21_cthree_to_cthree w12_to_w14_rootg w14_to_w14_head w14_to_x04_exits
 w14_to_xf5_mark w14_to_y03_kid w22_to_xh1_guard w26_to_xt4_ohead w41_to_xt7_root w60_to_xp0_stop w60_to_xu9_line x04_to_zg_exit x06_to_xy2_step
 x07_to_x28_ftrail x07_to_x29_debris x28_to_x38_tsite x28_to_ya7_exit x48_to_xt6_reg x75_to_xu5_line xd9_to_xv3_route xe0_to_xw6b_land xe2_to_xs4_rows
 xi2_to_xt2_prod xm8_to_xu6_exit xm9_to_ya0_z_xm9_pass xp0_to_xt6_three xq3_to_ya4_car3 xs4_to_xs8_stop xu9_to_xw6_site xu9_to_ya5_route
 xv3_to_xw6_stop xv3_to_ya5_walk xw2_to_xx5_core xw2_to_xy5_num xw5_to_yb1_own xw6c_to_yb3_site ya9_to_yb2_read.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xt6_gap.
(* The room of the lean unit (lin3xp0_room.gap_huge / room_three) for any pair of indices (i, t) with X <= 1280 Yq i (2+t) and a token of full capacity
   there: no route, meter or origin. The regular routes and the child use it with measured, the line with measuredL. *)
Import lin3e42_fast lin3e221_loop lin3e699_pin lin3e699_guard lin3e37_lean lin3e134_tok lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_enter lin3e137_cnt lin3e700_space lin3e478_ratio lin3e478_gen
 lin3e478_seed lin3e705_end lin3f01_tight lin3f01_site lin3e93_sweep lin3e220_choice lin3f27_link.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Section Gap.
Variables (k i t:nat).
Hypothesis K7 : (7<=k)%nat.
Hypothesis T1 : (1<=t)%nat.
Hypothesis Ex : expOK i (2+t).
Hypothesis Vh : valOKh k i (2+t).
Hypothesis Low : 2^pK k<=1280*Yq k i (2+t).
Hypothesis Cap : capK k<=tokJ k i (2+t).
Let g := N.of_nat (countM k i (2+t)+3).
Lemma gap_any : 128*(p4 (PK k)*p4 (PK k))<=Z.of_N g.
Proof.
 assert (K:(3<=k)%nat) by lia. unfold g.
 destruct (lin3v04_gain.gain_res k i t K Vh Cap) as (_ & Eg & _). cbv zeta in Eg.
 destruct (lin3e92_inv.remT_range k K i (2+t) ltac:(lia) Ex Cap) as (A1 & _).
 assert (RA:RegA (PK k)) by exact (lin3e42_fast.regA_PL k 0 K). pose proof (lin3e722_cap.og_full _ RA) as OG. cbv zeta in OG.
 rewrite Eg. unfold lin3e220_merge.gainM. rewrite !lin3e123_chk.p4_powz.
 replace (2^(2*Z.of_nat (PK k))) with (4^Z.of_nat (PK k)) by (change 4 with (2^2);rewrite <-Z.pow_mul_r by lia;reflexivity).
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PK k)) ltac:(lia) ltac:(lia)) as Pp.
 set (A:=4^Z.of_nat (PK k)) in *. set (x:=remT k i (2+t)) in *. clear - A1 OG Pp. nia.
Qed.
Theorem room_any : lin3v09_head.exactRoom k i t g /\ p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k i t g).
Proof.
 assert (K:(3<=k)%nat) by lia.
 pose proof (lin3x75_room.refused_token k i t K ltac:(lia) Ex Low) as C.
 rewrite lin3x75_room.cap_small in C. pose proof gap_any as G.
 unfold lin3v09_head.exactRoom,lin3v21_three.leanGap.
 pose proof (Z.mul_div_le (tokJ k (i+2) (t+2)-14) 3 ltac:(lia)) as D.
 set (w:=(tokJ k (i+2) (t+2)-14)/3) in *.
 pose proof (lin3e213_train.four_pos (PK k)) as F.
 pose proof (lin3e216_room.compare_p4 (P0K k) (PK k) ltac:(unfold PK;lia)) as U.
 assert (F4:4096<=p4 (PK k)).
 { pose proof (lin3e216_room.compare_p4 6 (PK k) ltac:(unfold PK;pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia)));lia)) as V. change (p4 6) with 4096 in V. exact V. }
 assert (Bg:11*p4 (PK k)+64+p4 (P0K k)<=Z.of_N g) by (clear - G F4 U;nia).
 pose proof (proj1 (proj2 (lin3e707_token.large_scale k K))) as F0. clear - C D Bg F4 U F0. split;[lia|]. rewrite Z2N.id by lia. lia.
Qed.
Theorem pay_any : (L6K k<=g)%N.
Proof.
 pose proof gap_any as Hg. destruct (lin3e707_token.last_gap k ltac:(lia)) as (Br & _). destruct Br as (_ & Br).
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (_ & B1 & B2).
 clear - Hg B1 B2 Br. nia.
Qed.
End Gap.
End lin3xt6_gap.

Module lin3xt6_lsite.
(* From the shift to the finished trail for CrossThree, for either origin, with the exact room of CrossThree's own closing gap (lin3xt6_gap.room_any) for
   the full or slack head. *)
Import lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc lin3h05_origin lin3h07_shift lin3e221_place lin3e787_stop lin3e787_first
 lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3f01_enter lin3e108_l1s lin3e137_cnt lin3e326_tokens
 lin3e35_kap lin3e83_law lin3e224_class lin3e308_test lin3e92_inv lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e326_convert lin3e37_lean
 lin3e220_choice.
Local Notation returned_trailO := lin3x38_tsite.returned_trailO.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Theorem tail_threeL o n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 7<=ka -> stopSpec ka j d CrossThree -> lin3x28_fsite.fullBandO n o Q ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists g cr Rt dst,c -[tm]->+ dst /\
  (L6K ka<=g)%N /\ den Rt 0inf=lin3e136_foldv.itemV (lin3e731_render.Bword (PK ka) cr) (den Rr 0inf) /\
  tailAtO o n (Lres (S n) Fb) h a (S d) g Rt dst /\ lin3x28_fsite.fullPrice ka g cr /\
  lin3v09_head.exactRoom ka i (S d) g /\ (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka i (S d) g))%Z /\
  g=N.of_nat (countM ka (j+2) (2+S d)+3).
Proof.
 intros ka k j d h a i L Count Room2 F K7 Test Band (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H K7 L' Og ka; lia). }
 rewrite Nk in Count. fold k in Count.
 pose proof Test as (One & (Two & _) & _).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;(clear - Ej k; lia)) Count F (le_n _) A One C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid CrossThree ltac:(fold ka;(clear - H0 k ka;lia)) Count F (le_n _)
   ltac:(fold ka;rewrite <-Ej;exact Test) ltac:(fold ka;rewrite <-Ej;exact One) Bound Placed) as (mid2 & Move2 & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. rewrite <-Ej in After. fold j w in After.
 destruct After as (_ & After). rewrite <-lin3f01_enter.older_runs in After.
 destruct (lin3xt6_lser.facts_threeL o n Q L Room2 Test) as ((A4 & X & Ex & P2) & V2).
 cbv zeta in A4,X,Ex,P2,V2. fold ka k j d in A4,X,Ex,P2,V2. fold h in A4,X,Ex,P2. fold a in A4,X,Ex,P2. fold i in Ex,P2.
 assert (Facts:i=j+2 /\ a<=pairBase ka o k+10 /\ i0K ka+4<=firstIndex o h).
 { pose proof L as L'. apply correct_dateO in L'. unfold i,a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - A4 Ej H H0 K7 L' Og X i j ka; lia). }
 destruct Facts as (Ei & Ea & I1).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;(clear - Room2 k; lia)).
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ei. replace (S d+1) with (2+d) by lia.
   assert (Lg:largeExp ka j d).
   { pose proof L as L'. apply correct_dateO in L'. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. (clear - A4 L' Og a ka; lia). }
   apply (four_valid _ _ _ Lg). (clear - d j; lia). }
 destruct (returned_trailO o n h (S d) _ (Lres (S n) Fb) _ mid2 (pairBase ka o k+10) I1 F Ea ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Rm:lin3v09_head.exactRoom ka i (S d) (N.of_nat (countM ka i (2+S d)+3)) /\
   (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka i (S d) (N.of_nat (countM ka i (2+S d)+3))))%Z).
 { refine (lin3xt6_gap.room_any ka i (S d) K7 ltac:(clear;lia) Ex _ P2 _);rewrite Ei;[exact V2|exact (proj2 Two)]. }
 match type of Pay with (_ <= ?g0)%N => assert (Rg:lin3v09_head.exactRoom ka i (S d) g0 /\ (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka i (S d) g0))%Z)
   by (rewrite Ei;rewrite Ei in Rm;exact Rm) end.
 destruct (lin3x75_room.finish_crossO_room o n (Lres (S n) Fb) h a (S d) _ _ mid2 A4 ltac:(clear - d;lia) X N Ex P2 (proj1 Rg) Pay Start)
   as (dst & Run & End).
 destruct (lin3f16_price.carried_token ka _ _ s x K A C) as ((T1 & T2) & T3).
 destruct (lin3v08_bill.full_price ka j d (bigToken s x) K (conj T1 T2) T3 One Two V2 Band) as (Bc & Cr & Res).
 destruct (lin3v04_gain.gain_res ka (j+2) (S d) K V2 (proj2 Two)) as (G3 & _ & GU).
 eexists. exists (N.of_nat (residueM ka (j+2) (2+S d) w)). eexists. exists dst.
 split.
 { refine (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) Run).
   unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by (clear - A4 Ge a; lia).
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;(clear; lia)).
   exact Move. }
 split;[exact Pay|]. split;[exact (lin3f15_child.older_item ka _ Rr)|]. split;[exact End|].
 split;[exact (conj G3 (conj (GU Band) (conj Bc (conj Cr Res))))|]. split;[exact (proj1 Rg)|split;[exact (proj2 Rg)|reflexivity]].
Qed.
End lin3xt6_lsite.

Module lin3xt6_line.
(* The line's stop CrossThree for every R up to 5: the pass of the last turn (pass_three_any). *)
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation PK := lin3e35_kap.PK.
Local Notation P0K := lin3e35_kap.P0K.
Section Three.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation ii := (lin3e36_res.i0K ka+(lin3h94_tail.trailIndexO ka true hh-2)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Local Notation frontFull := (lin3x28_full.frontFull n).
Local Notation qeFull := (lin3x28_full.qeFull n).
Lemma three_bandL : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossThree -> lin3x28_fsite.fullBandO n true QL.
Proof.
 intros K FD (_ & M & _). unfold lin3x28_fsite.fullBandO. cbv zeta.
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) M) as P.
 unfold lin3e308_gate.amount in P.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V) as E.
 destruct (lin3v04_band.deficit_Y ka (jj+2) (2+S dd) ltac:(clear - K;lia) ltac:(clear;lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in P.
 refine (lin3v04_band.edge_full _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 _).
 clear - P K. pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia.
Qed.
Lemma outL Ev Lc u t : lin3xt6_three.outW (lin3xt6_route.route_even true n Ev Lc) u t=3*PK ka+10+u*(PK ka+3)+t.
Proof. unfold lin3xt6_three.outW,lin3xt6_route.route_even. cbn [lin3xt6_route.rt_w]. unfold lin3h94_tail.tailSeedO. rewrite Ev,Lc. clear. lia. Qed.
Theorem pass_three_any : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossThree ->
 lin3x07_site.passF n (wid n) lin3f27_link.F1 (qeFull+lin3x03_tape.slack frontFull) \/ lin3x07_site.passF n (wid n) frontFull qeFull.
Proof.
 intros Irr K9 FD Test.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 destruct (lin3xt6_lser.facts_threeL true n QL FD Room2 Test) as ((A4 & Xa & Ex & P2) & V2).
 assert (Ei:ii=jj+2).
 { pose proof FD as L. apply lin3h05_origin.correct_dateO in L. unfold lin3h94_tail.trailIndexO,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3h05_origin.pairsO,lin3e227_relay.nextEight,lin3h05_origin.indexO,lin3e36_res.i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2) as H. clear - L H K. cbn [lin3e368_origin.origin] in *. lia. }
 pose proof Test as (_ & (Two & _) & _).
 set (g0:=N.of_nat (lin3e220_choice.countM ka (jj+2) (2+S dd)+3)).
 assert (Rm:lin3v09_head.exactRoom ka ii (S dd) g0 /\ (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka ii (S dd) g0))%Z /\ (lin3e37_lean.L6K ka<=g0)%N).
 { cbv zeta in Ex,P2. unfold g0. rewrite Ei in Ex,P2 |- *.
   destruct (lin3xt6_gap.room_any ka (jj+2) (S dd) K ltac:(clear;lia) Ex V2 P2 (proj2 Two)) as (U & V).
   split;[exact U|]. split;[exact V|]. apply (lin3xt6_gap.pay_any ka (jj+2) (S dd));first [exact K|exact V2|exact Ex|exact P2|exact (proj2 Two)|clear;lia]. }
 destruct Rm as (Rm & Lr & Pay).
 destruct (lin3xt6_lser.series_threeL true n QL g0 FD Room2 Test Rm Pay) as (([Ser|(Ser & T14)] & U1 & Sm & _) & _ & _).
 - right. intros FbN Rr c Bs.
   destruct (lin3xt6_lsite.tail_threeL true n FbN QL Rr c FD Count Room2 Fit K Test (three_bandL K FD Test) Bs)
     as (g & cr & Rt & mid & Run & Pg & H & At & (Rg & Cg & Bc & Cr & Rs) & _ & _ & Eg).
   change (g=g0) in Eg. subst g.
   destruct (lin3x28_ftrail.full_exitO true n FbN hh _ (S dd) g0 cr Rt Rr mid Ev Lc ltac:(clear - K;lia) Xa N0 Ser
     Sm U2 Pay Rg Cg Bc Cr Rs H At) as (dst & Run2 & Md).
   exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
   rewrite lin3x28_full.raw_full. unfold lin3x28_full.frontFull. revert Md. unfold lin3v04_pass.mergedR.
   destruct (Nat.even u2);intro Md;exact Md.
 - left. intros FbN Rr c Bs.
   destruct (lin3xt6_lsite.tail_threeL true n FbN QL Rr c FD Count Room2 Fit K Test (three_bandL K FD Test) Bs)
     as (g & cr & Rt & mid & Run & Pg & H & At & (Rg & Cg & Bc & Cr & Rs) & _ & _ & Eg).
   change (g=g0) in Eg. subst g.
   destruct (lin3xt6_three.lean_route true n (lin3xt6_route.route_even true n Ev Lc) FbN hh _ (S dd) g0 cr Rt Rr
     A4 Xa N0 ltac:(clear;lia) Sm U2 Ser T14 Cg Rg Lr Bc Cr H mid At) as (dst & Run2 & Md).
   exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
   rewrite Rs in Md. unfold lin3xt6_three.outP in Md. rewrite outL in Md. cbn [lin3x03_tape.slack]. rewrite Nat.add_0_r,lin3x28_full.raw_full. exact Md.
Qed.
End Three.
End lin3xt6_line.

Module lin3xu5_lnum.
(* The line's stop CrossOne by its number test, X <= 5 y (R <= 5; X = 2^pK, y = measuredL), with no condition on the head and none on k mod 8.
   lean_head_line: the head is lean when 15 y < 4 X. line_one_whole: the pass of the last turn, with exit size qeShort. *)
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e35_kap lin3e20_zone lin3e41_tow lin3e331_unit lin3e37_lean lin3e36_res lin3e36_resK
 lin3e137_cnt lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin
 lin3h92_meter lin3w11_tests lin3y01g_num lin3ex6u_base lin3e308_factor.
Local Open Scope nat_scope. Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Opaque balanceAt pK lin3e35_kap.P0K Yq Z.pow lin3h92_meter.lastTurnL.
Theorem lean_head_line n : let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (level n mod 4=1)%nat -> (9<=k)%nat -> (first_dateO true k<=Q)%nat -> 2^pK k<=5*y -> 15*y<4*2^pK k -> lin3xu5_head.leanHeadO true n (pairsO true Q) (twoExtra (S (S (countO true Q)))).
Proof.
 intros k Q y Irr K FD Up Ed.
 destruct (lin3v20_room.stop_room n Irr K) as (_ & _ & Count & _).
 assert (U:Yq k (nextEight (indexO true Q+8)) (2+twoExtra (S (S (countO true Q))))=y).
 { replace (nextEight (indexO true Q+8)) with (17+8*(Q+2))%nat by (unfold nextEight,indexO;cbn [origin];clear;lia).
   replace (twoExtra (S (S (countO true Q)))) with (2+2*(Q+2))%nat by (unfold twoExtra,countO;cbn [origin];clear;lia).
   exact (meter_formulaL k (Q+2)). }
 apply (lin3xu5_head.lean_headO true n Q FD Count);fold k;rewrite U;assumption.
Qed.

Section WidthS.
Theorem line_one_whole n : let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (level n mod 4=1)%nat -> (9<=k)%nat -> (first_dateO true k<=Q)%nat -> 0<y -> 2^pK k<=5*y ->
 exists fr,lin3x07_site.passF n (fun FbN=>lin3e395_band.initial_width (S n) FbN) fr (lin3x07_short.qeShort n).
Proof.
 intros k Q y Irr K FD P Up. assert (K7:(7<=k)%nat) by (clear - K;lia).
 rewrite <-(lin3x32_one.size_one n K Irr).
 destruct (Z_lt_le_dec (15*y) (4*2^pK k)) as [Ed|Ed].
 - eexists. exact (lin3xu5_line.pass_one_lean n Irr K FD (lin3x75_band.line_one_refused n K7 FD Up) (lean_head_line n Irr K FD Up Ed)).
 - eexists. exact (lin3x32_one.pass_oneF n Irr K FD (lin3x32_band.line_one_band n K7 FD P Ed)).
Qed.
End WidthS.
End lin3xu5_lnum.

Module lin3xw5_cover.
(* The stop on the line, k = level N = 1 mod 4, for every k >= 9. A = 2^pK k, y = measuredL k (lastTurnL k), x = 1021 y, w = 266864896 y; R = A/y, A/x or
   A/w, by the stop.
   LineGood N : one of the three endings from which lin3ya7_rest makes a level step for any root: LinePass, lateStop, goneStop.
   low_modes, full_late : LineGood N, or one of the intervals LINE_two, LINE_four, LINE_lean. lin3yb3_cover.two_lineA and four_lineA cover the first two;
   lin3ya5_stops treats the line as a whole. *)
Import Individual62 lin3e83_law lin3e221_loop lin3h92_meter lin3xw5_facts.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation upk k := (lin3e223_place.upperP k).
(* CrossTwo, 60/13 < R < 19208/4091 = 4.69519 *)
Local Notation LinePass := lin3xs4_line.LinePass.
Local Notation latePass := lin3ya7_exit.latePass.
Local Notation goneStop := lin3ya7_rest.goneStop.
Local Notation qeShort := lin3x07_short.qeShort.
Local Opaque Yq pK lin3e35_kap.P0K lastTurnL measuredL.
Definition LINE_two (k:nat) : Prop := let x:=(1021*measuredL k (lastTurnL k))%Z in (60*x<13*2^pK k /\ 4091*2^pK k<19208*x)%Z.
(* CrossFour, 60/13 < R <= 5 *)
Definition LINE_four (k:nat) : Prop := let w:=(266864896*measuredL k (lastTurnL k))%Z in (60*w<13*2^pK k /\ 2^pK k<=5*w)%Z.

(* MergeFour, 75/11 < R <= 160, the price of marker 0 at the visit after the last turn strictly between the kept bound and the toll *)
Definition LINE_lean (k:nat) : Prop := let w:=(266864896*measuredL k (lastTurnL k))%Z in (75*w<11*2^pK k /\ 2^pK k<=160*w)%Z /\
 (AP (upk k)<mark0 k (S (lastTurnL k))<tollL (upk k))%Z.
(* The endings from which a level step follows. *)
Definition lateStop (N:nat) : Prop := latePass N /\ (lin3ya3_lstop.lastValue N<=AP (upk (level N)))%Z.
Definition LineGood (N:nat) : Prop := LinePass N \/ lateStop N \/ goneStop N.
Section Line.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Local Notation y := (measuredL (level N) (lastTurnL (level N))).
Local Notation A := (2^pK (level N))%Z.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Lemma K7 : 7<=k. Proof. clear - K9. lia. Qed.
Lemma K8 : 8<=k. Proof. clear - K9. lia. Qed.
Lemma FD : lin3h05_origin.first_dateO true k<=Q. Proof. exact (date_line k K8). Qed.
Lemma YP : (0<y)%Z. Proof. exact (y_pos k K7). Qed.
Lemma one_pass : (A<=5*y)%Z -> LinePass N.
Proof.
 intro H. destruct (lin3xu5_lnum.line_one_whole N K41 K9 FD YP H) as (fr & Pa). exists fr,(qeShort N). split;[exact Pa|]. split;[apply le_n|apply Nat.le_add_r].
Qed.
Lemma two_pass : (5*y<A -> 13*A<=60*(1021*y))%Z -> (5*y<A)%Z -> LinePass N.
Proof.
 intros H Lo. specialize (H Lo). pose proof YP as P.
 assert (G:lin3xm9_pass.twoGates N) by (apply (lin3xm9_pass.two_gates N K7 FD P Lo);clear - H P;lia).
 assert (Ro:lin3xm9_room.twoRoomL N) by (apply (lin3xm9_room.lean_roomTwo N K7 FD P Lo);unfold lin3xm9_room.twoEdge;clear - H;lia).
 destruct (lin3ya0_z_xm9_pass.pass_two_lean N K41 K9 FD G Ro) as [Pa|Pa];do 2 eexists;(split;[exact Pa|]);rewrite (lin3x32_one.size_two _ K9 K41);(split;[apply le_n|apply Nat.le_add_r]).
Qed.
Lemma drop_pass : (19208*(1021*y)<=4091*A)%Z -> (11*A<75*(1021*y))%Z -> LinePass N.
Proof.
 intros H L. do 2 eexists. split;[exact (lin3xu9_line.pass_dropF N K41 K9 FD (lin3xu9_line.line_two_drop N K7 FD YP H L))|exact (lin3xh4_pass.size_short2 N)].
Qed.
Lemma full_two_pass : (75*(1021*y)<11*A)%Z -> (A<=160*(1021*y))%Z -> LinePass N.
Proof.
 intros L H. do 2 eexists. split;[exact (lin3x28_full.pass_fullF N K41 K9 FD (lin3x28_turn.line_two_fullN N K7 FD YP L H))|exact (lin3x31_line.qe_near N)].
Qed.
Lemma three_pass : (160*1021*y<A)%Z -> (A<=5*256*1021*y)%Z -> LinePass N.
Proof.
 intros L H. pose proof (lin3x31_line.qe_near N) as Nr.
 destruct (lin3xt6_line.pass_three_any N K41 K9 FD (lin3xt6_lnum.line_three_spec N K7 FD YP L H)) as [Pa|Pa];do 2 eexists;(split;[exact Pa|]);[|exact Nr].
 revert Nr. unfold lin3x28_full.qeFull,lin3x28_full.frontFull,lin3x07_short.qeShort. destruct (Nat.even _);cbn [lin3x03_tape.slack];clear;lia.
Qed.
Lemma four_pass : (5*256*1021*y<A)%Z -> (13*A<=60*(266864896*y))%Z -> LinePass N.
Proof.
 intros L H. pose proof YP as P. do 2 eexists. split.
 - refine (lin3ya0_z_xj2_pass.pass_four_lean N K41 K9 FD (lin3xj2_pass.four_spec N K7 FD P L _) (lin3xj2_room.lean_roomL N K7 FD P L _)).
   + clear - H P. lia.
   + unfold lin3xj2_room.leanEdge. clear - H. lia.
 - rewrite (lin3xe1_wire.size_four _ K9 K41). clear. lia.
Qed.
(* MergeFour above 75/11: the walk after the stop does not depend on marker 0 *)
Lemma full_line : (75*(266864896*y)<11*A)%Z -> (A<=160*(266864896*y))%Z -> lin3xs8_lband.fullLine N.
Proof. intros L H. exact (lin3xs8_lband.full_of_price N K7 FD (lin3xs8_lband.line_full_price N K7 FD YP L H)). Qed.
Lemma full_late : (75*(266864896*y)<11*A)%Z -> (A<=160*(266864896*y))%Z -> lateStop N \/ goneStop N \/ LINE_lean k.
Proof.
 intros L H. pose proof (lin3ya7_exit.late_full N K41 K9 (full_line L H)) as LP.
 destruct (Z_lt_le_dec (AP (upk k)) (mark0 k (S Q))) as [B|B];[|left;exact (conj LP B)].
 destruct (Z_lt_le_dec (mark0 k (S Q)) (tollL (upk k))) as [T|T];[right;right;exact (conj (conj L H) (conj B T))|].
 right;left. split;[exact LP|]. split;[exact T|]. apply (fee_next k K9). pose proof YP as P. clear - L P. lia.
Qed.
(* 3 does not divide 2^pK k, so the edge 75/11 is never hit. *)
Lemma no_edge v : (11*A<>75*v)%Z.
Proof.
 assert (M:forall p,(0<=p -> 2^p mod 3<>0)%Z).
 { intros p H. assert (E:(2^p mod 3=1 \/ 2^p mod 3=2)%Z);[|clear - E;lia]. revert p H. apply natlike_ind;[left;reflexivity|]. intros x Hx IH. rewrite Z.pow_succ_r by exact Hx. rewrite Z.mul_mod by discriminate. destruct IH as [-> | ->];[right|left];reflexivity. }
 pose proof (M (pK k) ltac:(pose proof (scale_nine k K9);lia)) as H. revert H. generalize A. clear. intros a H E. apply H. clear H. assert (a mod 3=(11*a-75*v+3*(25*v)-3*(3*a)-a) mod 3)%Z by (f_equal;lia). lia.
Qed.
Theorem low_modes : (A<=5*(266864896*y))%Z -> LinePass N \/ LINE_two k \/ LINE_four k.
Proof.
 intro Top. pose proof YP as P. pose proof (no_edge (1021*y)) as NE.
 destruct (Z_lt_le_dec (5*y) A) as [H1|H1];[|left;exact (one_pass H1)].
 destruct (Z_lt_le_dec (60*(1021*y)) (13*A)) as [H2|H2];[|left;exact (two_pass (fun _=>H2) H1)].
 destruct (Z_lt_le_dec (4091*A) (19208*(1021*y))) as [H3|H3];[right;left;exact (conj H2 H3)|].
 destruct (Z_lt_le_dec (11*A) (75*(1021*y))) as [H4|H4];[left;exact (drop_pass H3 H4)|].
 destruct (Z_lt_le_dec (160*(1021*y)) A) as [H5|H5];[|left;apply (full_two_pass);[clear - H4 NE;lia|exact H5]].
 destruct (Z_lt_le_dec (5*256*1021*y) A) as [H6|H6];[|left;apply three_pass;[clear - H5;lia|exact H6]].
 destruct (Z_lt_le_dec (60*(266864896*y)) (13*A)) as [H7|H7];[right;right;exact (conj H7 Top)|left;exact (four_pass H6 H7)].
Qed.

End Line.
End lin3xw5_cover.

Module lin3xx2_exit.
(* A late line stop whose last visit finds marker 0 of the root row in the lean range, AP < x0 < toll: the climber leans, and the line register reads the leaned unit and the kept markers behind it.
   It is a lineExit, at the same visit, with the same front and the same size as the spent ending: mm = S QL, front FE, qe = qeLift + up + 3.  No debris: the whole rear of the older visits stands behind, untouched.
   train_c    : the six gaps of a leaned unit read from any residue of the register (lin3e727_middle.short_train starts from residue 3)
   lean_zero  : a leaned marker 0 with at least one kept marker behind it, read by the line register (counterpart of lin3x92_scan.paid_zero)
   saved_two  : at the last turn more than one marker is kept (x0 < toll)
   exit_lean  : latePass, AP < x0 < toll : lineExit n (S QL) FE (qeLift n+up+3)
   keep_last  : the canKeep of the date S QL holds in the lean range (it is implied by the kept markers of QL; nothing is lost one step earlier) *)
Import Individual62 lin3r_rules lin3b2_rle lin3e17_val lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick
 lin3e573_order lin3e659_bound lin3e714_train lin3e716_rear lin3e717_paid lin3e718_object lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six
 lin3e727_object lin3f27_link lin3f27_fold lin3h97_link lin3i42_link lin3i03_meter lin3v11_tierows lin3e93_sweep.
Local Notation funding := lin3e727_six.funding.
Local Notation leanGs := lin3e108_l1.leanGs.
Local Notation BQ := lin3e111_marg.BQ.
Local Opaque valueAt wideMarker p4 lin3e111_marg.BQ lin3e35_kap.P0K.
Lemma train_c r f P p q b s t : let j:=P-p-1 in
 (1<=r)%Z -> 128<=P -> 1<=p<P -> 64<=q -> q+P+2<=limit P -> funding r f P q b s ->
 (4<=Z.of_N (t-2)%N<=64*p4 P)%Z -> (BQ (S (S q+j))<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s ((sixGap P::leanGs p j t)++dtsN p)=Some d /\ funding r f P (q+P+2) 2 d.
Proof.
 intros j R0 L J Q U F B G.
 destruct (lin3x92_scan.start_six_c r f P q b s R0 L ltac:(lia) F) as (a & E & D).
 assert (H:Forall (fun i=>p+i<=P) (rev (seq 1 j))).
 { apply Forall_forall. intros i I. apply in_rev in I. apply in_seq in I. unfold j in *. lia. }
 assert (A:length (rev (seq 1 j))=j) by now rewrite length_rev,length_seq.
 destruct (lin3e727_six.run_sixes r f P p _ R0 L H (S q) a ltac:(lia) ltac:(unfold j in *;lia) D) as (b0 & X & Y). rewrite A in Y.
 destruct (lin3e727_middle.splice_pair r f P p (S q+j) b0 (t-2)%N R0 L ltac:(lia) ltac:(lia) ltac:(unfold j in *;lia) Y B G) as (c & Z0 & R).
 destruct (scale_six r P (lin3e727_six.initialK f) (lin3e727_six.initialH f) p ltac:(lia) L (lin3e727_six.activeK f) ltac:(lia)
   (S q+j+2) c ltac:(lia) ltac:(unfold j in *;lia) R) as (d & M & N0).
 exists d. split.
 - rewrite lin3e331_unit.lean_fast. unfold lin3e331_unit.fast_lean. cbn [app vtrain]. rewrite E,<-app_assoc,vtrain_app,X.
   rewrite vtrain_app. unfold sixGap in Z0. rewrite Z0. exact M.
 - replace (q+P+2) with (S q+j+2+p) by (unfold j;lia). exact N0.
Qed.
Theorem lean_zero d r u0 mg f u m q b s :
 let P:=dP d in let x:=valueAt d r u 0 in
 lin3h97_row.rowOK d r u0 -> u0<=u -> (1<=mg)%Z -> wideMarker d r u=0 -> 1<m -> pricesFit d r u m -> (x mod lin3e9_inv.mZ (dh d)=dc d)%Z ->
 64<=q -> q+P+4+m<=limit P -> (lin3e9_unit.AP P<x<tollL P)%Z -> funding mg f P q b s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+3+m) 3 e /\ forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros P x (L & Li & _ & Hmid & Hend) U R H0 M0 G Dg Q V E A. fold P in L.
 pose proof (proj2 (lin3e695_drop.aligned_drop d x Li Dg E)) as D. fold P in D. set (p:=lin3e678_scale.dropScale (dcl d) (lin3e108_end.UKg P-x)) in *.
 destruct (lin3f26_generic.row_remaining d r u m 1 G) as [Len T]. set (hs:=skipn 1 (passGaps d r u m)) in *.
 set (j:=P-p-1). assert (F:1<=p<P) by exact (proj1 D).
 pose proof (Hmid u (S (S q+j)) p) as G1. cbv zeta in G1. rewrite H0 in G1. fold P x in G1. specialize (G1 U ltac:(unfold j;lia) (proj2 E) D).
 pose proof (Hend u (q+P+2)) as G2. cbv zeta in G2. rewrite H0 in G2. fold P x in G2. destruct (G2 U ltac:(clear - F M0 P V p x;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(4<=Z.of_N (t-2)%N<=64*p4 P)%Z) by (unfold t;(clear - E F G2 M0 P U V Z0 p x; lia)).
 destruct (train_c mg f P p q b s t R L F Q ltac:(clear - F M0 P V Z0 Z1 p t x;lia) A Z1 G1) as (a & Tr & Fa).
 destruct (lin3e727_object.close_unit mg f P (q+P+2) a s _ _ hs R L ltac:((clear - F L M0 P Q Z0 Z1 p t x; lia)) ltac:((clear - F Len M0 P V Z0 Z1 hs p t x; lia)) ltac:((clear - F Len M0 P V Z0 Z1 hs p t x; lia)) T Tr Fa Out) as (u' & e & O & Rr & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (trainM_ok _ _ _ Rr)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+m) with (q+P+2+2+length hs) by (clear - F Len M0 P V Z0 Z1 hs p t x; lia). exact Me.
 - intro B. unfold putRear. rewrite H0. fold x P. rewrite (proj2 (Z.leb_gt _ _) (proj2 E)). unfold leanRear,remainderAt. fold hs.
   assert (Pf:fall d x=p) by reflexivity. unfold lin3e672_lean.behindLean. cbv zeta. fold P x. rewrite Pf.
   unfold lin3e108_l1.leanRuns. refine (eq_trans (f_equal (fun z=>den z 0inf) (((fun g L p a R=>eq_refl):forall g L p a R,trailRuns [g] (trailRuns L (lin3e12_ret.trRuns (lin3e12_place.dtr p) (lin3e12_ret.endRuns a R)))=trailRuns (g::L) (runsA p (Some a) R)) _ _ _ _ _)) _). fold t j.
   rewrite (view_unit _ p _ (trailRuns hs B) ltac:(clear - F P p;lia)),lin3e20_zone.trailRuns_den,lin3e331_unit.markers. reflexivity.
Qed.
Section Exit.
Variable n : nat.
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation d0 := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation savedAt := (lin3ya7_exit.savedAt n).
Local Notation rearAt := (lin3ya7_exit.rearAt n).
Local Notation qeLift := (lin3x07_four.qeLift n).
Local Notation x0 := (valueAt d0 r0 (S QL) 0).
Hypothesis K9 : 9<=ka.
Lemma K7' : 7<=ka. Proof. clear - K9. lia. Qed.
Theorem saved_two : (x0<tollL up)%Z -> 1<wideMarker d0 r0 QL.
Proof.
 intro Top. pose proof (lin3xw5_facts.turn_late ka ltac:(clear - K9;lia)) as TL. pose proof (lin3xw5_facts.kept_at_last ka K9) as Kp. unfold lin3xw5_facts.mark0 in Kp.
 destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K7')) as [V Rp]. pose proof (proj1 V) as D. pose proof (lin3xb4_cap.plain_rootL ka K7') as Pl.
 pose proof (lin3e665_align.aged_mark d0 r0 QL 0 D (Nat.le_0_l _)) as Ag. pose proof (lin3e717_cap.mark_across d0 r0 QL 0 D ltac:(clear - TL;lia)) as Ac.
 pose proof (lin3f56_lean.old_value d0 r0 QL 0 Pl Rp ltac:(clear - TL;lia)) as Ov.
 destruct Rp as (La & Kp0 & _). pose proof (proj1 (proj2 V)) as Sz. pose proof (lin3h78_wide.ap_form _ Sz) as Fa. pose proof (lin3h78_wide.toll_form _ Sz) as Ft. pose proof (lin3e38_sz.n_A _ Sz) as Na.
 change (dP d0) with up in *.
 assert (V1:(valueAt d0 r0 QL 1<=lin3e9_unit.AP up)%Z).
 { pose proof (proj1 Sz) as Pb. change (dP d0) with up in Pb. assert (M:(16*valueAt d0 r0 QL 0<=dlam d0*valueAt d0 r0 QL 0)%Z) by (apply Z.mul_le_mono_nonneg_r;[clear - Ov;lia|exact La]).
   revert M Ag. generalize (dlam d0*valueAt d0 r0 QL 0)%Z. intros. clear - M Ag Top Ac Ov Kp0 Fa Ft Na Pb. lia. }
 Local Transparent wideMarker. unfold wideMarker.
match goal with |- 1<lin3e653_find.boundary_at ?ok ?m => pose proof (lin3e653_find.boundary_spec ok m) as (B & E & _);set (b:=lin3e653_find.boundary_at ok m) in *;assert (M:2<=m) by (apply Nat.div_le_lower_bound;[discriminate|clear - TL;lia]) end.
 destruct E as [E|E];[clear - E M;lia|]. cbv beta in E. apply Z.leb_gt in E. change (dP d0) with up in E.
 destruct b as [|[|b]];[exfalso;clear - E Kp;lia|exfalso;clear - E V1;lia|clear;lia].
Qed.
(* the lean range does not break readyAt's premise at the date S QL: the keep holds there for whatever was kept at QL *)

Theorem exit_lean : lin3ya7_exit.latePass n -> (lin3e9_unit.AP up<x0<tollL up)%Z -> lin3ya7_exit.lineExit n (S QL) lin3f27_link.FE (qeLift+up+3).
Proof.
 intros LP E CR h B RR Big Pos Pf Q0 Lm FbN c H. pose proof K7' as K7. destruct (lin3ya7_exit.late_enter n K7 CR h B LP RR FbN c H) as (mid & c' & Run1 & Q64 & Et).
 pose proof (proj2 (proj2 RR)) as Late. pose proof (lin3xb4_cap.plain_rootL ka K7) as Pl. pose proof (lin3xw5_facts.turn_late ka ltac:(clear - K9;lia)) as TL.
 assert (J0:wideMarker d0 r0 (S QL)=0) by (apply lin3x92_cap.marker_gone;exact (proj1 E)).
 set (z:=savedAt CR h (S QL)) in *.
 assert (Z2:1<z) by (unfold z;rewrite (lin3ya7_exit.saved_next n CR h QL) by (clear - Late;lia);exact (saved_two (proj2 E))).
 destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K7)) as [V Rap].
 destruct (lin3h95_scale.root_lean d0 r0 ka CR (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl eq_refl eq_refl Pl Rap Big) as (Cl & Hp & Hm & He).
 assert (Ok:lin3h97_row.rowOK d0 r0 CR).
 { split;[exact (lin3ya7_exit.big_up n K7)|]. split;[exact (lin3e695_base.root_lined ka (PeanoNat.Nat.lt_le_incl _ _ K7))|]. exact (conj Hp (conj Hm He)). }
 pose proof (proj1 (proj2 RR) (S QL-CR)) as (_ & _ & _ & Dg & _). replace (CR+(S QL-CR)) with (S QL) in Dg by (clear - Late;lia).
 unfold lin3e716_turn.digitOK in Dg. rewrite J0 in Dg.
 rewrite (lin3ya7_exit.saved_next n CR h (S QL)),J0,lin3ya7_exit.gaps_none in Et by (clear - Late;lia).
 unfold lin3i44_pass.enteredM in Et. cbn [trailRuns] in Et.
 assert (Ez:rearAt CR h (S (S QL)) B=putRear d0 r0 (S QL) z (rearAt CR h (S QL) B)).
 { unfold lin3ya7_exit.rearAt,z,lin3ya7_exit.savedAt. replace (S (S QL)-CR) with (S (S QL-CR)) by (clear - Late;lia).
   cbn [lin3e716_iter.rearAfter]. replace (CR+(S QL-CR)) with (S QL) by (clear - Late;lia). reflexivity. }
 rewrite Ez in Et. set (Rb:=rearAt CR h (S QL) B) in *.
 set (fb:=Nat.even (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true QL))))))) in *.
 assert (St:forall s,lin3i39_walk.entryR 9 (p4 (upperP (S (S n)+2))) fb qeLift c' s ->
   exists o len e,lin3i03_meter.StepM s o len e /\ lin3h97_link.frontS 9 up lin3f27_link.FE (qeLift+up+3+z) e /\ den (putRear d0 r0 (S QL) z Rb) 0inf=o (den Rb 0inf)).
 { intros s Es.
   assert (F0:funding 9 fb up qeLift c' s).
   { unfold lin3e727_six.funding. unfold lin3i39_walk.entryR in Es. change (upperP (S (S n)+2)) with up in Es. destruct fb;exact Es. }
   destruct (lean_zero d0 r0 CR 9 fb (S QL) z qeLift c' s Ok ltac:(clear - Late;lia) ltac:(clear;lia) J0 Z2 Pf Dg Q64 ltac:(change (dP d0) with up;clear - Lm;lia) E F0) as (o0 & l0 & e0 & Run0 & M0 & D0).
   exists o0,l0,e0. split;[exact Run0|]. split;[|exact (D0 _)].
   change (dP d0) with up in M0. unfold lin3h97_link.frontS. unfold lin3e727_six.funding in M0. exact M0. }
 destruct (lin3i03_meter.met_step _ _ _ _ _ _ mid St Et) as (dst & Run4 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run4)|exact At].
Qed.
End Exit.
End lin3xx2_exit.

Module lin3ya4_rear2.
(* CrossTwo with R <= 15/4, the child's reading over any root row that can be swept. *)
Import lin3e41_tow lin3e221_loop lin3b2_rle lin3e9_unit lin3e20_zone lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place
 lin3e35_kap lin3e700_space lin3e787_stop lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard
 lin3e112_join lin3f11_walk lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3f11_child lin3f16_older
 lin3f17_row lin3f19_count lin3e715_saved.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e787_seed.seedAt previousGaps lastTurn lin3e671_law.rootDate
 wideMarker.
Theorem read_two n u m :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossTwo -> tailArith k q CrossTwo -> 4<=turnsLeft (S n) (19+4*q) -> lin3ya4_rear0.RootSweep k u m ->
 lin3ya4_rear0.RearRead n (fun rear=>tailData n q rear CrossTwo) u m (19+4*q) (2*PK k+4).
Proof.
 intros k q K7 K4 Stop Ar U4 (Root & Lt & Mb & Sw & _) B h a t g R Fb TD Pay.
 destruct (lin3zg_exit.two_walk n u m _ B _ K7 K4 (Nat.lt_le_incl _ _ Lt) Mb (lin3zg_exit.sweep_walk k q u _ _ K7 Root (Nat.lt_le_incl _ _ Lt) Sw) h a t g R Fb Stop Ar U4 TD Pay) as (-> & X). exact X.
Qed.
End lin3ya4_rear2.

Module lin3ya4_rear3.
(* CrossFour with R <= 15/4, the child's reading over any root row that can be swept. *)
Import lin3e41_tow lin3e221_loop lin3b2_rle lin3e9_unit lin3e20_zone lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place
 lin3e35_kap lin3e700_space lin3e787_stop lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard
 lin3e112_join lin3f11_walk lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3f11_child lin3f16_older
 lin3f17_row lin3f19_count lin3e715_saved.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e787_seed.seedAt previousGaps lastTurn lin3e671_law.rootDate
 wideMarker.
Theorem read_four n u m :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossFour -> tailArith k q CrossFour -> lin3ya4_rear0.RootSweep k u m ->
 lin3ya4_rear0.RearRead n (fun rear=>tailData n q rear CrossFour) u m (21+4*q) (4*PK k+9).
Proof.
 intros k q K7 K4 Stop Ar (Root & Lt & Mb & Sw & _) B h a t g R Fb TD Pay.
 destruct (lin3zg_exit.four_walk n u m _ B _ K7 K4 (Nat.lt_le_incl _ _ Lt) Mb (lin3zg_exit.sweep_walk k q u _ _ K7 Root (Nat.lt_le_incl _ _ Lt) Sw) h a t g R Fb Stop Ar TD Pay) as (-> & X). exact X.
Qed.
End lin3ya4_rear3.

Module lin3ya5_kid.
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid lin3ya0_z_ex4_kid
 lin3xt6_core lin3xt6_route lin3xt6_three lin3xu9_kid.
Local Notation pK := lin3e83_law.pK.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation uS := lin3w60_step.uS.
Local Notation exactDrop := lin3xx5_num.exactDrop.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Local Notation kidSide n := (lin3e709_walk.lastSide false (uS n)).
(* The fourth merge's shorter child on the child route: the law lin3xx5_quad.quad_land_anym at route_kid, the site from lin3ya5_site.quad_pair, the three
   ends of lin3ya5_kstop. The only premise on the stop is the band of the date (exactDrop). Size stated as stop Four: head 21+4q, 4*PK+9. *)
Definition quadKid n : lin3x48_gstop.tdT := fun rear h a t v R => let k:=level n in let q:=lastTurn k in
 h=22+4*q /\ a=lin3h94_tail.trailIndexO k false h /\ t=S (S (3+2*(q+2))) /\ lin3e707_token.broad k v /\
 exists vs g p rest G0 Rt,R=lin3e20_zone.trailRuns (vs++[g]) Rt /\ lin3xx5_quad.rearAnym k (kidSide n) vs g p rest Rt (lin3f01_enter.olderRuns k G0 (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) /\
  lin3f15_child.rearPrice k G0 /\ lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK k+3))=3.
Lemma head_turns n z : level n=z+7 -> let q:=lastTurn (level n) in
 lin3e705_end.turnsLeft (S n) (22+4*q)=uS n /\ lin3e705_end.turnsLeft (S n) (21+4*q)=uS n+1 /\ 2*q+10<=P0K (level n).
Proof.
 intros Ek q. assert (K:7<=level n) by (clear - Ek;lia).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Rm. fold q in Rm.
 assert (E:lin3e705_end.turnsLeft (S n) (22+4*q)=uS n) by (unfold uS,lin3e705_gate.tailPairs;fold q;f_equal;clear;lia).
 destruct (lin3e705_end.turns_spec (S n) (22+4*q) ltac:(clear - Rm;lia)) as (_ & E1). destruct (lin3e705_end.turns_spec (S n) (21+4*q) ltac:(clear - Rm;lia)) as (_ & E2).
 pose proof (lin3f11_child.count_small n) as Cs.
 split;[exact E|]. rewrite <-E. split;[clear - E1 E2;lia|clear - Rm Cs;lia].
Qed.
Theorem quad_exit_kid n z : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> exactDrop k q -> lin3ya5_kstop.trailExitS n (quadKid n) (21+4*q) (4*PK k+9).
Proof.
 intros k q Kz K4 B. assert (K7:7<=k) by (clear - Kz;lia). unfold lin3ya5_kstop.trailExitS. cbv zeta. fold k q. intros rear h a t v R Fb TD Pay.
 unfold quadKid in TD. cbv zeta in TD. fold k q in TD. destruct TD as (-> & -> & -> & Bv & vs & g & p & rest & G0 & Rt & -> & Rear & RP & RN).
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 pose proof (proj1 (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7))) as L. fold k q in L.
 pose proof (lin3xx5_num.drop_spec' k (PeanoNat.Nat.lt_le_incl _ _ K7) B) as Test.
 pose proof (lin3w60_step.uS_four n z Kz) as U4.
 destruct (head_turns n z Kz) as (Eu & Eu1 & Qs). fold k q in Eu,Eu1,Qs.
 pose proof (lin3xx5_quad.quad_land_anym false n (route_kid n K7 Ev Lc) Fb q v vs g p rest G0 Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) as T. cbv zeta in T. fold k in T.
 assert (Ej:lin3e227_relay.nextEight (lin3h05_origin.indexO false q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [lin3e368_origin.origin];(clear - q; lia)).
 assert (Ed:lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO false q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [lin3e368_origin.origin];(clear - q; lia)).
 rewrite Ej,Ed in T.
 change (S (S (S (S (lin3h05_origin.pairsO false q))))) with (22+4*q) in T.
 change (lin3h94_tail.turnsLeftO false (S n) (22+4*q)) with (lin3e705_end.turnsLeft (S n) (22+4*q)) in T. rewrite Eu in T.
 specialize (T L Room2 Test U4 Pay Bv Rear RP RN).
 change (kidLand n Fb (22+4*q) (lin3h94_tail.trailIndexO k false (22+4*q)) (S (S (3+2*(q+2)))) v (lin3e20_zone.trailRuns (vs++[g]) Rt)
   (lin3ya5_route.quadP (route_kid n K7 Ev Lc) (uS n) (S (S (3+2*(q+2))))) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in T.
 unfold kidLand in T. cbv zeta in T. fold k in T.
 destruct T as (e & obj & len & Step & Qe & Eq).
 assert (W:lin3ya5_route.quadW (route_kid n K7 Ev Lc) (uS n) (S (S (3+2*(q+2))))=uS n*(PK k+3)+5*PK k+2*q+23+(if kidSide n then 0 else 1)).
 { unfold lin3ya5_route.quadW,lin3ya5_route.sideR,route_kid. cbn [rt_w rt_f rt_x]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. destruct (kidSide n);lia. }
 unfold lin3ya5_route.quadP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XV,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 rewrite Eu1. clear - Qs. destruct (kidSide n);lia.
Qed.
Theorem quad_site n z rear c : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> exactDrop k q -> lin3xs4_stop.siteR n rear c ->
 exists dst,c -[tm]->+ dst /\ exists h a t g R,quadKid n rear h a t g R /\ (lin3e37_lean.L6K k<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst.
Proof.
 intros k q Kz Four B (_ & Site). assert (K:7<=k) by (clear - Kz;lia). fold k q in Site.
 rewrite (lin3xx5_num.drop_choose' k q B) in Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3ya5_site.quad_pair n _ q rear c (PeanoNat.Nat.lt_le_incl _ _ K) eq_refl (lin3xx5_num.drop_spec' k (PeanoNat.Nat.lt_le_incl _ _ K) B) (lin3xx5_num.drop_exact (kidSide n) k (PeanoNat.Nat.lt_le_incl _ _ K) B) Site) as (v & vs & g & p & rest & G0 & Rt & mid & Run & Pay & Bv & Rear & RP & RN & At).
 fold k in Pay,Bv,Rear,RP,RN,At.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room,I0.
 change (S (S (S (S (18+4*q))))) with (22+4*q) in At.
 assert (X:lin3e368_origin.firstIndex false (22+4*q)=lin3e36_res.i0K k+lin3h94_tail.trailIndexO k false (22+4*q)).
 { unfold lin3h94_tail.trailIndexO,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) (22+4*q) _ (S (S (3+2*(q+2)))) v _ mid E One X ltac:(clear - Room;lia) At) as (dst & P & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run P)|].
 do 5 eexists. split;[|exact (conj Pay F)].
 unfold quadKid. cbv zeta. fold k q. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact Bv|].
 exists vs. exists g. exists p. exists rest. exists G0. exists Rt. split;[reflexivity|]. split;[exact Rear|]. split;[exact RP|exact RN].
Qed.
(* The stop part of the child route, all three roots *)
Theorem quad_kid n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> exactDrop k q ->
 lin3xu1_kid.StopM n (hhOf lin3y03_num.Four q) (cbOf lin3y03_num.Four (PK k)).
Proof.
 intros k q Ek K4 Pk B. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (quad_exit_kid n z Ek K4 B) as Ex. fold k q in Ex.
 destruct (head_turns n z Ek) as (_ & Eu & _). fold k q in Eu. pose proof (lin3w60_step.uS_four n z Ek) as U4.
 assert (U:4<=lin3e705_end.turnsLeft (S n) (21+4*q)) by (rewrite Eu;clear - U4;lia).
 pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm. pose proof (lin3xs4_kid.sizes_of n lin3y03_num.Four K) as Sz. fold k q in Sz.
 split;[|split].
 - intros RC Sg. split;[exact Sz|]. exists (fun U0=>quadKid n (lin3e787_visit.lastRear k U0)). split.
   + unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (quad_site n z _ c Ek K4 B (lin3xs4_stop.site_ordinary n U0 c Site)).
   + exact (lin3ya5_kstop.free_of_exit n (quadKid n) _ _ K (le_n _) Lm RC Sg Ex U).
 - intros Od Ca Og. split;[exact Sz|]. exists (fun U0=>quadKid n (lin3x05_site.occRear k U0)). split.
   + unfold lin3ex4_ostop.siteLawOX. intros U0 c Site. exact (quad_site n z _ c Ek K4 B (lin3xs4_stop.site_occupied n U0 c Site)).
   + exact (lin3ya5_kstop.occ_of_exit n (quadKid n) _ _ K (le_n _) Lm Od Ca Og Ex U).
 - intro Fi. split;[exact Sz|]. exists (fun U0=>quadKid n (lin3e787_visit.lastRear k U0)). split.
   + unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (quad_site n z _ c Ek K4 B (lin3xs4_stop.site_ordinary n U0 c Site)).
   + exact (lin3ya5_kstop.first_of_exit n (quadKid n) _ _ K (le_n _) Lm Fi Ex U).
Qed.
End lin3ya5_kid.

Module lin3ya5_line.
(* The fourth merge's shorter child on the line: the law at route_even true, the site from lin3ya5_site.quad_line, the numbers from lin3ya5_num.
   fourDropL : the band of the date alone (lin3xy5_num.drop_exactL gives the site its exact rest); side K1 when the last turn u4 is even. Exit FV, size
   qeShort or qeShort+1. *)
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt lin3h92_meter lin3e27_geo
 lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3w48_pow lin3w11_tests
 lin3y01g_num lin3xu9_line.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section Short.
Variable (n:nat).
(* the side of the line's register at the last turn: K1 when u4 is even *)
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S kk))))).
Definition lineSide : bool := lin3e709_walk.lastSide false u4.
Definition fourDropL : Prop := lin3xy5_num.exactBand (2^pK ka) (1021*256*1021*measuredL ka QL)%Z.
Lemma line_dates : jj=17+8*(QL+2) /\ dd=2+2*(QL+2).
Proof. unfold lin3e227_relay.nextEight,lin3e227_relay.twoExtra,lin3h05_origin.indexO,lin3h05_origin.countO. cbn [lin3e368_origin.origin]. clear. lia. Qed.
Lemma date_large : lin3h05_origin.first_dateO true ka<=QL -> lin3e224_class.largeExp ka jj dd.
Proof. exact (lin3v20_tail4.large_line true n QL). Qed.
Lemma quad_specL : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> fourDropL -> lin3e787_stop.stopSpec ka jj dd lin3e787_stop.MergeFour.
Proof.
 intros K FD (Lo & Hi). pose proof (date_large FD) as LE.
 destruct (lin3e308_factor.four_amounts ka jj dd ltac:(clear - K;lia) LE) as (A2 & A4 & A6 & _).
 pose proof (lin3e308_test.four_valid _ _ _ LE) as V.
 assert (U:lin3e308_gate.amount ka jj dd=measuredL ka QL) by (rewrite (proj1 line_dates),(proj2 line_dates);exact (meter_formulaL ka (QL+2))).
 rewrite <-U in Lo,Hi. clear U.
 assert (P:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 cbv beta iota zeta delta [lin3e787_stop.stopSpec lin3e699_pin.fourthFailure].
 rewrite (lin3e308_gate.merge_amount ka jj dd ltac:(clear - K;lia) (V jj dd ltac:(clear;lia))).
 rewrite (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) (V (jj+2) (S dd) ltac:(clear;lia))).
 rewrite (lin3e308_gate.merge_amount ka (jj+6) (S (S dd)) ltac:(clear - K;lia) (V (jj+6) (S (S dd)) ltac:(clear;lia))).
 rewrite (lin3e787_stop.crossing_amount ka (jj+4) (S dd) ltac:(clear - K;lia) (V (jj+4) (S dd) ltac:(clear;lia))).
 rewrite (lin3e787_stop.crossing_amount ka (jj+6) (S (S dd)) ltac:(clear - K;lia) (V (jj+6) (S (S dd)) ltac:(clear;lia))).
 rewrite A2,A4,A6. clear - Lo Hi P. generalize dependent (2^pK ka)%Z. generalize (lin3e308_gate.amount ka jj dd). intros. lia.
Qed.
Lemma quad_bandL : 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> fourDropL -> lin3ya5_site.quadBandO lineSide n true QL.
Proof.
 intros K9 FD B. pose proof (quad_specL ltac:(clear - K9;lia) FD B) as Sp. pose proof (date_large FD) as LE.
 unfold lin3ya5_site.quadBandO. cbv zeta. rewrite (proj1 line_dates),(proj2 line_dates) in *. exact (lin3xy5_num.drop_exactL lineSide ka QL K9 LE Sp B).
Qed.
Definition qeQuad : nat := lin3x07_short.qeShort n+(if lineSide then 0 else 1).
Theorem pass_quadF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> fourDropL ->
 lin3x07_site.passF n (wid n) lin3f27_link.FV qeQuad.
Proof.
 intros Irr K9 FD B FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & _).
 pose proof (quad_specL K FD B) as Test.
 destruct (lin3ya5_site.quad_line true n FbN lineSide QL Rr c FD Room2 Fit Test (quad_bandL K9 FD B) Bs)
   as (v & vs & g & p & rest & G0 & Rt & mid & Run & Pay & Bv & Rear & RP & RN & At).
 pose proof (lin3x07_four.turns_four n Irr K9) as U4.
 assert (N0:2*S (S (S (S kk)))+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (Eu:u2=u4+2).
 { destruct (lin3h94_tail.turns_specO true (S n) _ N0) as (_ & L4).
   destruct (lin3h94_tail.turns_specO true (S n) (S (S kk)) ltac:(clear - Room2;lia)) as (_ & L2).
   rewrite Lc in L2,L4. clear - L2 L4 U4. lia. }
 pose proof (lin3xx5_quad.quad_land_anym true n (lin3xt6_route.route_even true n Ev Lc) FbN QL v vs g p rest G0 Rt Rr) as T. cbv zeta in T.
 specialize (T FD Room2 Test U4 Pay Bv Rear RP RN).
 destruct (T mid At) as (dst & Run2 & Md).
 assert (W:lin3ya5_route.quadW (lin3xt6_route.route_even true n Ev Lc) u4 (S (S dd))=qeQuad+1).
 { unfold lin3ya5_route.quadW,lin3ya5_route.sideR,lin3xt6_route.route_even,qeQuad,lin3x07_short.qeShort. cbn [lin3xt6_route.rt_w lin3xt6_route.rt_f lin3xt6_route.rt_x]. unfold lin3h94_tail.tailSeedO.
   rewrite Ev,Lc,Eu. fold lineSide. rewrite Nat.mul_add_distr_r. generalize (u4*(PK ka+3)). generalize dd. clear. intros. destruct lineSide;lia. }
 unfold lin3ya5_route.quadP in Md. rewrite W in Md.
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.FV) with 1.
 exact Md.
Qed.
End Short.
(* The stop as a pass of the line. *)
Theorem line_quad_pass n : level n mod 4=1 -> 9<=level n -> lin3h05_origin.first_dateO true (level n)<=lastTurnL (level n) -> fourDropL n ->
 @lin3xs4_line.LinePass n.
Proof.
 intros Irr K9 FD B. do 2 eexists. split;[exact (pass_quadF n Irr K9 FD B)|]. unfold qeQuad. destruct (lineSide n);lia.
Qed.
End lin3ya5_line.

Module lin3ya5_side.
(* The side of the register before the word, from the level alone: K1 at k mod 8 = 0 (child), 2 (pinch), 5 (line), 7 (fold); KE at 4 (child), 6 (pinch),
   1 (line), 3 (fold). quad_stop, quad_stop_kid : the stop of the fourth merge's shorter child, from the band of the date alone (exactDrop). *)
(* The stop under one premise. *)
Import lin3e221_loop.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Theorem quad_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3xx5_num.exactDrop k (lastTurn k) -> lin3xs4_stop.StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 P64 Rt B. assert (K:7<=k) by (clear - Kz;lia). destruct Rt as [M|M].
 - exact (lin3ya5_reg.quad_drop_pinch n0 z Kz Z1 P64 M B).
 - exact (lin3ya5_reg.quad_drop_fold n0 z Kz Z1 P64 M B).
Qed.
Theorem quad_stop_kid n z : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> (64<=lin3e83_law.pK k)%Z ->
 lin3xx5_num.exactDrop k q -> lin3xu1_kid.StopM n (lin3y03_kid.hhOf lin3y03_num.Four q) (lin3y03_kid.cbOf lin3y03_num.Four (lin3e35_kap.PK k)).
Proof. exact (lin3ya5_kid.quad_kid n z). Qed.
(* A stop is a stop (the identity). *)
Lemma front_new P fr q s : lin3h97_link.frontS 9 P fr q s -> lin3h97_link.frontS 9 P fr q s.
Proof. intro H. exact H. Qed.
Theorem stop_new n z mm : lin3xs4_stop.StopOK n z mm -> lin3xs4_stop.StopOK n z mm.
Proof.
 intros (M & fr & qe & h & L & Sz). exists M,fr,qe,h. split;[|exact Sz]. destruct L as [(E & P)|(E & W & P)];[left;split;[exact E|]|right;split;[exact E|split;[exact W|]]];
 intros rear c S;destruct (P rear c S) as (mid & R & Mt);exists mid;(split;[exact R|]);refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ Mt);intro s;apply front_new.
Qed.
End lin3ya5_side.

Module lin3ya4_rear4.
(* Every stop of the child over any sweepable root row (lin3ya4_rear0.RearStop), and the stop cover.
   rear_mode, rear_exitS : a stop from an exit of the trail and a law of the site over any rear. rear_two, rear_four : CrossTwo and CrossFour with R <=
   15/4. rear_full : MergeFour from R > 75/11 on, marker 0 there or gone one turn later. rear_quad : MergeFour with the shorter child.
   rear_cover : at every child level a RearStop, or CrossTwo or CrossFour in the bands KID_two, GAP_four, statements about R alone.
   lin3ya5_stops.rear_stop closes these with lin3yb3_cover. *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num.
Local Notation pK := lin3e83_law.pK.
Local Notation RearStop := lin3ya4_rear0.RearStop.
Local Notation lastMark k u := (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u).
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK lin3e35_kap.PK lin3e223_place.upperP.
Section Stop.
Variables n z:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (Ek:k=z+7) (K4:k mod 4=0) (Pk:(64<=pK k)%Z).
Lemma K7r : 7<=k. Proof. clear -Ek. lia. Qed.
Lemma cb_ok a b : a<=4 -> b<=9 -> a*PK k+b<=4*PK k+9.
Proof. intros A B. pose proof (Nat.mul_le_mono_r a 4 (PK k) A). lia. Qed.
Theorem rear_exitS TD hh cb : lin3xs4_kid.sizes n hh cb -> cb<=4*PK k+9 -> 4<=lin3e705_end.turnsLeft (S n) hh -> lin3ya5_kstop.trailExitS n TD hh cb -> lin3ya4_rear0.RearLaw n TD -> RearStop n hh cb.
Proof.
 intros Sz Cb U Ex Law. split;[exact Sz|]. exists TD. split;[exact Law|]. intros u m Sw.
 exact (lin3ya4_rear1.read_exit n TD hh cb u m K7r Cb (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K7r) Pk) Ex U Sw).
Qed.
(* the law of a chooser mode, over any rear *)
Lemma law_of mode : (forall rear c0,lin3xs4_stop.siteR n rear c0 -> exists dst,c0 -[tm]->* dst /\ lin3f01_site.tailSite n q rear mode dst) -> lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode).
Proof. intros Law rear c Site. exact (lin3xu6_kid.kid_site n mode rear c K7r K4 (Law rear) Site). Qed.
Lemma law_guard mode : chooseStop k q=mode -> lin3f01_site.tailGuard n q mode -> lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode).
Proof.
 intros Cs G. apply law_of. intros rear c (Test & Site). rewrite Cs in Test,Site.
 exact (lin3f01_site.selected_tail n q rear mode c (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7r)) (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7r)) Test G Site).
Qed.
Lemma law_tail mode : lin3y03_num.tailStop k mode -> lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode).
Proof. intros (Cs & Ta). exact (law_guard mode Cs (lin3ex4_kid.guard_of n _ K7r Cs Ta (lin3f03_guard.arith_four k q _ Ta))). Qed.
Lemma exit_mode mode hh cb : lin3x04_exits.trailExit n mode hh cb -> lin3ya5_kstop.trailExitS n (fun rear=>lin3f01_site.tailData n q rear mode) hh cb.
Proof. intros H rear h a t g R Fb Td Pay. destruct (H rear h a t g R Fb Td Pay) as (E & X). subst h. exact X. Qed.
Theorem rear_mode mode hh cb : lin3xs4_kid.sizes n hh cb -> cb<=4*PK k+9 -> 4<=lin3e705_end.turnsLeft (S n) hh -> lin3x04_exits.trailExit n mode hh cb ->
 lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode) -> RearStop n hh cb.
Proof. intros Sz Cb U Ex Law. exact (rear_exitS _ hh cb Sz Cb U (exit_mode mode hh cb Ex) Law). Qed.
Lemma turns hh : 18+4*q<=hh<=20+4*q -> 4<=lin3e705_end.turnsLeft (S n) hh.
Proof. intro H. apply (lin3x04_stop.turns_any n z hh Ek). clear -H. lia. Qed.
Theorem rear_one : chooseStop k q=lin3e787_stop.CrossOne -> RearStop n (18+4*q) (PK k+4).
Proof.
 intro Cs. destruct (lin3xu5_kid.one_parts n z Ek K4 Cs) as (_ & Cb & U & Ex).
 exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n One K7r) Cb U Ex (law_of _ (fun rear c=>lin3xs4_more.one_siteO n rear c (PeanoNat.Nat.lt_le_incl _ _ K7r) Cs))).
Qed.
Theorem rear_two : lin3xm8_stop.twoLeanP k -> RearStop n (19+4*q) (2*PK k+4).
Proof.
 intros (Cs & Hi). destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k q) (4*2^pK k)) as [Lo|Lo].
 - pose proof (conj Cs (conj Lo Hi)) as T.
   exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n Two K7r) (lin3xu6_kid.two_cb n) (turns (19+4*q) ltac:(clear;lia)) (lin3xu6_kid.two_exit_kid n K7r K4 T) (law_of _ (fun rear c=>lin3xu6_reg.two_site_any n rear c (PeanoNat.Nat.lt_le_incl _ _ K7r) T))).
 - assert (T:lin3y03_num.tailStop k lin3e787_stop.CrossTwo) by exact (conj Cs (or_intror Lo)).
   split;[exact (lin3xs4_kid.sizes_of n Two K7r)|]. eexists. split;[exact (law_tail _ T)|].
   intros u m Sw. exact (lin3ya4_rear2.read_two n u m K7r K4 Cs (proj2 T) (turns (19+4*q) ltac:(clear;lia)) Sw).
Qed.
Theorem rear_four : lin3xu6_stop.fourLeanP k -> RearStop n (21+4*q) (4*PK k+9).
Proof.
 intros (Cs & Hi). destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k q) (4*2^pK k)) as [Lo|Lo].
 - pose proof (conj Cs (conj Lo Hi)) as T.
   exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n Four K7r) (le_n _) (lin3xu6_kid.four_turns n z Ek) (lin3xu6_kid.four_exit_kid n K7r K4 T) (law_of _ (fun rear c=>lin3xu6_reg.four_site_any n rear c (PeanoNat.Nat.lt_le_incl _ _ K7r) T))).
 - assert (T:lin3y03_num.tailStop k lin3e787_stop.CrossFour) by exact (conj Cs (or_intror (lin3xu6_branch.four_low _ _ Lo))).
   split;[exact (lin3xs4_kid.sizes_of n Four K7r)|]. eexists. split;[exact (law_tail _ T)|].
   intros u m Sw. exact (lin3ya4_rear3.read_four n u m K7r K4 Cs (proj2 T) Sw).
Qed.
Theorem rear_merge : stopP k Full -> RearStop n (20+4*q) (3*PK k+8).
Proof.
 intros (B & _). pose proof (turns (20+4*q) ltac:(clear;lia)) as U. pose proof (lin3v04_band.full_stop _ _ B) as Cs.
 apply (rear_mode lin3e787_stop.MergeTwo _ _ (lin3xs4_kid.sizes_of n Full K7r) (cb_ok 3 8 ltac:(clear;lia) ltac:(clear;lia)) U (lin3x04_exits.merge_exit n K7r K4 B U)).
 apply law_of. intros rear c (Test & Site). rewrite Cs in Test,Site. cbn [lin3e787_site.selected] in Site.
 exact (lin3v04_tail.tail_merge_base n q rear c (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7r)) Test (lin3v04_band.full_deficit k (PeanoNat.Nat.lt_le_incl _ _ K7r) B) Site).
Qed.
Theorem rear_drop : lin3xu9_reg.dropTwo k q -> RearStop n (20+4*q) (3*PK k+8).
Proof.
 intro B. destruct (lin3xu9_kid.drop_parts n z Ek K4 B) as (U & Ex).
 apply (rear_exitS (lin3xu9_kid.dropTail n) _ _ (lin3xs4_kid.sizes_of n Three K7r) (cb_ok 3 8 ltac:(clear;lia) ltac:(clear;lia)) U (lin3ya5_kstop.exit_plain n _ _ _ Ex)).
 intros rear c Site. exact (lin3xu9_kid.site_law_drops n rear c K7r K4 B Site).
Qed.
Theorem rear_three : stopP k Three -> RearStop n (20+4*q) (3*PK k+8).
Proof.
 intro T. pose proof (turns (20+4*q) ltac:(clear;lia)) as U.
 exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n Three K7r) (cb_ok 3 8 ltac:(clear;lia) ltac:(clear;lia)) U (lin3w32_cthree.three_exit n K7r K4 (proj1 T) (proj2 T) U) (law_tail _ T)).
Qed.
Theorem rear_strip : lin3xp0_stop.threeWideP k -> RearStop n (20+4*q) (3*PK k+8).
Proof.
 intro W. destruct (lin3xt6_kid.strip_parts n z Ek K4 W) as (Rm & U & Ex).
 exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n Three K7r) (cb_ok 3 8 ltac:(clear;lia) ltac:(clear;lia)) U Ex (law_of _ (fun rear c=>lin3xs4_more.three_siteO n rear c (PeanoNat.Nat.lt_le_incl _ _ K7r) (proj1 W) Rm))).
Qed.
Theorem rear_full : lin3xs8_band.fullFour k q -> (0<lastMark k (S q) -> lin3w41_band.liftFour k q) -> RearStop n (18+4*q) (PK k+4).
Proof.
 intros W Lf. pose proof K7r as K. pose proof (lin3xv1_date.root_before_stop k (PeanoNat.Nat.lt_le_incl _ _ K)) as Cq. pose proof (lin3x05_shape.root_big n z Ek) as Big.
 destruct (lin3w41_level.lift_sides n z Ek) as (Rm & U4). split;[exact (lin3xs4_kid.sizes_of n One K)|]. exists (lin3ya4_rear0.putTail n). split.
 - intros rear c Site. destruct (lin3xe9_pass.last_rows k (PeanoNat.Nat.lt_le_incl _ _ K) Cq) as (In & Te & M & Fit & Fo & Di).
   destruct (lin3xs8_stop.full_siteR n rear c (PeanoNat.Nat.lt_le_incl _ _ K) W Rm Site In Te M Fit Fo Di) as (mid & Run & Pay & At).
   destruct (lin3f02_site.four_single n K4) as (E & One).
   destruct (lin3xs8_series.full_series n q (lin3e710_exact.externalGap k q) (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K)) Rm (lin3xs8_band.chooses_full k q (PeanoNat.Nat.lt_le_incl _ _ K) W) Pay) as (_ & _ & _ & _ & _ & X & N).
   destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) _ _ _ _ _ mid E One X N At) as (dst & Pg & F).
   exists dst. split;[exact (progress_trans _ _ _ _ Run Pg)|]. do 5 eexists. split;[|exact (conj Pay F)].
   unfold lin3ya4_rear0.putTail. cbv zeta. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact (lin3xs8_band.fullcap k q ltac:(clear -K;lia) (lin3xs8_band.chooses_full k q (PeanoNat.Nat.lt_le_incl _ _ K) W))|reflexivity].
 - intros u m Sw. destruct (Nat.eq_dec (lastMark k (S q)) 0) as [G|G].
   + destruct Sw as (Root & Lt & Mb & Sw & _). intros B h a t g R Fb TD Pay. unfold lin3ya4_rear0.putTail in TD. cbv zeta in TD. destruct TD as (-> & -> & -> & Cap & ->).
     destruct (lin3xv1_cover.mark_split k ltac:(clear -Cq;lia)) as [J|J];[change (0<lastMark k (S q)) in J;rewrite G in J;destruct (Nat.lt_irrefl 0 J)|].
     exact (lin3xs8_kstop.child_rear n z Ek K4 Pk W J Rm U4 Cq Big u m B Fb g Pay Cap Root Lt Mb Sw).
   + assert (J:0<lastMark k (S q)) by (clear -G;lia). exact (lin3ya4_rear0.read_lift n z u m Ek K4 (Lf J) Rm U4 J Sw).
Qed.
(* marker 0 one turn later forces R > 9 (lin3xv1_kidm.mark_empty), so the band alone is enough *)
Theorem rear_full_any : lin3xs8_band.fullFour k q -> RearStop n (18+4*q) (PK k+4).
Proof.
 intro W. apply (rear_full W). intro J. destruct (Z_lt_le_dec (9*(1021*256*1021*lin3e699_pin.measured k q)) (2^pK k)) as [L|L];[exact (conj L (proj2 W))|].
 destruct (lin3xv1_kidm.mark_empty k K7r Pk (conj (conj (proj1 W) L) J)).
Qed.
Theorem rear_quad : lin3xx5_num.exactDrop k q -> RearStop n (21+4*q) (4*PK k+9).
Proof.
 intro B.
 apply (rear_exitS (lin3ya5_kid.quadKid n) _ _ (lin3xs4_kid.sizes_of n Four K7r) (le_n _) (lin3xu6_kid.four_turns n z Ek) (lin3ya5_kid.quad_exit_kid n z Ek K4 B)).
 intros rear c Site. exact (lin3ya5_kid.quad_site n z rear c Ek K4 B Site).
Qed.
Definition REARGAP (k:nat) : Prop := lin3xv1_kid.KID_two k \/ lin3xv1_cover.GAP_four k.
Theorem rear_cover : (exists hh cb,RearStop n hh cb) \/ REARGAP k.
Proof.
 pose proof K7r as K.
 assert (H:(exists hh cb,RearStop n hh cb) \/ lin3xv1_kid.KID_two k \/ lin3xv1_cover.GAP_four k \/ lin3xv1_kid.KID_merge_four k \/ lin3xv1_kid.KID_mark k).
 { apply (lin3xv1_kid.stop_split k _ K).
   - intro S. do 2 eexists. exact (rear_one S).
   - intro S. do 2 eexists. exact (rear_two S).
   - intro S. do 2 eexists. exact (rear_merge S).
   - intro S. do 2 eexists. exact (rear_drop S).
   - intro S. do 2 eexists. exact (rear_three S).
   - intro S. do 2 eexists. exact (rear_strip S).
   - intro S. do 2 eexists. exact (rear_four S).
   - intro W. left. do 2 eexists. exact (rear_full_any W). }
 unfold REARGAP. destruct H as [H|[H|[H|[H|H]]]];[tauto|tauto|tauto| |destruct (lin3xv1_kidm.mark_empty k K Pk H)].
 left. do 2 eexists. exact (rear_quad (conj (proj2 H) (proj1 H))).
Qed.
End Stop.
End lin3ya4_rear4.

Module lin3ya9_lkid.
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid lin3ya0_z_ex4_kid
 lin3xt6_core lin3xt6_route lin3xt6_three lin3xu9_kid.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Local Notation L6K k := (lin3e37_lean.L6K k).
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.

(* Late and nested late CrossFour on the child route (k = 0 mod 4), any nesting depth, any window of lin3xw6_chain.nestW (above 60/13): the reading lin3ya9_fread.fall_four at head digit x = 0,
   the site lin3xw6_site.tail_four_fall, which is an ordinary trail at pair 22+4q with the late object in the rear (lin3ya9_plan.late_ordinary), the three ends of lin3ya5_kstop.
   Exit K1, digit 1 (XK), residue 3; size as the lean CrossFour stop: head 21+4q, 4*PK+9.  Parts KidStop, KidStopO, StopAny. *)
Local Notation firstIndex := lin3e368_origin.firstIndex.
Local Notation T0 k := (lin3e83_law.tokJ k (firstIndex false (18+4*lastTurn k)+6) (S (S (3+2*(lastTurn k+2)))+2)).
(* the late object with everything behind it *)
Local Notation nestW := lin3xw6_chain.nestW.
Definition lateRear k e0 es w cr rear : list lin3b2_rle.run := let df:=lin3xv3_lwin.dfOf k (T0 k) in
 lin3xv8_fstep.fallObjE k (T0 k) (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es)) []
  (lin3xw6_site.shortTrainN k (S (length es)) w (lin3f01_enter.olderRuns k cr (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k (lastTurn k)) rear))).
Definition lateKid n e0 es : lin3x48_gstop.tdT := fun rear h a t v R => let k:=level n in let q:=lastTurn k in let a0:=lin3f01_enter.trailIndex k (21+4*q) in
 h=22+4*q /\ a=a0+2 /\ t=S (S (3+2*(q+2))) /\ v=L6K k /\
 (4<=a0 /\ firstIndex false (21+4*q)=lin3e36_res.i0K k+a0 /\ lin3e92_inv.expOK (firstIndex false (18+4*q)+6) (t+2) /\
  lin3xe0_trail.seriesL k t (lin3e705_end.tailSeed (S n)+1) (lin3e705_end.turnsLeft (S n) (21+4*q)) (lin3xe0_trail.lateObjs n (21+4*q) a0 t)) /\
 exists cr w,R=lateRear k e0 es w cr rear /\ lin3xv3_num.gapSizeR k w /\ lin3f15_child.rearPrice k cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK k+3))=3.
Local Transparent PK.
Lemma pk_eq k : PK k=2*P0K k+2. Proof. reflexivity. Qed.
Local Opaque PK.
Section Late.
Variables (n z e0:nat) (es:list nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Win : nestW k e0 es (T0 k).
Lemma late_exit_kid : lin3ya5_kstop.trailExitS n (lateKid n e0 es) (21+4*q) (4*PK k+9).
Proof.
 assert (K7:7<=k) by (clear - Kz;lia). unfold lin3ya5_kstop.trailExitS. cbv zeta. fold k q. intros rear h a t v R Fb TD Pay.
 unfold lateKid in TD. cbv zeta in TD. fold k q in TD. set (a0:=lin3f01_enter.trailIndex k (21+4*q)) in *.
 destruct TD as (Eh & Ea & Et & Ev0 & (A4 & X & Ex & Ser) & cr & w & ER & Gs & RP & RN).
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Cnt. fold k q in Cnt.
 destruct (lin3ya5_kid.head_turns n z Kz) as (Eu & Eu1 & Qs). fold k q in Eu,Eu1,Qs.
 pose proof (lin3w60_step.uS_four n z Kz) as U4. set (u:=lin3e705_end.turnsLeft (S n) (21+4*q)) in *.
 assert (N:2*h+4<=lin3e137_cnt.cntA (S n) false) by (clear -Cnt Eh;lia).
 destruct (lin3e705_end.turns_spec (S n) (21+4*q) ltac:(clear -Cnt;lia)) as (_ & Tl). fold u in Tl.
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k in Cs.
 assert (Ub:u<=P0K k) by (clear -Tl Cs;lia). assert (Nb:t<=P0K k) by (clear -Et Qs;lia).
 pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K7;lia))) as Big.
 rewrite Et in Ex. destruct (lin3xw6_chain.nestW_fall k (firstIndex false (18+4*q)+6) (S (S (3+2*(q+2)))+2) e0 es (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear;lia) Ex Win) as (b0 & bs & EB & _ & FB & B0 & Rs & L1 & Lp1 & Lb & Gg & Gr & Mb).
 fold q in EB,FB,B0,Rs,L1,Lp1,Lb,Gg,Gr,Mb.
 pose proof (rt_open (route_kid n K7 Ev Lc) Fb h a t v R) as Op. cbv zeta in Op. fold k in Op.
 specialize (Op (fun e=>lin3e714_reserve.margin 18 (lin3e93_sweep.p4 (lin3e223_place.upperP k)) lin3e93_sweep.K1 1 (u*(PK k+3)+(4*PK k+9)+t+1) 3 e) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)
   ltac:(clear -A4 Ea;lia) ltac:(rewrite Eh,Ea;unfold lin3e368_origin.firstIndex,lin3e368_origin.origin in *;clear -X;lia) N).
 unfold route_kid in Op. cbn [rt_land rt_x rt_f rt_w rt_r] in Op. unfold kidLand in Op. cbv zeta in Op. fold k in Op.
 destruct Op as (e & obj & len & Step & Qe & Eq).
 { intros d0 D0.
   assert (D1:lin3xt6_core.phaseX 17 k 0 false (PK k+4) d0) by exact D0.
   assert (R17:lin3f10_guard.rOK 17) by (unfold lin3f10_guard.rOK;clear;lia). assert (R18:lin3f10_guard.rOK (17+1)) by (unfold lin3f10_guard.rOK;clear;lia).
   assert (Sd:lin3e705_end.tailSeed (S n)=2 \/ lin3e705_end.tailSeed (S n)=1) by (unfold lin3e705_end.tailSeed;rewrite Ev,Lc;clear;lia).
   destruct (lin3ya9_fread.fall_four (length es) 0 17 k false (PK k+4) t (lin3e705_end.tailSeed (S n)+1) u _ (T0 k) b0 bs _ _ w cr (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear) d0
     ltac:(clear;lia) (fun _=>eq_refl) R17 (conj R18 (proj1 (Z.leb_le 17 536870911) eq_refl)) (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear -Sd;lia) Ser ltac:(clear -Ub Eu1 U4;lia) Nb ltac:(rewrite pk_eq;clear -Big;lia) FB B0 Rs L1 Lp1 Lb Mb Gg Gr Gs RP RN D1)
    as (qx & obj & len & e & St & Qx & Mg & Eqq).
   exists obj,len,e. split;[exact St|]. split.
   - replace (u*(PK k+3)+(4*PK k+9)+t+1) with qx; [exact Mg|].
     assert (Sd1:lin3e705_end.tailSeed (S n)=1) by (unfold lin3e705_end.tailSeed;rewrite Ev,Lc;reflexivity). rewrite Sd1 in Qx. clear -Qx. lia.
   - rewrite <-Eqq. rewrite <-EB. rewrite ER.
     change (lin3h94_fold.rearRunsO false n h a t v ?R0) with (lin3e706_single.rearRuns n h a t v R0). rewrite Eh,Ea,Ev0. change (22+4*q) with (S (21+4*q)).
     rewrite <-(lin3ya9_plan.late_runs n (21+4*q) a0 t ltac:(clear -Cnt;lia) A4 ltac:(fold u;clear -Eu1 U4;lia)). reflexivity. }
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 clear - Qs Et. lia.
Qed.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour.
Hypothesis Lo : (60*(1021*256*1021*lin3e699_pin.measured k q)<13*2^pK k)%Z.
Theorem late_site rear c : lin3xs4_stop.siteR n rear c ->
 exists dst,c -[tm]->+ dst /\ exists h a t g R,lateKid n e0 es rear h a t g R /\ (lin3e37_lean.L6K k<=g)%N /\
  lin3f02_child.atChild (S n) (lin3e91_chain.Fb1R (S n)) (lin3e705_end.tailSeed (S n)+1) (lin3e108_l1s.trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) dst.
Proof.
 intros (_ & Site). assert (K:7<=k) by (clear - Kz;lia). fold k q in Site.
 rewrite Stop in Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3f02_site.four_single n K4) as (E & One).
 set (df:=lin3xv3_lwin.dfOf k (T0 k)). set (mm:=length es).
 pose proof (lin3xw6_chain.chain_len k (e0::es) (PK k) (PK k-1) df Win ltac:(discriminate)) as Cl. cbn [length] in Cl. fold mm in Cl.
 assert (Wf:lin3e92_inv.expOK (firstIndex false (18+4*q)+6) (S (S (3+2*(q+2)))+2) ->
   lin3xw6_chain.headOK k (T0 k) (firstn (S mm) (lin3e17_val.dtsN (PK k))) (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es))).
 { intro Ex. destruct (lin3xw6_chain.nestW_fall k (firstIndex false (18+4*lastTurn k)+6) (S (S (3+2*(lastTurn k+2)))+2) e0 es (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear;lia) Ex Win) as (b0 & bs & Eb & Fo). fold df in Eb,Fo. rewrite Eb. exact (proj1 Fo). }
 destruct (lin3xw6_site.tail_four_fall mm _ _ _ n q rear c (PeanoNat.Nat.lt_le_incl _ _ K) eq_refl Stop Lo ltac:(fold k;clear -Cl;lia) Wf Site) as (c1 & cr & w & R0 & RP & RN & Gs & End & Ser & A4 & X & Ei & Ex6).
 cbv zeta in End,Ser,A4,X,Ei,Ex6. fold k in End,Ser,A4,X,Ei,Ex6,RP,RN,Gs.
 change (S (S (S (18+4*q)))) with (21+4*q) in End,Ser,A4,X,Ei. set (a0:=lin3f01_enter.trailIndex k (21+4*q)) in *. set (t:=S (S (3+2*(q+2)))) in *.
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room.
 destruct (lin3ya5_kid.head_turns n z Kz) as (Eu & Eu1 & _). fold k q in Eu,Eu1. pose proof (lin3w60_step.uS_four n z Kz) as U4.
 pose proof (lin3ya9_plan.late_ordinary n (21+4*q) a0 t ltac:(clear -Room;lia) A4 ltac:(fold k in Eu1;clear -Eu1 U4;lia) _ _ _ End) as At. fold k in At. change (S (21+4*q)) with (22+4*q) in At.
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) (22+4*q) (a0+2) t (L6K k) _ c1 E One ltac:(unfold lin3e368_origin.firstIndex,lin3e368_origin.origin in *;clear -X;fold k;lia) ltac:(clear - Room;lia) At) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R0 P)|].
 do 5 eexists. split;[|exact (conj (N.le_refl _) F)].
 unfold lateKid. cbv zeta. fold k q a0 t. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact (conj A4 (conj X (conj Ex6 Ser)))|].
 exists cr,w. split;[reflexivity|exact (conj Gs (conj RP RN))].
Qed.
Hypothesis Pk : (64<=pK k)%Z.
Let hh := hhOf lin3y03_num.Four q.
Let cb := cbOf lin3y03_num.Four (PK k).
Theorem late_free : rootCase k (rootDate k) -> seedGap k -> lin3xs4_kid.KidStop n hh cb.
Proof.
 intros RC Sg. assert (K:7<=k) by (clear -Kz;lia). destruct (lin3ya5_kid.head_turns n z Kz) as (_ & Eu & _). fold k q in Eu. pose proof (lin3w60_step.uS_four n z Kz) as U4.
 assert (U:4<=lin3e705_end.turnsLeft (S n) (21+4*q)) by (rewrite Eu;clear - U4;lia). pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm.
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.Four K)|]. exists (fun U0=>lateKid n e0 es (lin3e787_visit.lastRear k U0)). split.
 - unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (late_site _ c (lin3xs4_stop.site_ordinary n U0 c Site)).
 - exact (lin3ya5_kstop.free_of_exit n (lateKid n e0 es) _ _ K (le_n _) Lm RC Sg late_exit_kid U).
Qed.
Theorem late_occ : rootDate k mod 2=1 -> capped k -> lin3x05_child.occGap k -> lin3xs4_kid.KidStopO n hh cb.
Proof.
 intros Od Ca Og. assert (K:7<=k) by (clear -Kz;lia). destruct (lin3ya5_kid.head_turns n z Kz) as (_ & Eu & _). fold k q in Eu. pose proof (lin3w60_step.uS_four n z Kz) as U4.
 assert (U:4<=lin3e705_end.turnsLeft (S n) (21+4*q)) by (rewrite Eu;clear - U4;lia). pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm.
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.Four K)|]. exists (fun U0=>lateKid n e0 es (lin3x05_site.occRear k U0)). split.
 - unfold lin3ex4_ostop.siteLawOX. intros U0 c Site. exact (late_site _ c (lin3xs4_stop.site_occupied n U0 c Site)).
 - exact (lin3ya5_kstop.occ_of_exit n (lateKid n e0 es) _ _ K (le_n _) Lm Od Ca Og late_exit_kid U).
Qed.
Theorem late_first : rootFirst k (rootDate k) -> lin3xs9_kid.StopAny n hh cb.
Proof.
 intros Fi. assert (K:7<=k) by (clear -Kz;lia). destruct (lin3ya5_kid.head_turns n z Kz) as (_ & Eu & _). fold k q in Eu. pose proof (lin3w60_step.uS_four n z Kz) as U4.
 assert (U:4<=lin3e705_end.turnsLeft (S n) (21+4*q)) by (rewrite Eu;clear - U4;lia). pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm.
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.Four K)|]. exists (fun U0=>lateKid n e0 es (lin3e787_visit.lastRear k U0)). split.
 - unfold lin3w37_stop.siteLawX. intros U0 c Site. exact (late_site _ c (lin3xs4_stop.site_ordinary n U0 c Site)).
 - exact (lin3ya5_kstop.first_of_exit n (lateKid n e0 es) _ _ K (le_n _) Lm Fi late_exit_kid U).
Qed.
Theorem late_kid : lin3xu1_kid.StopM n hh cb.
Proof. split;[|split];[exact late_free|exact late_occ|exact late_first]. Qed.
End Late.
End lin3ya9_lkid.

Module lin3ya9_lpass.
(* Numbers of the line's stop CrossFour in the cascade band, 19208/4091 <= R <= 5, R = 2^pK k / (266864896 y), y = measuredL k (lastTurnL k): the meter
   at the index six on (line_six), room for the crossing (line_prepared, turns_two), and the size, at most one above qeShort (drop_size). *)
Import Individual62 lin3r_rules lin3e35_kap lin3e83_law lin3e221_loop lin3e137_cnt lin3h92_meter lin3h05_origin.
Section Line.
Variable n:nat.
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (countO true QL)))).
Local Notation hh := (S (S (S (S kk)))).
Local Notation tt := (S (S dd)).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) hh).
Hypothesis K9 : 9<=ka.
Hypothesis Irr : ka mod 4=1.
Hypothesis FD : first_dateO true ka<=QL.
(* the meter at the index six on *)
Lemma line_six : Yq ka (jj+6) (2+tt)=(266864896*measuredL ka QL)%Z.
Proof.
 replace jj with (17+8*(QL+2)) by (unfold lin3e227_relay.nextEight,indexO;cbn [lin3e368_origin.origin];clear;lia).
 replace dd with (2+2*(QL+2)) by (unfold lin3e227_relay.twoExtra,countO;cbn [lin3e368_origin.origin];clear;lia).
 set (j:=17+8*(QL+2)). set (d:=2+2*(QL+2)). assert (K:3<=ka) by (clear - K9;lia).
 assert (U:Yq ka j (2+d)=measuredL ka QL) by exact (meter_formulaL ka (QL+2)).
 assert (E:j=4*d+9 /\ 6<=d) by (unfold j,d;clear;lia). clearbody j d.
 pose proof (lin3e134_tok.Yq_j1 ka K j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 pose proof (lin3e134_tok.Yq_j1 ka K j (S (2+d)) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B1.
 replace (j+6) with (j+2+2+2) by lia. replace (2+S (S d)) with (S (S (2+d))) by lia.
 rewrite !(lin3e134_tok.Yq_i2 ka K) by (unfold lin3e134_tok.expZ;lia). lia.
Qed.
Lemma line_prepared : first_dateO true ka<=QL /\ 2*pairsO true (S QL)<=cntA (S n) true /\ 2*kk+12<=cntA (S n) true /\ lin3e36_resK.fitsK ka (lin3e368_origin.pairBase ka true kk+10).
Proof. destruct (lin3v20_room.stop_room n Irr K9) as (_ & _ & A & B & C & _). exact (conj FD (conj A (conj B C))). Qed.
Lemma turns_two : lin3h94_tail.turnsLeftO true (S n) (S (S kk))=S (S u4).
Proof.
 destruct (lin3v20_room.stop_room n Irr K9) as (_ & Lc & _ & B & _).
 destruct (lin3h94_tail.turns_specO true (S n) (S (S kk)) ltac:(clear - B;lia)) as (_ & E1).
 destruct (lin3h94_tail.turns_specO true (S n) hh ltac:(clear - B;lia)) as (_ & E2). rewrite Lc in E1,E2. clear - E1 E2. lia.
Qed.
(* the size *)
Lemma drop_size Ev Lc : lin3xv3_route.olderW (lin3xt6_route.route_even true n Ev Lc) u4 tt=S (lin3x07_short.qeShort n)+(if lin3e709_walk.lastSide false u4 then 0 else 1).
Proof.
 unfold lin3xv3_route.olderW,lin3x07_short.qeShort,lin3xt6_route.route_even. cbn [lin3xt6_route.rt_w lin3xt6_route.rt_f]. unfold lin3h94_tail.tailSeedO. rewrite Ev,Lc,turns_two.
 generalize (if lin3e709_walk.lastSide false u4 then 0 else 1). generalize u4 dd (PK ka). clear. intros u d p s. cbn [Nat.mul Nat.add]. generalize (u*(p+3)). intro y. lia.
Qed.
End Line.
End lin3ya9_lpass.

Module lin3ya9_lline.
(* The line's stop CrossFour, late and nested late, any nesting depth, any window of lin3xw6_chain.nestW of the line's token (lateL k), below 60/13. The
   site lin3yb2_site.four_fallO_again at origin true is an ordinary trail one pair further, so the opening of lin3xt6_route.route_even true applies to it
   as it is; the reading is lin3ya9_fread.fall_four at head digit 1. Front F1, size qeFour = S qeShort, the size of the lean CrossFour pass. *)
Import Individual62 lin3r_rules lin3e35_kap lin3e83_law lin3e221_loop lin3e137_cnt lin3h92_meter lin3h05_origin.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Definition lateL (k:nat) : Z := tokJ k (lin3e227_relay.nextEight (indexO true (lastTurnL k)+8)+6) (S (S (lin3e227_relay.twoExtra (S (S (countO true (lastTurnL k))))))+2).
Section Line.
Variables (n e0:nat) (es:list nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (countO true QL)))).
Local Notation h3 := (S (S (S kk))).
Local Notation tt := (S (S dd)).
Local Notation u3 := (lin3h94_tail.turnsLeftO true (S n) h3).
Hypothesis K9 : 9<=ka.
Hypothesis Irr : ka mod 4=1.
Hypothesis FD : first_dateO true ka<=QL.
Hypothesis Test : lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossFour.
Hypothesis Lo : (60*(266864896*measuredL ka QL)<13*2^pK ka)%Z.
Hypothesis Win : lin3xw6_chain.nestW ka e0 es (lateL ka).
Theorem line_late_passF : lin3x07_site.passF n (wid n) lin3f27_link.F1 (lin3v20_lfour.qeFour n).
Proof.
 intros FbN Rr c Bs. assert (K:7<=ka) by (clear - K9;lia).
 pose proof Lo as Lo6. rewrite <-(lin3ya9_lpass.line_six n K9 Irr FD) in Lo6.
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & _ & Room2 & _).
 set (df:=lin3xv3_lwin.dfOf ka (lateL ka)). set (mm:=length es).
 pose proof (lin3xw6_chain.chain_len ka (e0::es) (PK ka) (PK ka-1) df Win ltac:(discriminate)) as Cl. cbn [length] in Cl. fold mm in Cl.
 assert (Wa:lin3e92_inv.expOK (jj+6) (tt+2) -> exists b0 bs,lin3xw6_chain.chainBs (PK ka) (PK ka-1) df (e0::es)=b0::bs /\
   lin3xw6_chain.fallOK ka mm (lateL ka) b0 bs (lin3xw6_chain.chainLf (PK ka-1) (e0::es)) (lin3xw6_chain.chainG (PK ka) df (e0::es))).
 { intro Ex. exact (lin3xw6_chain.nestW_fall ka (jj+6) (tt+2) e0 es (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear;lia) Ex Win). }
 destruct (lin3yb2_site.four_fallO_again true mm (lin3xw6_chain.chainBs (PK ka) (PK ka-1) df (e0::es)) (lin3xw6_chain.chainLf (PK ka-1) (e0::es)) (lin3xw6_chain.chainG (PK ka) df (e0::es)) n FbN QL Rr c K (lin3ya9_lpass.line_prepared n K9 Irr FD) Test Lo6 ltac:(clear -Cl;lia))
  as (mid & cr & w & Run & RP & RN & Gs & At & Tu & Ser & A4 & X & N & Ex2).
 { intro Ex. destruct (Wa Ex) as (b0 & bs & Eb & Fo). rewrite Eb. exact (proj1 Fo). }
 { exact Bs. }
 destruct (Wa Ex2) as (b0 & bs & EB & _ & FB & B0 & Rs & L1 & Lp1 & Lb & Gg & Gr & Mb).
 fold (lateL ka) in At. set (a:=lin3h94_tail.trailIndexO ka true h3) in *.
 pose proof (lin3h96_series.count_smallO true n) as Cs. pose proof (lin3x07_four.turns_four n Irr K9) as U4.
 destruct (lin3h94_tail.turns_specO true (S n) (S h3) N) as (_ & L4).
 assert (Eu:u3=S (lin3h94_tail.turnsLeftO true (S n) (S h3))) by exact Tu.
 assert (Tb:2*tt+2*lin3h94_tail.turnsLeftO true (S n) (S h3)<=cntA (S n) true+2).
 { clear - L4 X A4 Room2. unfold a,lin3h94_tail.trailIndexO,lin3e368_origin.pairBase,lin3e227_relay.twoExtra,pairsO,countO,lin3e368_origin.firstIndex in *. cbn [lin3e368_origin.origin] in *. lia. }
 pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as Big.
 assert (Ts:lin3h94_tail.tailSeedO true (S n)=2) by (unfold lin3h94_tail.tailSeedO;rewrite Ev,Lc;reflexivity).
 pose proof (lin3xt6_route.rt_open (lin3xt6_route.route_even true n Ev Lc) FbN (S h3) (a+2) tt (lin3e37_lean.L6K ka)) as Op. cbv zeta in Op.
 specialize (Op (lin3xv8_fstep.fallObjE ka (lateL ka) (lin3xw6_chain.chainBs (PK ka) (PK ka-1) df (e0::es)) (lin3xw6_chain.chainLf (PK ka-1) (e0::es)) (lin3xw6_chain.chainG (PK ka) df (e0::es)) [] (lin3xw6_site.shortTrainN ka (S mm) w (lin3f01_enter.olderRuns ka cr Rr)))
   (fun e=>lin3e714_reserve.margin 9 (lin3e93_sweep.p4 (lin3e223_place.upperP ka)) lin3e93_sweep.K1 0 (lin3v20_lfour.qeFour n) 3 e) Rr
   ltac:(clear -A4;lia) ltac:(unfold lin3e368_origin.firstIndex in *;clear -X;lia) N).
 unfold lin3xt6_route.route_even in Op. cbn [lin3xt6_route.rt_land lin3xt6_route.rt_x lin3xt6_route.rt_f lin3xt6_route.rt_w lin3xt6_route.rt_r] in Op.
 destruct (Op) with (src:=mid) as (dst & Run2 & Md).
 { intros d0 D0.
   destruct (lin3ya9_fread.fall_four mm 1 8 ka false (PK ka+7) tt (lin3h94_tail.tailSeedO true (S n)+1) u3 _ (lateL ka) b0 bs _ _ w cr Rr d0
     ltac:(clear;lia) ltac:(discriminate) ltac:(unfold lin3f10_guard.rOK;clear;lia) ltac:(unfold lin3f10_guard.rOK;clear;lia) (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(rewrite Ts;clear;lia) Ser
     ltac:(rewrite Eu;clear -Tb Cs U4;lia) ltac:(clear -Tb Cs U4;lia) ltac:(assert (PKe:PK ka=2*P0K ka+2) by reflexivity;rewrite PKe;clear -Big;lia) FB B0 Rs L1 Lp1 Lb Mb Gg Gr Gs RP RN D0)
    as (qx & obj & len & e & St & Qx & Mg & Eqq).
   exists obj,len,e. split;[exact St|]. split.
   - replace (lin3v20_lfour.qeFour n) with qx;[exact Mg|]. rewrite Ts in Qx. unfold lin3v20_lfour.qeFour,lin3v20_lfour.fourH,lin3v20_lfour.fourT. clear -Qx. lia.
   - rewrite <-Eqq,<-EB. reflexivity. }
 { exact At. }
 exists dst,3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 unfold lin3x03_tape.enteredF. refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ Md). intros e He.
 cbn [lin3x03_tape.slack]. rewrite Nat.add_0_r. exact He.
Qed.
Theorem line_late : lin3xs4_line.LinePass n.
Proof. do 2 eexists. split;[exact line_late_passF|]. rewrite (lin3xe1_wire.size_four n K9 Irr). clear. lia. Qed.
End Line.
End lin3ya9_lline.

Module lin3ya9_kid.
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid lin3ya0_z_ex4_kid
 lin3xt6_core lin3xt6_route lin3xt6_three lin3xu9_kid.
Local Notation pK := lin3e83_law.pK.
Local Notation uS := lin3w60_step.uS.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Local Notation L6K k := (lin3e37_lean.L6K k).

(* CrossFour's shorter child on the child route (k = 0 mod 4), 19208/4091 <= R <= 5: the trail relation (crossKid) and its exit (cross_exit_kid), by
   lin3ya5_route.quad_route at route_kid (head digit x = 0, either parity of the last turn). Exit KV, digit 0. Size stated as stop Four: head 21+4q,
   4*PK+9. lin3yb3_kid has the stops. *)
Definition crossKid n : lin3x48_gstop.tdT := fun rear h a t v R => let k:=level n in let q:=lastTurn k in
 h=22+4*q /\ a=lin3h94_tail.trailIndexO k false h /\ t=S (S (3+2*(q+2))) /\ v=L6K k /\
 (4<=a /\ lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a /\ lin3e92_inv.expOK (lin3e36_res.i0K k+(a-2)) (2+t) /\
  (2^pK k<=5*lin3e83_law.Yq k (lin3e36_res.i0K k+(a-2)) (2+t))%Z /\ (lin3e92_crossz.capK k<=lin3e83_law.tokJ k (lin3e36_res.i0K k+(a-2)) (t+1))%Z) /\
 exists vs g p rest G0 Rt,R=lin3e20_zone.trailRuns (vs++[g]) Rt /\ lin3xv3_num.dropsRearR k vs g p rest Rt (lin3f01_enter.olderRuns k G0 (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) /\
  lin3f15_child.rearPrice k G0 /\ lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK k+3))=3.
Theorem cross_exit_kid n z : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3ya5_kstop.trailExitS n (crossKid n) (21+4*q) (4*PK k+9).
Proof.
 intros k q Kz K4. assert (K7:7<=k) by (clear - Kz;lia). unfold lin3ya5_kstop.trailExitS. cbv zeta. fold k q. intros rear h a t v R Fb TD Pay.
 unfold crossKid in TD. cbv zeta in TD. fold k q in TD. destruct TD as (Eh & Ea & Et & Ev0 & (A4 & X & Ex & P5 & Cap) & vs & g & p & rest & G0 & Rt & ER & Rear & RP & RN).
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Cnt. fold k q in Cnt.
 pose proof (lin3w60_step.uS_four n z Kz) as U4.
 destruct (lin3ya5_kid.head_turns n z Kz) as (Eu & Eu1 & Qs). fold k q in Eu,Eu1,Qs. rewrite <-Eh in Eu.
 assert (N:2*h+4<=lin3e137_cnt.cntA (S n) false) by (clear -Cnt Eh;lia).
 assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 pose proof (lin3xv3_cross.cross_series false n h t v) as Se. cbv zeta in Se. fold k in Se. rewrite <-Ea in Se.
 destruct (Se A4 X N ltac:(rewrite Et;clear;lia) Ex ltac:(clear -P5 Pos;lia) Cap Pay) as (Ser & _ & _). clear Se.
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k in Cs.
 assert (Sm:2*t+2*uS n<=lin3e137_cnt.cntA (S n) false+2).
 { rewrite <-Eu. destruct (lin3e705_end.turns_spec (S n) h N) as (_ & L). clear -L X A4 Ex N Ea Et Eh. unfold lin3h94_tail.trailIndexO,lin3e368_origin.pairBase in *. unfold lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 pose proof (lin3ya5_route.quad_route false n (route_kid n K7 Ev Lc) Fb h a t v vs g p rest G0 Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) as T. cbv zeta in T. fold k in T.
 change (lin3h94_tail.turnsLeftO false (S n) h) with (lin3e705_end.turnsLeft (S n) h) in T,Ser. rewrite Eu in T,Ser.
 specialize (T A4 X N Ser ltac:(clear -Sm Cs U4;lia) ltac:(clear -Sm Cs U4 Et;lia) ltac:(rewrite Ev0;exact (lin3xu9_two.lean_broad k (PeanoNat.Nat.lt_le_incl _ _ K7))) (lin3ya5_lift.rear_side _ _ _ _ _ _ _ _ Rear) RP RN).
 unfold kidLand in T. cbv zeta in T. fold k in T.
 destruct T as (e & obj & len & Step & Qe & Eq).
 assert (W:lin3ya5_route.quadW (route_kid n K7 Ev Lc) (uS n) t=uS n*(PK k+3)+5*PK k+2*q+23+(if lin3e709_walk.lastSide false (uS n) then 0 else 1)).
 { unfold lin3ya5_route.quadW,lin3ya5_route.sideR,route_kid. cbn [rt_w rt_f rt_x]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. rewrite Et. clear. destruct (lin3e709_walk.lastSide false (uS n));lia. }
 unfold lin3ya5_route.quadP in Qe. rewrite W in Qe. subst R.
 exists e. eexists. exists 3,lin3x04_pass.XV,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 rewrite Eu1. clear - Qs. destruct (lin3e709_walk.lastSide false (uS n));lia.
Qed.
End lin3ya9_kid.

Module lin3ya9_ltest.
(* The head token of the late CrossFour on pinch, fold and child (head_six). *)
Import lin3r_rules lin3e221_loop lin3y03_num lin3w48_fast lin3xe2_num lin3ya0_free.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation N4 := (1021*256*1021).
Section WidthS.

(* The head token of pinch, fold and child *)
Lemma head_six k : (6<=k)%nat -> let q:=lastTurn k in let i:=(lin3e368_origin.firstIndex false (18+4*q)+6)%nat in let j:=(S (S (3+2*(q+2)))+2)%nat in
 lin3e92_inv.expOK i j /\ lin3e83_law.Yq k i j=N4*lin3e699_pin.measured k q.
Proof.
 intros K q i j. set (j0:=lin3e368_origin.firstIndex false (18+4*q)) in *. set (d:=(3+2*(q+2))%nat) in *.
 pose proof (lin3e699_space.mature_room k K) as MR. pose proof (proj1 (lin3e699_bound.turn_spec k K)) as L. fold q in L.
 assert (Ej:j0=(20+8*(q+2))%nat) by (unfold j0,lin3e368_origin.firstIndex,lin3e368_origin.origin;lia).
 assert (LE:lin3e224_class.largeExp k j0 d) by (rewrite Ej;unfold d;apply lin3e525_relay.current_range;lia). unfold lin3e224_class.largeExp in LE.
 assert (U:lin3e83_law.Yq k j0 (2+d)=lin3e699_pin.measured k q) by (rewrite Ej;exact (lin3e699_guard.meter_formula k (q+2))).
 split;[unfold lin3e92_inv.expOK,i,j;lia|]. unfold i,j. rewrite <-U.
 assert (K3:(3<=k)%nat) by lia.
 pose proof (lin3e134_tok.Yq_j1 k K3 j0 (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 pose proof (lin3e134_tok.Yq_j1 k K3 j0 (S (2+d)) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B1.
 replace (S (S d)+2)%nat with (S (S (2+d))) by lia. replace (j0+6)%nat with (j0+2+2+2)%nat by lia.
 rewrite !(lin3e134_tok.Yq_i2 k K3) by (unfold lin3e134_tok.expZ;lia). lia.
Qed.

End WidthS.
End lin3ya9_ltest.

Module lin3yb2_route.
(* The late trail with its gap w and any rear, once over lin3xt6_route.Route: any origin, any route, any depth of the window lin3xw6_chain.nestW.
   lateRearT : the late object of the token T with the shorter train A, the gap w and the rear O.
   late_land : exit lateP: KV, digit rt_x, residue 3, size lateW.  It is the exit of the fourth merge's shorter child (lin3ya5_route.quadP): the same register.
   two_line, two_pair : lin3yb2_site's CrossTwo sites with the window as hypothesis. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_pin lin3e478_moves lin3e331_unit lin3f01_tight
 lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone
 lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e700_space
 lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard
 lin3e787_stop lin3xu9_route lin3h94_tail lin3h94_fold lin3h05_origin.
Local Opaque trailIndex measured previousGaps.
Definition lateRearT k (T:Z) e0 es w (O:list lin3b2_rle.run) : list lin3b2_rle.run := let df:=lin3xv3_lwin.dfOf k T in
 lin3xv8_fstep.fallObjE k T (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es)) [] (lin3xw6_site.shortTrainN k (S (length es)) w O).
Definition lateW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+PK (level n)+4-(tailSeedO o (S n)+1)-rt_x RT.
Definition lateP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV (rt_x RT) (lateW RT u t) 3 e.
Lemma phase_old r k x f q s : (r<=536870911)%Z -> phaseX r k x f q s -> lin3xt6_core.phaseX r k x f q s.
Proof. intros H P. destruct f;exact P. Qed.
Theorem late_land o n (RT:Route o n) Fb h a t i j e0 es w Rr :
 let ka:=level n in let u:=turnsLeftO o (S n) h in let T:=tokJ ka i j in
 6<=ka -> 4<=a -> firstIndex o h=i0K ka+a -> 2*S h+4<=cntA (S n) o -> 2<=j -> expOK i j -> lin3xw6_chain.nestW ka e0 es T ->
 lin3xe0_trail.seriesL ka t (tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) ->
 4<=u<=P0K ka -> t<=P0K ka -> lin3xv3_num.gapSizeR ka w ->
 rt_land RT Fb (S h) (a+2) t (L6K ka) (lateRearT ka T e0 es w Rr) (lateP RT u t) Rr.
Proof.
 intros ka u T K7 A4 Xa Hc J2 Ex Win Ser U4 T1 Gs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1 & Rc). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 destruct (lin3xw6_chain.nestW_fall ka i j e0 es K7 J2 Ex Win) as (b0 & bs & EB & _ & FB & B0 & Rs & L1 & Lp1 & Lb & Gg & Gr & Mb). fold T in EB,FB,B0,Rs,L1,Lp1,Lb,Gg,Gr,Mb.
 apply (rt_open RT);[clear -A4;lia|unfold firstIndex in *;fold ka;clear -Xa;lia|exact Hc|]. fold ka. intros d0 D0.
 destruct (lin3yb2_read.fall_rear (length es) (rt_x RT) (rt_r RT) ka (rt_f RT) (rt_w RT) t (tailSeedO o (S n)+1) u _ T b0 bs _ _ w Rr d0
   X1 Xf ltac:(unfold rOK,lin3f10_guard.rOK in *;clear -R0 Rc;lia) ltac:(unfold rOK,lin3f10_guard.rOK in *;clear -R0 Rc;lia) K7 ltac:(clear -Tag;lia) Ser U4 T1 Sz FB B0 Rs L1 Lp1 Lb Mb Gg Gr Gs (phase_old _ _ _ _ _ _ Rc D0)) as (qx & obj & len & e & St & Qx & _ & _ & Mg & Eq).
 exists obj,len,e. split;[exact St|]. split.
 - unfold lateP. fold ka. unfold lateW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+PK ka+4-(tailSeedO o (S n)+1)-rt_x RT) with qx by (clear -Qx;lia). exact Mg.
 - unfold lateRearT. cbv zeta. rewrite EB. exact Eq.
Qed.
Lemma win_head k i j e0 es : 6<=k -> 2<=j -> lin3xw6_chain.nestW k e0 es (tokJ k i j) -> let df:=lin3xv3_lwin.dfOf k (tokJ k i j) in
 S (length es)<=PK k /\ (expOK i j -> lin3xw6_chain.headOK k (tokJ k i j) (firstn (S (length es)) (lin3e17_val.dtsN (PK k))) (lin3xw6_chain.chainBs (PK k) (PK k-1) df (e0::es)) (lin3xw6_chain.chainLf (PK k-1) (e0::es)) (lin3xw6_chain.chainG (PK k) df (e0::es))).
Proof.
 intros K J Win df. split.
 - pose proof (lin3xw6_chain.chain_len k (e0::es) (PK k) (PK k-1) df Win ltac:(discriminate)) as Cl. cbn [length] in Cl. clear -Cl. lia.
 - intro Ex. destruct (lin3xw6_chain.nestW_fall k i j e0 es K J Ex Win) as (b0 & bs & Eb & Fo). fold df in Eb,Fo. rewrite Eb. exact (proj1 Fo).
Qed.
Local Notation prepared o n Q := (first_dateO o (level n)<=Q /\ 2*pairsO o (S Q)<=cntA (S n) o /\ 2*pairsO o Q+12<=cntA (S n) o /\ lin3e36_resK.fitsK (level n) (pairBase (level n) o (pairsO o Q)+10)).
Theorem two_line o n Fb Q (Rr:list run) e0 es c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=lin3e227_relay.nextEight (indexO o Q+8) in let d:=lin3e227_relay.twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let t:=S d in let T:=tokJ ka (j+2) (t+2) in
 6<=ka -> prepared o n Q -> stopSpec ka j d CrossTwo -> (60*Yq ka (j+2) (2+t)<13*2^pK ka)%Z -> lin3xw6_chain.nestW ka e0 es T ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists dst w,c -[tm]->+ dst /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO o n (Lres (S n) Fb) (S h) (a+2) t (L6K ka) (lateRearT ka T e0 es w Rr) dst /\
  lin3xe0_trail.seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*S h+4<=cntA (S n) o /\ expOK (j+2) (t+2).
Proof.
 intros ka k j d h a t T K7 Pr Test Lo Win Bs. destruct (win_head ka (j+2) (t+2) e0 es K7 ltac:(clear;lia) Win) as (Mb & Wf).
 destruct (lin3yb2_site.two_fall_line o (length es) _ _ _ n Fb Q Rr c K7 Pr Test Lo Mb Wf Bs) as (dst & w & Run & Gs & At & _ & Q0).
 exists dst,w. exact (conj Run (conj Gs (conj At Q0))).
Qed.
Theorem two_pair n q rear e0 es c :
 let ka:=level n in let j:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=19+4*q in let a:=trailIndexO ka false h in let t:=S d in let T:=tokJ ka (j+2) (t+2) in
 6<=ka -> q=lastTurn ka -> stopSpec ka j d CrossTwo -> (60*Yq ka (j+2) (2+t)<13*2^pK ka)%Z -> lin3xw6_chain.nestW ka e0 es T ->
 lin3e787_pair.pairSite n q rear CrossTwo c ->
 exists dst w,c -[tm]->* dst /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO false n (Lres (S n) (Fb1R (S n))) (S h) (a+2) t (L6K ka) (lateRearT ka T e0 es w (trailRuns (previousGaps ka q) rear)) dst /\
  lin3xe0_trail.seriesL ka t (tailSeedO false (S n)+1) (turnsLeftO false (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO false n (S h))) /\
  4<=a /\ firstIndex false h=i0K ka+a /\ 2*S h+4<=cntA (S n) false /\ expOK (j+2) (t+2).
Proof.
 intros ka j d h a t T K7 Eq Test Lo Win Bs. destruct (win_head ka (j+2) (t+2) e0 es K7 ltac:(clear;lia) Win) as (Mb & Wf).
 destruct (lin3yb2_site.two_fall_pair (length es) _ _ _ n q rear c K7 Eq Test Lo Mb Wf Bs) as (dst & w & Run & Gs & At & _ & Q0).
 exists dst,w. exact (conj Run (conj Gs (conj At Q0))).
Qed.
End lin3yb2_route.

Module lin3yb2_line.
(* Late and nested late CrossTwo on the line, any depth, below 60/13: lin3yb2_route.late_land at route_even true, the site lin3yb2_route.two_line.
   lateL2 k : the line's token at the index two on.  Exit FV, size qeShort.  LinePass. *)
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt lin3h92_meter lin3e27_geo
 lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3w48_pow lin3w11_tests
 lin3y01g_num lin3xu9_line.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Definition lateL2 (k:nat) : Z := tokJ k (lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL k)+8)+2) (S (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL k)))))+2).
Section Line.
Variables (n e0:nat) (es:list nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation u1 := (lin3h94_tail.turnsLeftO true (S n) (S kk)).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S kk))))).
Hypothesis K9 : 9<=ka.
Hypothesis Irr : ka mod 4=1.
Hypothesis FD : lin3h05_origin.first_dateO true ka<=QL.
Lemma line_two_meter : lin3e92_inv.expOK (jj+2) (S dd+2) /\ Yq ka (jj+2) (2+S dd)=(1021*measuredL ka QL)%Z.
Proof.
 pose proof (lin3v20_tail4.large_line true n QL FD) as Lg. unfold lin3e224_class.largeExp in Lg.
 split;[unfold lin3e92_inv.expOK;clear -Lg;lia|].
 replace jj with (17+8*(QL+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [origin];clear;lia).
 replace dd with (2+2*(QL+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [origin];clear;lia).
 set (j:=17+8*(QL+2)). set (d:=2+2*(QL+2)). assert (K:3<=ka) by (clear - K9;lia).
 assert (U:Yq ka j (2+d)=measuredL ka QL) by exact (meter_formulaL ka (QL+2)).
 assert (E:j=4*d+9 /\ 6<=d) by (unfold j,d;clear;lia). clearbody j d.
 pose proof (lin3e134_tok.Yq_j1 ka K j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 replace (2+S d) with (S (2+d)) by lia. rewrite (lin3e134_tok.Yq_i2 ka K) by (unfold lin3e134_tok.expZ;lia). lia.
Qed.
Hypothesis Test : lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossTwo.
Hypothesis Lo : (60*(1021*measuredL ka QL)<13*2^pK ka)%Z.
Hypothesis Win : lin3xw6_chain.nestW ka e0 es (lateL2 ka).
Theorem line_two_passF : lin3x07_site.passF n (wid n) lin3f27_link.FV (lin3x07_short.qeShort n).
Proof.
 intros FbN Rr c Bs. assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & _).
 destruct line_two_meter as (Ex & Y).
 destruct (lin3yb2_route.two_line true n FbN QL Rr e0 es c (PeanoNat.Nat.lt_le_incl _ _ K) (conj FD (conj Count (conj Room2 Fit))) Test ltac:(rewrite Y;exact Lo) Win Bs) as (mid & w & Run & Gs & At & Ser & A4 & X & N & _).
 pose proof (lin3x07_four.turns_four n Irr K9) as U4.
 assert (Eu:u1=u4+3).
 { destruct (lin3h94_tail.turns_specO true (S n) (S (S (S (S kk)))) ltac:(clear - Room2;lia)) as (_ & L4).
   destruct (lin3h94_tail.turns_specO true (S n) (S kk) ltac:(clear - Room2;lia)) as (_ & L2).
   rewrite Lc in L2,L4. clear - L2 L4 U4. lia. }
 pose proof (lin3h96_series.count_smallO true n) as Cs. destruct (lin3h94_tail.turns_specO true (S n) (S kk) ltac:(clear - Room2;lia)) as (_ & L1).
 pose proof (lin3yb2_route.late_land true n (lin3xt6_route.route_even true n Ev Lc) FbN (S kk) (lin3h94_tail.trailIndexO ka true (S kk)) (S dd) (jj+2) (S dd+2) e0 es w Rr (PeanoNat.Nat.lt_le_incl _ _ K) A4 X N ltac:(clear;lia) Ex Win Ser
   ltac:(split;[rewrite Eu;clear -U4;lia|clear -L1 Cs;lia]) ltac:(clear -L1 Cs Room2 X;unfold lin3h05_origin.pairsO,lin3e227_relay.twoExtra,lin3h05_origin.countO in *;cbn [origin] in *;lia) Gs) as T.
 destruct (T mid At) as (dst & Run2 & Md).
 assert (W:lin3yb2_route.lateW (lin3xt6_route.route_even true n Ev Lc) u1 (S dd)=lin3x07_short.qeShort n+1).
 { assert (E2:lin3h94_tail.turnsLeftO true (S n) (S (S kk))=u4+2).
   { destruct (lin3h94_tail.turns_specO true (S n) (S (S (S (S kk)))) ltac:(clear - Room2;lia)) as (_ & L4).
     destruct (lin3h94_tail.turns_specO true (S n) (S (S kk)) ltac:(clear - Room2;lia)) as (_ & L2).
     rewrite Lc in L2,L4. clear - L2 L4 U4. lia. }
   unfold lin3yb2_route.lateW,lin3xt6_route.route_even,lin3x07_short.qeShort. cbn [lin3xt6_route.rt_w lin3xt6_route.rt_f lin3xt6_route.rt_x]. unfold lin3h94_tail.tailSeedO.
   rewrite Ev,Lc,E2,Eu. rewrite !Nat.mul_add_distr_r. generalize (u4*(PK ka+3)). generalize dd. clear. intros. lia. }
 unfold lin3yb2_route.lateP in Md. rewrite W in Md.
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.FV) with 1. exact Md.
Qed.
Theorem line_two : lin3xs4_line.LinePass n.
Proof. do 2 eexists. split;[exact line_two_passF|]. split;[apply le_n|apply Nat.le_add_r]. Qed.
End Line.
End lin3yb2_line.

Module lin3yb2_reg.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e223_token lin3e368_origin lin3e36_res lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep lin3xt6_core lin3xt6_route lin3xt6_three
 lin3xt6_reg lin3xu9_reg.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
(* Late and nested late CrossTwo on pinch and fold, any depth, below 60/13: one law (two_exit) for any Route, one proof of the parts over RegRoute.
   kv_pass     : any stop law that ends on KV, digit 1, residue 3, size w, is turned by the first saved marker to the front FE, size w - 1 (the last half of lin3ya5_reg.quad_drop_reading, the law an argument).
   two_pinch, two_fold : StopOK.  Size: that of lin3ya5_reg.quadQ with side term 0. *)
Import lin3e83_law.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation uS := lin3w60_step.uS.
Local Notation T0 k := (tokJ k (20+8*(lastTurn k+2)+2) (S (3+2*(lastTurn k+2))+2)).
Local Notation nestW := lin3xw6_chain.nestW.
Definition twoQ n (RT:Route false n) := lin3yb2_route.lateW RT (turnsLeft (S n) (19+4*lastTurn (level n))) (S (3+2*(lastTurn (level n)+2))).
Lemma two_meter k : 6<=k -> let q:=lastTurn k in lin3e92_inv.expOK (20+8*(q+2)+2) (S (3+2*(q+2))+2) /\ Yq k (20+8*(q+2)+2) (2+S (3+2*(q+2)))=(1021*lin3e699_pin.measured k q)%Z.
Proof.
 intros K7 q. pose proof (lin3e699_space.mature_room k K7) as MR. pose proof (proj1 (lin3e699_bound.turn_spec k K7)) as L. fold q in L.
 assert (LE:lin3e224_class.largeExp k (20+8*(q+2)) (3+2*(q+2))) by (apply lin3e525_relay.current_range;clear -MR L;lia). unfold lin3e224_class.largeExp in LE.
 assert (U:Yq k (20+8*(q+2)) (2+(3+2*(q+2)))=lin3e699_pin.measured k q) by exact (lin3e699_guard.meter_formula k (q+2)).
 pose proof (lin3e134_tok.Yq_i2 k ltac:(clear -K7;lia) (20+8*(q+2)) (S (2+(3+2*(q+2)))) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (lin3e134_tok.Yq_j1 k ltac:(clear -K7;lia) (20+8*(q+2)) (2+(3+2*(q+2))) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 split;[unfold lin3e92_inv.expOK;lia|]. replace (2+S (3+2*(q+2))) with (S (2+(3+2*(q+2)))) by lia. lia.
Qed.
Theorem two_exit n z (RT:Route false n) e0 es rear src : let m:=S n in let k:=level n in let q:=lastTurn k in
 let h:=20+4*q in let a:=lin3h94_tail.trailIndexO k false (19+4*q)+2 in let t:=S (3+2*(q+2)) in
 k=z+7 -> chooseStop k q=lin3e787_stop.CrossTwo -> (60*(1021*lin3e699_pin.measured k q)<13*2^pK k)%Z -> nestW k e0 es (T0 k) -> siteR n rear src ->
 exists R mid,src -[tm]->* mid /\ lin3h94_tail.tailAtO false n (lin3e96_ind.Lres m (Fb1R m)) h a t (lin3e37_lean.L6K k) R mid /\
  rt_land RT (Fb1R m) h a t (lin3e37_lean.L6K k) R (lin3yb2_route.lateP RT (turnsLeft m (19+4*q)) t) (lin3e20_zone.trailRuns (previousGaps k q) rear).
Proof.
 intros m k q h a t Kz Stop Lo Win (Test & Site). assert (K7:6<=k) by (clear -Kz;lia). fold k q in Test,Site. rewrite Stop in Test,Site.
 destruct (two_meter k K7) as (Ex & Y). fold q in Ex,Y.
 destruct (lin3yb2_route.two_pair n q rear e0 es src K7 eq_refl Test ltac:(fold k;rewrite Y;exact Lo) Win Site) as (mid & w & Run & Gs & At & Ser & A4 & X & N & Ex2).
 fold k in Run,Gs,At,Ser,A4,X,N,Ex2. fold m in Ser,At,N.
 pose proof (lin3w24_fold.turns_four3 n z Kz) as U4. unfold lin3v16_four.uFour in U4. fold m k q in U4.
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k m in Cs.
 destruct (turns_spec m (19+4*q) ltac:(clear -N;lia)) as (_ & Tl). destruct (turns_spec m (18+4*q+3) ltac:(pose proof (lin3f01_site.last_room n K7) as C;fold k q m in C;clear -C;lia)) as (_ & Tl3).
 exists (lin3yb2_route.lateRearT k (T0 k) e0 es w (lin3e20_zone.trailRuns (previousGaps k q) rear)),mid. split;[exact Run|]. split;[exact At|].
 exact (lin3yb2_route.late_land false n RT (Fb1R m) (19+4*q) (lin3h94_tail.trailIndexO k false (19+4*q)) t (20+8*(q+2)+2) (S (3+2*(q+2))+2) e0 es w (lin3e20_zone.trailRuns (previousGaps k q) rear) K7 A4 X N ltac:(clear;lia) Ex Win Ser
  ltac:(fold k m;change (lin3h94_tail.turnsLeftO false m (19+4*q)) with (turnsLeft m (19+4*q));clear -Tl Tl3 U4 Cs;lia) ltac:(fold k;unfold t;clear -N Cs;lia) Gs).
Qed.
(* any stop law ending on KV: the turn at the first saved marker *)
Theorem kv_pass n M w : 6<=level n -> (64<=lin3e83_law.pK (level n))%Z -> let k:=level n in let q:=lastTurn k in 128<=upperP (S (S n)+2) -> 64<=w ->
 (forall rear src,siteR n rear src -> exists mid,src -[tm]->+ mid /\ lin3i03_front.passedM (M (Fb1R (S n))) (S n) false w 3 (lin3e20_zone.trailRuns (previousGaps k q) rear) mid) ->
 w+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q<=lin3e714_train.limit (upperP k) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (w-1).
Proof.
 intros K7 P64 k q P0 Q64 Law Lim. unfold lin3xs4_stop.onePass. cbv zeta. fold k q. intros rear c Site.
 destruct (Law rear c Site) as (mid & Run & Pa).
 set (m:=S n) in *. set (gs:=previousGaps k q) in *.
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & Tg). cbv zeta in Len. fold gs in Len,Tg.
 pose proof (lin3w23_marker.last_marker k K7 P64) as J0. fold q in J0.
 rewrite <-Len in Lim,J0|-*.
 change (upperP k) with (upperP (S m+2)) in Tg,Lim |- *.
 destruct gs as [|g0 gs'] eqn:Eg;[cbn [length] in J0;lia|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
 destruct (lin3i08_root.met_turn _ m w g0 gs' rear mid P0 Tg1 Q64 ltac:(clear -Lim;lia) Pa) as (d1 & R1 & Pa1).
 destruct (lin3i08_root.met_gaps _ m w gs' rear d1 P0 Tg2 Q64 ltac:(clear -Lim;lia) Pa1) as (d2 & R2 & Pa2).
 exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
 replace (w-1+S (length gs')) with (w+length gs') by (clear -Q64;lia). exact Pa2.
Qed.
Section Parts.
Variables (n0 z e0:nat) (es:list nat).
Let n := S n0.
Let k := level n.
Let q := lastTurn k.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Stop : chooseStop k q=lin3e787_stop.CrossTwo.
Hypothesis Lo : (60*(1021*lin3e699_pin.measured k q)<13*2^pK k)%Z.
Hypothesis Win : nestW k e0 es (T0 k).
Lemma turns_up : turnsLeft (S n) (19+4*q)=uS n+3.
Proof.
 pose proof (lin3f01_site.last_room n ltac:(fold k;clear -Kz;lia)) as Rm. fold k q in Rm. unfold uS,lin3e705_gate.tailPairs. fold k q.
 destruct (turns_spec (S n) (19+4*q) ltac:(clear -Rm;lia)) as (_ & L1). destruct (turns_spec (S n) (18+4*S q) ltac:(clear -Rm;lia)) as (_ & L2). clear -L1 L2. lia.
Qed.
Theorem two_reg RT M : RegRoute n RT M -> sizeP n z (M (Fb1R (S n))) lin3f27_link.FE (twoQ n RT-1) (18+4*q+2) ->
 onePass n (M (Fb1R (S n))) lin3f27_link.FE (twoQ n RT-1).
Proof.
 intros RG Sz. assert (Rm:twoQ n RT-1+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 assert (K7:6<=k) by (clear -Kz;lia). pose proof RG as [Er Ex Ld].
 destruct (lin3xu6_reg.size_floor n RT M RG) as (P0 & W1 & _ & Tg0).
 apply (kv_pass n M (twoQ n RT) K7 P64 P0);fold k q.
 - unfold twoQ,lin3yb2_route.lateW. rewrite Ex. fold k q. rewrite turns_up. change (lin3h94_tail.tailSeedO false (S n)) with (tailSeed (S n)). clear -W1 Tg0. unfold PK. lia.
 - intros rear src Site. destruct (two_exit n z RT e0 es rear src Kz Stop Lo Win Site) as (R & src' & Run0 & At & L). fold k q in At,L.
   destruct (Ld _ _ _ _ _ _ _ _ L src' At) as (mid & Run & e & W' & G' & t' & Qe & Rest).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ Run0 Run)|]. exists e,W',G',t'. split;[|exact Rest].
   unfold lin3h96_walk.deadR. change (S (S n)+2) with k. unfold lin3yb2_route.lateP in Qe. fold k in Qe. rewrite Er,Ex in Qe. exact Qe.
 - clear -Rm. lia.
Qed.
Theorem two_pinch : k mod 4=2 -> StopOK n z (S q).
Proof.
 intros M2. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap. pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 assert (Sz:sizeP n z (mP n) lin3f27_link.FE (twoQ n (route_odd n Ev Two)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold twoQ,lin3yb2_route.lateW,route_odd,lin3h94_tail.tailSeedO. cbn [rt_w rt_f rt_x]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite Ev,Two. fold k q. rewrite turns_up.
   rewrite !Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -Sw Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (two_reg _ _ (reg_pinch n Ev Two) Sz)]|exact Sz].
Qed.
Theorem two_fold : k mod 4=3 -> StopOK n z (S q).
Proof.
 intros M3. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 assert (Sz:sizeP n z (mF n) lin3f27_link.FE (twoQ n (route_even false n Ev One)-1) (18+4*q+2)).
 { pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3v08_fold.uT in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. unfold lin3v08_fold.uT. fold k q. rewrite Eu.
   unfold twoQ,lin3yb2_route.lateW,route_even,lin3h94_tail.tailSeedO. cbn [rt_w rt_f rt_x]. change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)). rewrite One,Ev. fold k q. rewrite turns_up.
   rewrite !Nat.mul_add_distr_r. split;[discriminate|]. split;[clear;lia|]. generalize (uS n*(PK k+3)). intro y. clear -Cap. split;[lia|]. split;[lia|]. split;[lia|exact Cap]. }
 do 4 eexists. split;[left;split;[reflexivity|exact (two_reg _ _ (reg_fold n Ev One) Sz)]|exact Sz].
Qed.
End Parts.
End lin3yb2_reg.

Module lin3yb2_cover.
(* The head tokens of the crossings with their sizes. A = 2^pK k, x = 1021 y, w = 1021*256*1021 y, y = measured k (lastTurn k); on the line y = measuredL
   k (lastTurnL k).
   head_two, head_four, head_twoL, head_fourL : the four head tokens as tokJ k i j. *)
Import lin3e221_loop lin3e83_law lin3h92_meter lin3xw5_cover lin3ya9_lpass.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Definition twoT (k:nat) : Z := tokJ k (20+8*(lastTurn k+2)+2) (S (3+2*(lastTurn k+2))+2).

(* the four head tokens *)
Lemma head_two k : 6<=k -> exists i j,2<=j /\ lin3e92_inv.expOK i j /\ (4*j<=i+4 /\ i<=4*j) /\ Yq k i j=(1021*measured k (lastTurn k))%Z /\ tokJ k i j=twoT k.
Proof.
 intro K. destruct (lin3yb2_reg.two_meter k K) as (Ex & Y). do 2 eexists. split;[|split;[exact Ex|split;[|split;[|reflexivity]]]];[clear;lia|clear;lia|].
 rewrite <-Y. f_equal. clear. lia.
Qed.
Lemma head_four k : 6<=k -> exists i j,2<=j /\ lin3e92_inv.expOK i j /\ (4*j<=i+4 /\ i<=4*j) /\ Yq k i j=(1021*256*1021*measured k (lastTurn k))%Z /\ tokJ k i j=lin3xv3_lwin.lateT k.
Proof.
 intro K. destruct (lin3ya9_ltest.head_six k K) as (Ex & Y). cbv zeta in Ex,Y. do 2 eexists. split;[|split;[exact Ex|split;[|split;[exact Y|reflexivity]]]];[clear;lia|]. unfold lin3e368_origin.firstIndex. cbn [lin3e368_origin.origin]. clear. lia.
Qed.
Section LineTok.
Variable N : nat.
Hypothesis K9 : 9<=level N.
Hypothesis K41 : level N mod 4=1.
Lemma head_twoL : exists i j,2<=j /\ lin3e92_inv.expOK i j /\ (4*j<=i+4 /\ i<=4*j) /\ Yq (level N) i j=(1021*measuredL (level N) (lastTurnL (level N)))%Z /\ tokJ (level N) i j=lin3yb2_line.lateL2 (level N).
Proof.
 destruct (lin3yb2_line.line_two_meter N K9 K41 (FD N K9)) as (Ex & Y). do 2 eexists. split;[|split;[exact Ex|split;[|split;[|reflexivity]]]];[clear;lia| |].
 - unfold lin3e227_relay.nextEight,lin3h05_origin.indexO,lin3e227_relay.twoExtra,lin3h05_origin.countO. cbn [lin3e368_origin.origin]. clear. lia.
 - rewrite <-Y. f_equal. clear. lia.
Qed.
Lemma head_fourL : exists i j,2<=j /\ lin3e92_inv.expOK i j /\ (4*j<=i+4 /\ i<=4*j) /\ Yq (level N) i j=(266864896*measuredL (level N) (lastTurnL (level N)))%Z /\ tokJ (level N) i j=lin3ya9_lline.lateL (level N).
Proof.
 pose proof (lin3ya9_lpass.line_six N K9 K41 (FD N K9)) as Y. pose proof (lin3v20_tail4.large_line true N _ (FD N K9)) as Lg. unfold lin3e224_class.largeExp in Lg.
 do 2 eexists. split;[|split;[|split;[|split;[|reflexivity]]]];[clear;lia|unfold lin3e92_inv.expOK;clear -Lg;lia| |].
 - unfold lin3e227_relay.nextEight,lin3h05_origin.indexO,lin3e227_relay.twoExtra,lin3h05_origin.countO. cbn [lin3e368_origin.origin]. clear. lia.
 - rewrite <-Y. f_equal. clear. lia.
Qed.
End LineTok.
End lin3yb2_cover.

Module lin3yb3_route.
(* The reading behind any cascade whose word has the weak price (lin3xv3_num.dropsRearR), once over Route: any origin, any route (head digit 1 or 0),
   either parity of the last turn. dropsRearR and dropFacts are what lin3yb3_site leaves. drops_landR : the rear Rr directly behind the word (CrossTwo):
   exit lin3xu9_route.dropsP. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e223_token lin3e368_origin lin3e36_res lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep lin3xt6_core lin3xt6_route lin3xt6_three
 lin3xt6_reg lin3xu9_reg lin3e83_law.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Definition dropFacts o n h a t : Prop := let ka:=level n in
 4<=a /\ firstIndex o h=i0K ka+a /\ 2*h+4<=cntA (S n) o /\ lin3e92_inv.expOK (i0K ka+(a-2)) (2+t) /\ (2^pK ka<=5*Yq ka (i0K ka+(a-2)) (2+t))%Z /\ (lin3e92_crossz.capK ka<=tokJ ka (i0K ka+(a-2)) (t+1))%Z.
Lemma facts_series o n h a t : a=lin3h94_tail.trailIndexO (level n) o h -> 6<=level n -> 3<=t -> dropFacts o n h a t -> let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 lin3f11_walk.seriesW ka (lin3e37_lean.L6K ka) t (lin3h94_tail.tailSeedO o (S n)+1) u (lin3e108_l1s.trlO ka (i0K ka+(a-2)) t (lin3e37_lean.L6K ka) [] (lin3h94_fold.finalPlanO o n h)) /\ (4<=u -> u<=P0K ka /\ t<=P0K ka).
Proof.
 intros Ea K7 T3 (A4 & X & N & Ex & P5 & Cap) ka u. fold ka in Ea,K7,A4,X,Ex,P5,Cap.
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 pose proof (lin3xv3_cross.cross_series o n h t (lin3e37_lean.L6K ka)) as Se. cbv zeta in Se. fold ka in Se. rewrite <-Ea in Se.
 destruct (Se A4 X N T3 Ex ltac:(clear -P5 Pos;lia) Cap (N.le_refl _)) as (Ser & _ & _). split;[exact Ser|]. intro U4.
 pose proof (lin3h96_series.count_smallO o n) as Cs. fold ka in Cs.
 destruct (lin3h94_tail.turns_specO o (S n) h N) as (_ & L). fold u in L.
 assert (O1:lin3e368_origin.origin o<=1) by (destruct o;cbn;(clear;lia)).
 clear -L X A4 Ex N Cs U4 O1. unfold lin3e92_inv.expOK,firstIndex in *. lia.
Qed.
Theorem drops_landR o n (RT:Route o n) Fb h a t vs g p rest R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 a=lin3h94_tail.trailIndexO ka o h -> 6<=ka -> 3<=t -> 4<=u -> dropFacts o n h a t -> lin3xv3_num.dropsRearR ka vs g p rest R Rr ->
 rt_land RT Fb h a t (lin3e37_lean.L6K ka) (trailRuns (vs++[g]) R) (lin3xu9_route.dropsP RT u t) Rr.
Proof.
 intros ka u Ea K7 T3 U4 Fa Rear. destruct (facts_series o n h a t Ea K7 T3 Fa) as (Ser & Sm). cbv zeta in Ser,Sm. fold ka u in Ser,Sm. destruct (Sm U4) as (Ub & Tb). destruct Fa as (A4 & Xa & Hc & _). fold ka in Xa.
 pose proof (lin3ya5_lift.rear_side ka (lin3e709_walk.lastSide (rt_f RT) u) _ _ _ _ _ _ Rear) as (Pj & Pl & Bvs & Bg & Rg & HR & Wp).
 assert (K:3<=ka) by (clear -K7;lia).
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold ka. intros d0 D0.
 destruct (lin3ya5_walk.drops_walkB (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u t _ vs p _ g rest d0 Pj Pl X1 Xf R0 R1 K Ser (conj U4 Ub) ltac:(clear - T3 Tb ka;lia) ltac:(clear - Tag;lia) Sz (lin3xu9_two.lean_broad ka K7) Bvs Bg Rg Wp D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold lin3xu9_route.dropsP,lin3xu9_route.dropsW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+(2*PK ka+2)+3+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
End lin3yb3_route.

Module lin3yb3_reg.
(* Pinch and fold for any stop that leaves on K1 (size dropsQ), the stop an argument, and CrossTwo for 75/16 < R <= 5.
   k1Exit n RT : from the site, any rear, a trail that the route RT reads to dropsP.  k1_pinch, k1_fold : StopOK from k1Exit.
   twoHigh k q : 75 x < 16 A, A <= 5 x, x = 1021 y.  two_k1; two_high_pinch, two_high_fold. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e223_token lin3e368_origin lin3e36_res lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep lin3xt6_core lin3xt6_route lin3xt6_three
 lin3xt6_reg lin3xu9_reg lin3e83_law.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation dropsQ := lin3xu9_reg.dropsQ.
Local Notation pinch_dropsQ := lin3xu9_reg.pinch_dropsQ.
Local Notation fold_dropsQ := lin3xu9_reg.fold_dropsQ.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Definition k1Exit n (RT:Route false n) : Prop := let m:=S n in let k:=level n in let q:=lastTurn k in
 forall rear src,siteR n rear src -> exists h a t v R mid,src -[tm]->+ mid /\ lin3h94_tail.tailAtO false n (lin3e96_ind.Lres m (Fb1R m)) h a t v R mid /\
  rt_land RT (Fb1R m) h a t v R (lin3xu9_route.dropsP RT (uT n) (S (3+2*(q+2)))) (lin3e20_zone.trailRuns (previousGaps k q) rear).
Theorem k1_reading_reg n RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 6<=k -> k1Exit n RT -> 4<=uT n -> dropsQ n RT+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k) ->
 lin3xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT).
Proof.
 intros [Er Ex Ld] k q K7 B U4 Lim. unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
 destruct (B rear c Site) as (h & a & t & v & R & mid & Run & At & T). fold k q in Run,At,T.
 destruct (Ld _ _ _ _ _ _ _ _ T mid At) as (dst & Run2 & At2).
 unfold lin3xu9_route.dropsP in At2. rewrite Er,Ex in At2. fold (dropsQ n RT) in At2.
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tg0.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(fold k;lia))) as Big.
 assert (Q64:64<=dropsQ n RT) by (unfold lin3xu9_reg.dropsQ,lin3xu9_route.dropsW,PK in *;clear - Sz Tg0 Big U4;lia).
 destruct (lin3xi9_pass.read_saved n _ _ rear dst K7 Q64 Lim At2) as (e & R3 & At3).
 exists e. split;[|exact At3]. exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run Run2) R3).
Qed.
Theorem k1_stop_reg n z RT M h : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in
 k=z+7 -> k1Exit n RT -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT) h -> lin3xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.F1 (dropsQ n RT).
Proof.
 intros RG k q Kz B Sz. exact (k1_reading_reg n RT M RG ltac:(fold k;clear - Kz;lia) B (lin3v15_turn.turns_four_any n z Kz) (lin3xi9_pass.size_room n z _ _ _ _ Kz Sz)).
Qed.
Theorem k1_pinch n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 0<=z -> k mod 4=2 -> (forall RT,k1Exit n RT) -> lin3xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz Z1 K4 B. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v14_twin.qeMP n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_pinch n0 z K4 N4)];
   unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 pose proof (route_pinch n K4) as RT0. clear RT0.
 set (Ev:=proj1 (lin3i05_law.two_left n K4)). set (Two:=proj2 (lin3i05_law.two_left n K4)).
 do 4 eexists. split;[left;split;[reflexivity|]|exact Sz].
 rewrite <-(pinch_dropsQ n Ev Two) in Sz|-*. exact (k1_stop_reg n z _ _ _ (reg_pinch n Ev Two) Kz (B _) Sz).
Qed.
Theorem k1_fold n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 0<=z -> k mod 4=3 -> (forall RT,k1Exit n RT) -> lin3xs4_stop.StopOK n z (S q).
Proof.
 intros n k q Kz Z1 K4 B. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xi9_pass.qeSF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_fold n0 z K4 N4)];
   unfold lin3xi9_pass.qeSF,lin3v08_exit.shortSize;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
 set (Ev:=proj1 (lin3i16_three.three_left n K4)). set (One:=proj2 (lin3i16_three.three_left n K4)).
 do 4 eexists. split;[left;split;[reflexivity|]|exact Sz].
 rewrite <-(fold_dropsQ n Ev One) in Sz|-*. exact (k1_stop_reg n z _ _ _ (reg_fold n Ev One) Kz (B _) Sz).
Qed.
Definition twoHigh k q : Prop := let x:=(1021*lin3e699_pin.measured k q)%Z in (75*x<16*2^pK k /\ 2^pK k<=5*x)%Z.
Theorem two_k1 n z RT : level n=z+7 -> chooseStop (level n) (lastTurn (level n))=lin3e787_stop.CrossTwo -> twoHigh (level n) (lastTurn (level n)) -> k1Exit n RT.
Proof.
 intros Kz Stop (B1 & _) rear src (Test & Site). cbv zeta in B1. set (k:=level n) in *. set (q:=lastTurn k) in *. assert (K7:6<=k) by (clear -Kz;lia). rewrite Stop in Test,Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3yb2_reg.two_meter k K7) as (_ & Y). fold q in Y.
 destruct (lin3yb3_site.two_pairH n q rear src K7 eq_refl Test ltac:(fold k;rewrite Y;exact B1) Site) as (vs & g & p & rest & Rt & mid & Run & Rear & A4 & X & N & _ & Ex & P5 & Cap & At).
 fold k in Rear,A4,X,Ex,P5,Cap,At.
 do 6 eexists. split;[exact Run|]. split;[exact At|].
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U4. unfold lin3v08_fold.uT in U4 |- *. fold k q in U4 |- *. replace (18+4*q+2) with (20+4*q) in U4 |- * by (clear;lia).
 exact (lin3yb3_route.drops_landR false n RT (Fb1R (S n)) (20+4*q) _ (S (3+2*(q+2))) vs g p rest Rt _ eq_refl K7 ltac:(clear;lia) U4 (conj A4 (conj X (conj N (conj Ex (conj P5 Cap))))) Rear).
Qed.
Theorem two_high_pinch n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 0<=z -> k mod 4=2 -> chooseStop k q=lin3e787_stop.CrossTwo -> twoHigh k q -> StopOK n z (S q).
Proof. intros n k q Kz Z1 M St B. exact (k1_pinch n0 z Kz Z1 M (fun RT=>two_k1 n z RT Kz St B)). Qed.
Theorem two_high_fold n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 0<=z -> k mod 4=3 -> chooseStop k q=lin3e787_stop.CrossTwo -> twoHigh k q -> StopOK n z (S q).
Proof. intros n k q Kz Z1 M St B. exact (k1_fold n0 z Kz Z1 M (fun RT=>two_k1 n z RT Kz St B)). Qed.
End lin3yb3_reg.
