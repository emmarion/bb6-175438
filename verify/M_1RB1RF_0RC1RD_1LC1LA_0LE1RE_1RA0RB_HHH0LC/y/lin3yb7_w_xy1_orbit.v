(* lin3yb7_w_xy1_orbit (stage lin3xy1), written by work/lin3xy1/gen.py: the orbit of the rows and the two row statements of the line (rows_given, rows_bumped) from rectangles with marker bound (8+4h+q)/2. The marker bound of the row's rectangle is K0 with 7+4h+q <= 2 K0 (before: 5+2h, one marker more than a row at slot 0 or 1 ever has). Proofs of the source otherwise unchanged. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3e227_relay lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e257_budget lin3e288_reserve lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e584_row lin3e636_ports lin3e659_bound lin3e664_prefix lin3e695_drop lin3e714_train lin3e716_iter lin3e716_rear lin3e729_slots lin3ex6_open lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h32_rows lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i38_root lin3i42_link lin3v20_mid lin3w03_size lin3w09_root lin3x03_calls lin3x03_root lin3x17_row lin3xg2_call lin3xg2_free lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xs6_z_xg2_free lin3xt3_lcut lin3ya7_rest lin3ya8_z_xt0_lkind lin3ya8_z_xt0_tall lin3w09_cut lin3h18_touch lin3h17_e512_turn lin3ex6u_c_i37_inst.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation callG := lin3i36_line.callG.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
From L3 Require lin3yb7_w_xy1_one lin3yb7_w_xy1_row lin3xs6_z_xg2_kind lin3x20_guard lin3x24_calls lin3i38_root lin3yb1_again lin3yb1_rows2 lin3ex6u_c_h50_bridge lin3ex6u_c_x03_v_i35_ten lin3xf3_ofree lin3i41_prices.
Local Notation towerV := lin3i36_visit.towerV.
Local Notation callV := lin3i36_line.callV.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation tollL := lin3e227_upper.tollL.
(* a tied row's step, marker bound generic (lin3ex6u_c_i37_inst.tie_step has 5+2(h+k) <= K) *)
Lemma tie_stepK d r h k q (l':rowsT) qs' P g u W x U K :
 lin3x17_row.rowRect d W x U K -> x 0=r -> P=dP d -> u=thirdDate h -> (forall i, g i=rowIn d r i) ->
 lin3i37_bridge.tcnt l' qs'=k -> q<=3 -> 8+4*(h+k)+q<=U -> 7+4*(h+k)+q<=2*K ->
 lin3i37_bridge.tieOK l' qs' (Pnx (dP d)) (childClock d r) h ->
 lin3i37_bridge.tieOK ((d,r,h)::l') (q::qs') P g u.
Proof.
 intros R E EP Eu Eg Ek Hq HU HK OK. subst r. cbn [lin3i37_bridge.tieOK tl hd]. rewrite Ek.
 split;[exact EP|]. split;[exact Eu|]. split;[exact Eg|]. split;[exact (proj1 (proj2 R))|].
 split;[intros i Hi;apply (lin3ex6u_c_h50_bridge.rect_paid d W x U K R i);clear - Hi HU HK;lia|].
 split;[exact Hq|]. split;[|exact OK].
 intros v Hv. unfold thirdDate in Hv. apply (lin3ex6u_c_h50_bridge.rect_fund d W x U K R v);[clear - Hv HU Hq;lia|].
 pose proof (Nat.Div0.mul_div_le v 2) as Hd. revert HK Hv Hd. generalize (v/2). clear. intros. lia.
Qed.
Lemma half2 h q : 7+4*h+q<=2*((8+4*h+q)/2).
Proof. pose proof (Nat.div_mod_eq (8+4*h+q) 2). pose proof (Nat.mod_upper_bound (8+4*h+q) 2 ltac:(discriminate)). lia. Qed.
Lemma markers h q : 4+2*h<=(8+4*h+q)/2.
Proof. pose proof (half2 h q). lia. Qed.
Section Rows.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat) (u2:nat) (v2:lin3e257_budget.fields) (uu:nat->nat) (vv:nat->lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Local Notation ten := (lin3i37_inst.rowsTen n d2 ds).
Local Notation qsj := (qsL qf).
Local Notation rowAt := (lin3ya3_rows.rowAt n h2x Hf uu vv).
Local Notation wordAt := (lin3ya3_rows.wordAt n h2x Hf uu vv).
Local Notation listed := (lin3ya3_rows.listed n m h2x c Hf u2 v2 uu vv).
Local Notation allAt := (lin3ya3_rows.allAt n M m h2x Hf u2 v2 uu vv).
Local Notation rowKind := (lin3ya3_rows.rowKind n h2x c Hf qf uu vv).
Local Notation twoKind := (lin3ya3_rows.twoKind n m h2x q2 u2 v2).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Hypothesis Sl : lin3yb7_ready.rowSlots q2 qf.
Hypothesis Ti : rowTies M c Hf qf.
Hypothesis Rect : forall j,j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) ((8+4*Hf j+qf j)/2).
Hypothesis Two : lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (8+4*h2x+q2) ((8+4*h2x+q2)/2).
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma cM : c<M. Proof. exact (proj2 (proj2 Ch)). Qed.
Let late : forall j,j<=c -> thirdDate (Hf j)+qf j<=Mj j.
Proof. intros j J. exact (proj1 (proj2 Ch) j (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ J cM))). Qed.
Let size := lin3xg2_orbit.size n K.
Let link := lin3xg2_orbit.link n K.
Let base := lin3xg2_orbit.base n.
Let chain_two := lin3xg2_orbit.chain_two n K.
Let link_two := lin3xg2_orbit.link_two n K.
Let below_two := lin3xg2_orbit.below_two n.
Let call_all := lin3xg2_orbit.call_all n m K Lim.
Let two_late : thirdDate h2x+q2<m := proj1 Ch.
Let quota : forall j,qf j<=3 := proj2 Sl.
Let tie_at := lin3xg2_orbit.tie_at M c Hf qf Ti.
Let tie_count := lin3xg2_orbit.tie_count n M c Hf qf Ti.
Let two_rapid := lin3xg2_orbit.two_rapid n K.
Let two_size := lin3xg2_orbit.two_size n K.
Let compatible_two := lin3xg2_orbit.compatible_two n K.
Lemma towerC a : forall i P g, i+S a=S c -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) ->
 towerV (rowsC n d2 ds i (S a)) P g (Mj i) (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Mj (S c)).
Proof.
 pose proof cM as CM. induction a as [|a IH];intros i P g Ei EP Eg.
 - assert (i=c) by (clear - Ei;lia). subst i. pose proof (late c (le_n _)) as Lt.
   apply (lin3ex6u_c_i37_inst.tv_rect' (ds c) (bT c) _ _ _ _ _ _ _ (Mj c) (Hf c) _ _ _ (Rect c (Nat.lt_le_incl _ _ CM)) (base c) EP (fun v _=>Eg v));
   [clear - Lt;lia|clear;lia|apply markers|]. apply lin3i36_visit.tv_nil. apply le_n.
 - assert (J:i<=c) by (clear - Ei;lia). assert (JM:i<=M) by (clear - J CM;lia). assert (J95:i<=195+ka) by (clear - JM EM K;lia). pose proof (late i J) as Lt.
   apply (lin3ex6u_c_i37_inst.tv_rect' (ds i) (bT i) _ _ _ _ _ _ _ (Mj i) (Hf i) _ _ _ (Rect i JM) (base i) EP (fun v _=>Eg v));
   [clear - Lt;lia|clear;lia|apply markers|].
   exact (IH (S i) _ _ ltac:(clear - Ei;lia) (size i J95) (fun v=>link i v J95)).
Qed.
Lemma tower_u : towerV ((d2,amK)::rowsC n d2 ds 0 (S c)) (Pnx (upperP ka)) (callG n) m (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Hf c).
Proof.
 pose proof two_late as Lt.
 apply (lin3ex6u_c_i37_inst.tv_rect' d2 amK _ _ _ _ _ _ _ m h2x _ _ _ Two eq_refl below_two call_all);
  [clear - Lt;lia|clear;lia|apply markers|].
 exact (towerC c 0 _ _ eq_refl (eq_sym (proj1 chain_two)) link_two).
Qed.
Lemma visits_all FbN : visitsV (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Hf c) (stackV (callV n FbN) ((d2,amK)::rowsC n d2 ds 0 (S c))).
Proof.
 apply (lin3i36_visit.tower_visits _ _ _ _ _ _ _ _ tower_u).
 exact (lin3x24_calls.call_visitsV n (4*m+11) K7 Lim Room FbN m (le_n _)).
Qed.
Lemma ties_ok a : forall i P g, i+a=M -> c<i -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) ->
 lin3i37_bridge.tieOK (ten i (S a)) (qsj i (S a)) P g (13*4^(S a)-3).
Proof.
 induction a as [|a IH];intros i P g Ei Ci EP Eg.
 - assert (i=M) by (clear - Ei;lia). subst i. rewrite <-(lin3i37_inst.third_ten 0).
   destruct (lin3ex6u_c_x03_v_i35_ten.tower_ten n 80 80 0 80 K I I Lf) as (_ & T & _).
   assert (E6:ka-6=M) by (clear - EM;lia). rewrite E6 in T.
   destruct (T M (le_n _)) as (RA & Pay & _). rewrite Nat.sub_diag in Pay.
   change (3*4^0-3+4^0*10) with 10 in Pay.
   cbn [lin3i37_inst.rowsTen qsL lin3i37_bridge.tieOK lin3i37_bridge.tcnt tl hd].
   split;[exact EP|]. split;[reflexivity|]. split;[exact Eg|]. split;[exact RA|].
   split;[intros v Hv;apply Pay;change (13*4^0-3+0) with 10 in Hv;exact Hv|].
   split;[exact (quota M)|]. split;[|exact I].
   pose proof (Rect M (le_n _)) as R. rewrite (proj1 (proj2 Ti)) in R. rewrite <-(base M).
   intros v Hv. change (13*4^0-3+0) with 10 in Hv. unfold thirdDate in Hv.
   apply (lin3ex6u_c_h50_bridge.rect_fund (ds M) _ _ _ _ R v);[clear - Hv;lia|].
   apply Nat.Div0.div_le_mono. clear - Hv. lia.
 - rewrite <-(lin3i37_inst.third_ten (S a)).
   pose proof (tie_count a (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)) as E. rewrite <-(tie_at i ltac:(clear - Ei Ci;lia)) in E.
   assert (Ji:i<=M) by (clear - Ei;lia). assert (J95:i<=195+ka) by (clear - Ji EM K;lia).
   pose proof (Rect i Ji) as R. rewrite <-E in R.
   exact (tie_stepK (ds i) (bT i) (13*4^(S a)-3) (lin3i37_bridge.tcnt (ten (S i) (S a)) (qsj (S i) (S a))) (qf i) (ten (S i) (S a)) (qsj (S i) (S a)) P g _ _ _ _ _
    R (base i) EP eq_refl Eg eq_refl (quota i) (le_n _) (half2 _ _)
    (IH (S i) _ _ ltac:(clear - Ei;lia) ltac:(clear - Ci;lia) (size i J95) (fun v=>link i v J95))).
Qed.
(* the cut row two, as lin3xg2_orbit.fit_two *)
Lemma fit_two : lin3yb7_ready.dateOK ka 1 (dt2 h2x q2) -> (tollL (dP d2)<=rowPrice d2 amK (dt2 h2x q2))%Z -> lin3xg2_row.cutFit d2 amK 1 h2x q2 m.
Proof.
 intros Big Toll2. pose proof two_late as Lt. exact (lin3yb7_w_xy1_one.fit_rect d2 amK _ _ h2x q2 _ Two (half2 _ _) eq_refl 1 m (proj1 Sl) eq_refl two_rapid (lin3i37_inst.lined_d3 ka 80 80 0 K7) compatible_two
  (lin3yb7_ready.date_age ka d2 1 (dt2 h2x q2) two_size Big) Toll2 Lt).
Qed.
Theorem kind_tie j : j<=M -> dt Hf qf j=Mj j -> lin3xs6_z_xg2_kind.kindAt n h2x c Hf qf j (lin3x20_guard.tieFront3 (qf j)).
Proof.
 intros JM Eq. pose proof (Rect j JM) as R. destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). unfold lin3xs6_z_xg2_kind.kindAt. rewrite <-Eq. rewrite <-(base j). split.
 - intros _. exact (lin3xg2_row.pass_tie _ _ (Hf j) (qf j) (proj2 Sl j) (lin3yb7_w_xy1_one.fund_rect _ _ _ _ _ _ _ R (half2 _ _) eq_refl (proj2 Sl j))).
 - intros mg fr Mg. right. exact (lin3yb7_w_xy1_row.tie_free3 ka (S (S j)) (ds j) _ _ (Hf j) (qf j) _ K7 El Ek Ep R (half2 _ _) mg fr (proj2 Sl j) Mg).
Qed.
Variables (f2:lin3f27_link.front->lin3f27_link.front) (ff:nat->lin3f27_link.front->lin3f27_link.front).
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis K2 : twoKind f2.
Hypothesis Kd : forall j,j<=M -> rowKind j (ff j).
Lemma rows_up a : forall i P g, i+a=S c -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) -> lin3xg2_row.rowsPass P g (rowsC n d2 ds i a) (Mj (S c)) (Mj i) (Mj i) (wordAt i a).
Proof.
 pose proof cM as CM. induction a as [|a IH];intros i P g Ei EP Eg.
 - assert (i=S c) by (clear - Ei;lia). subst i. apply lin3xg2_row.rows_nil.
 - assert (J:i<=c) by (clear - Ei;lia). assert (JM:i<=M) by (clear - J CM;lia). assert (J95:i<=195+ka) by (clear - JM EM K;lia).
   pose proof (late i J) as Lt.
   exact (lin3xg2_row.rows_cons P g (ds i) (bT i) (rowsC n d2 ds (S i) a) (Mj (S c)) (Hf i) _ (Mj i) (Mj i) _ (wordAt (S i) a) EP (fun v _=>Eg v)
    (lin3yb7_w_xy1_one.gate_rect _ _ _ _ _ _ _ (Rect i JM) (half2 _ _) (eq_sym (lin3i27_grow.baseT_low n d2 ds i))) (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Lt) (le_n _) (proj1 (Kd i JM) J)
    (IH (S i) _ _ ltac:(clear - Ei;lia) (lin3xg2_orbit.size n K i J95) (fun v=>lin3xg2_orbit.link n K i v J95))).
Qed.
Lemma ends_at : ka<=16*Hf c+43 -> ka<=16*m+43 -> lin3xg2_call.endsCall n m ((d2,amK)::rowsC n d2 ds 0 (S c)) (Hf c) listed.
Proof.
 intros A B. pose proof (proj1 Ch) as L2. unfold lin3ex6u_y01h_rows.dt2 in L2.
 exact (lin3ya3_rows.ends_gen n m K7 B Lim Room d2 amK _ (Hf c) h2x u2 v2 _ (lin3xg2_orbit.below_two n) (lin3xg2_orbit.call_all n m K Lim) (lin3yb7_w_xy1_one.gate_rect d2 amK _ _ h2x q2 _ Two (half2 _ _) eq_refl)
  ltac:(clear - L2;lia) (proj1 K2)
  (rows_up (S c) 0 _ _ eq_refl (eq_sym (proj1 (lin3xg2_orbit.chain_two n K))) (lin3xg2_orbit.link_two n K)) (lin3ex6u_c_i37_inst.call_amount ka 80 80 0 m K7 (Lim (4*S (S m)+3) ltac:(clear;lia))) A).
Qed.
Theorem orbit_at : lin3xg2_call.midOrbitG n m 80 (lin3xg2_orbit.lcAll n M c) (lin3xg2_orbit.ltAll n M c) (lin3xg2_orbit.qsAll M c qf) (13*4^(M-c)-3) (Pnx (dP (ds c))) (childClock (ds c) (bT c)) listed.
Proof.
 pose proof cM as CM. unfold lin3xg2_call.midOrbitG. cbv zeta. replace (ka-6) with M by (clear - EM;lia). rewrite (lin3xg2_orbit.index_all n M m h2x q2 c Hf qf Ch Ti).
 assert (EL:S M=S c+(M-c)) by (clear - CM;lia).
 unfold lin3xg2_orbit.lcAll at 3 4 6 7. rewrite !cut_rows. fold (lin3xg2_orbit.lcAll n M c).
 split;[rewrite lin3i37_inst.moved_ten,EL;exact (cut_split n d2 ds (S c) 0 (M-c))|].
 split;[split;[unfold lin3xg2_orbit.lcAll;rewrite cut_bot,<-EL;reflexivity|exact (cut_aligned n d2 ds (S c) 0 (M-c))]|].
 split;[|split;[unfold lin3xg2_orbit.lcAll;rewrite cut_len,(lin3xg2_orbit.size n K c ltac:(clear - CM EM K;lia));exact (lin3i34_ten.dsc_size ka (S c))|]].
 { cbn [lin3i38_kept.topP]. change (rowsC n d2 ds 0 (S c)) with ((ds 0,bT 0)::rowsC n d2 ds 1 c).
   assert (G:forall a i P,lin3i38_kept.topP P ((ds i,bT i)::rowsC n d2 ds (S i) a)=Pnx (dP (ds (i+a)))).
   { induction a as [|a IH];intros i P;[rewrite Nat.add_0_r;reflexivity|]. replace (i+S a) with (S i+a) by (clear;lia). exact (IH (S i) (Pnx (dP (ds i)))). }
   exact (G c 0 _). }
 split;[unfold lin3xg2_orbit.lcAll,lin3xg2_orbit.ltAll;rewrite cut_len,ten_len;clear - CM;lia|].
 split;[pose proof (lin3xg2_orbit.index_all n M m h2x q2 c Hf qf Ch Ti) as X;pose proof (proj2 (proj2 Ti)) as Y;clear - X Y;lia|].
 split;[exact visits_all|].
 split;[unfold lin3xg2_orbit.ltAll,lin3xg2_orbit.qsAll;replace (M-c) with (S (M-S c)) by (clear - CM;lia);
   exact (ties_ok (M-S c) (S c) _ _ ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c) (lin3xg2_orbit.size n K c ltac:(clear - CM EM K;lia)) (fun v=>lin3xg2_orbit.link n K c v ltac:(clear - CM EM K;lia)))|].
 split;[exact Lim|]. split;[exact Room|].
 apply ends_at;[pose proof (proj2 (proj2 (proj2 Sz)) c (le_n _)) as A;clear - A;lia|pose proof (proj1 (proj2 (proj2 Sz))) as A;pose proof (proj1 Ch) as B;unfold lin3ex6u_y01h_rows.dt2,lin3e565_seed.thirdDate in B;clear - A B;lia].
Qed.
Variables CR QE : nat.
Local Notation rootG := (rowGrow (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE)).
Hypothesis Late : CR<S QE.
Hypothesis Gz : growthZ (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)).
Theorem rows_given : (forall f0,lin3xg2_free.lastG ff 0 (S M) (f2 f0)=lin3f27_link.F1) -> lin3ya7_rest.rowsGiven n m CR QE.
Proof.
 intro Fr. do 7 eexists. exists allAt. split;[exact orbit_at|]. split;[exact (lin3ya3_rows.shape_at n M m h2x q2 c Hf qf u2 v2 uu vv Ch Ti ff Kd)|].
 split;[unfold lin3ya3_rows.allAt;cbn [length];rewrite lin3ya3_rows.len_at;clear - EM;unfold level in EM;lia|].
 split;[replace (n-2) with M by (clear - EM;unfold level in EM;lia);exact (lin3ya3_rows.grow_at n M m h2x q2 c Hf qf u2 v2 uu vv K EM f2 ff K2 Kd CR QE Late Gz)|].
 intros f0 lo hi Lo Hi. pose proof (lin3ya8_z_xt0_tall.links_ok allAt (lin3ya3_rows.frontsAt M f2 ff f0) 10 _ (f0,3) lo hi (lin3ya3_rows.links_at n M m h2x q2 c Hf qf u2 v2 uu vv K EM f2 ff K2 Kd CR QE Late Gz f0) Lo Hi) as H.
 rewrite (lin3ya3_rows.last_at M f2 ff f0),(Fr f0) in H. exact H.
Qed.
Hypothesis Go : lin3yb1_again.keepRow d2 amK u2 m.
Hypothesis Ag : lin3yb1_rows2.againLink d2 amK u2 m v2 f2.
Hypothesis Go2 : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)).
Theorem rows_bumped : (forall f0,lin3xg2_free.lastG ff 0 (S M) (f2 f0)=lin3f27_link.F1) -> lin3yb1_rows2.rowsBumpedG n m CR QE.
Proof.
 intro Fr. do 7 eexists. exists (lin3i38_root.bump allAt). split;[exact orbit_at|].
 split;[exact (lin3yb1_rows2.visited_two n m h2x c Hf u2 v2 uu vv Go)|]. split;[exact (lin3yb1_rows2.shape_two n M m h2x q2 c Hf qf u2 v2 uu vv Ch Ti ff Kd)|].
 split;[unfold lin3ya3_rows.allAt;cbn [lin3i38_root.bump length];rewrite lin3ya3_rows.len_at;clear - EM;unfold level in EM;lia|].
 split;[replace (n-2) with M by (clear - EM;unfold level in EM;lia);exact (lin3yb1_rows2.grow_two n M m h2x q2 c Hf qf u2 v2 uu vv K EM f2 ff K2 Kd CR QE Late Go2)|].
 intros lo hi Lo Hi. pose proof (lin3ya8_z_xt0_tall.links_ok (lin3i38_root.bump allAt) (lin3ya3_rows.frontsAt M f2 ff lin3f27_link.FE) 10 _ (lin3f27_link.FE,3) lo hi (lin3yb1_rows2.links_two n M m h2x q2 c Hf qf u2 v2 uu vv K EM f2 ff K2 Kd Ag CR QE Late Gz Go2 lin3f27_link.FE ltac:(discriminate)) Lo Hi) as H.
 rewrite (lin3ya3_rows.last_at M f2 ff lin3f27_link.FE),(Fr lin3f27_link.FE) in H. exact H.
Qed.
End Rows.
