
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e267_class lin3e270_range lin3e27_geo lin3e288_reserve lin3e318_three lin3e34_tr lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e583_block lin3e584_row lin3e648_wide lin3e658_general lin3e695_drop lin3e695_line lin3e93_sweep lin3e9_inv lin3ex6_mid lin3ex6_open lin3ex6u_c_h50_bridge lin3ex6u_c_i37_inst lin3ex6u_c_w09_rect lin3ex6u_c_x03_v_i35_ten lin3ex6u_y01h_rows lin3f27_fold lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h51_adm lin3h53_stack lin3h78_wide lin3h85_turn lin3h87_two lin3i27_grow lin3i31_tower lin3i34_ten lin3i35_chain lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3w09_cut lin3w09_root lin3x17_row lin3x24_calls.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_inv lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h42_rect lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation d5 := (lin3e267_class.d5K (level 5) 0 0 0).
Local Notation e6 := (towerD (level 5) 3 0 0 0).
Local Notation e7 := (towerD (level 5) 4 0 0 0).
Local Notation P4 := (Pnx up9).
Local Notation P5 := (Pnx (Pnx up9)).
Local Notation P6 := (Pnx (Pnx (Pnx up9))).
Local Notation P7 := (Pnx (Pnx (Pnx (Pnx up9)))).
Local Notation e3 := (e4 (level 5) 0).
Local Notation lv := lin3e34_tr.lvOf.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation routePaid := lin3e583_block.routePaid.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation cutsV := lin3i36_visit.cutsV.
Local Notation towerV := lin3i36_visit.towerV.
Local Notation callV := lin3i36_line.callV.
Local Notation callG := lin3i36_line.callG.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation lam3 := lin3e39_inst.lam3.
Local Notation kap3K := lin3e39_inst.kap3K.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation compatible := lin3e579_class.compatible.
Local Notation rapid := lin3e318_three.rapid.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation profile := lin3e584_row.profile.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Unset Lia Cache.
Unset Nia Cache.
Local Notation ldat := lin3e41_tow.ldat.
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Definition rowTies (M c:nat) (Hf qf:nat->nat) : Prop :=
 (forall j,c<=j<M -> Hf j=dt Hf qf (S j)) /\ Hf M=10 /\ 13*4^(M-c)-3<Hf c.
Definition rowSizes (ka h2x q2 c:nat) (Hf qf:nat->nat) : Prop :=
 q2<=3 /\ (forall j,qf j<=3) /\ 8*ka+400<=h2x /\ (forall j,j<=c -> 8*ka+400<=Hf j).
Section Lists.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat) (Hf qf:nat->nat).
Local Notation bT := (lin3i27_grow.baseT n d2 dsc).
Fixpoint cutL (i a b:nat) : rowsT := match a with O => [] | S a' => (dsc i,bT i,13*4^(a'+b)-3)::cutL (S i) a' b end.
Fixpoint rowsC (i a:nat) : list (ldat*Z) := match a with O => [] | S a' => (dsc i,bT i)::rowsC (S i) a' end.
Fixpoint qsL (i a:nat) : list nat := match a with O => [] | S a' => qf i::qsL (S i) a' end.
Lemma cut_split a : forall i b, lin3i37_inst.rowsTen n d2 dsc i (a+b)=cutL i a b++lin3i37_inst.rowsTen n d2 dsc (i+a) b.
Proof.
 induction a as [|a IH];intros i b.
 - rewrite Nat.add_0_r. reflexivity.
 - cbn [Nat.add lin3i37_inst.rowsTen cutL app]. rewrite (IH (S i) b). replace (S i+a) with (i+S a) by (clear;lia). reflexivity.
Qed.
Lemma cut_len a : forall i b, length (cutL i a b)=a.
Proof. induction a as [|a IH];intros i b;[reflexivity|]. cbn [cutL length]. rewrite IH. reflexivity. Qed.
Lemma ten_len a : forall i, length (lin3i37_inst.rowsTen n d2 dsc i a)=a.
Proof. induction a as [|a IH];intros i;[reflexivity|]. cbn [lin3i37_inst.rowsTen length]. rewrite IH. reflexivity. Qed.
Lemma cut_rows a : forall i b, lin3i36_line.rowsOf (cutL i a b)=rowsC i a.
Proof. induction a as [|a IH];intros i b;[reflexivity|]. cbn [cutL lin3i36_line.rowsOf rowsC]. rewrite IH. reflexivity. Qed.
Lemma cut_bot a i b : lin3i36_line.botDate (cutL i a b) (13*4^b-3)=13*4^(a+b)-3.
Proof. destruct a as [|a];[reflexivity|]. cbn [cutL lin3i36_line.botDate]. exact (lin3i37_inst.third_ten (a+b)). Qed.
Lemma cut_aligned a : forall i b, lin3i36_line.aligned (cutL i a b) (13*4^b-3).
Proof. induction a as [|a IH];intros i b;[exact I|]. cbn [cutL lin3i36_line.aligned]. split;[exact (eq_sym (cut_bot a (S i) b))|exact (IH (S i) b)]. Qed.
End Lists.
Lemma speed_one i : 1<=lin3e579_speed.speed i.
Proof. unfold lin3e579_speed.speed. pose proof (Nat.pow_nonzero 2 i). lia. Qed.
Lemma age_all k0 d i h q : dh d<=4*k0+20 -> 8*k0+400<=h -> S (dh d)<=lin3e579_speed.speed i*((thirdDate h+q)-(thirdDate h+q)/2).
Proof.
 intros H Hh. pose proof (speed_one i) as S1. unfold thirdDate.
 pose proof (Nat.div_mod_eq (9+4*h+q) 2) as E. pose proof (Nat.mod_upper_bound (9+4*h+q) 2 ltac:(lia)) as F.
 revert S1 E F. generalize ((9+4*h+q)/2) ((9+4*h+q) mod 2) (lin3e579_speed.speed i). clear - H Hh. intros a b s S1 E F.
 apply (Nat.le_trans _ (1*(9+4*h+q-a)));[lia|]. apply Nat.mul_le_mono_r. exact S1.
Qed.
Section Orbit.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat).
Local Notation ka := (level n).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Local Notation ten := (lin3i37_inst.rowsTen n d2 ds).
Local Notation qsj := (qsL qf).
Definition cutRow (j:nat) : lin3f27_fold.rowD := (ds j,bT j,thirdDate (Hf j)+qf j,Mj j,cutFields (ds j) (bT j) (Hf j) (qf j)).
Fixpoint wordC (i a:nat) : list lin3f27_fold.rowD := match a with O => [] | S a' => cutRow i::wordC (S i) a' end.
Definition wsAll : list lin3f27_fold.rowD := (d2,amK,thirdDate h2x+q2,m,cutFields d2 amK h2x q2)::wordC 0 (S c).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Ch : lin3ex6u_y01h_rows.rowChain M m h2x q2 c Hf qf.
Hypothesis Nm : lin3ex6u_y01h_rows.rowNums ka M m h2x q2 c Hf qf.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Lemma k7 : 7<=ka<=ka. Proof. clear - K. lia. Qed.
Lemma cM : c<M. Proof. exact (proj2 (proj2 (proj2 (proj2 Ch)))). Qed.
Lemma quota j : qf j<=3. Proof. exact (proj1 (proj2 Sz) j). Qed.
Lemma row_profile k z : dscG k (S z)=profile k z.
Proof.
 destruct z as [|z];[|reflexivity]. rewrite lin3e584_row.profile_zero. reflexivity.
Qed.
Lemma facts_row j : j<=M -> dlam (ds j)=lamT (S (S j)) /\ rapid (ds j) /\ linedUp (ds j) /\ compatible (ds j) /\ dh (ds j)<=4*ka+20.
Proof.
 intro H. assert (K3:3<=ka) by (clear - K;lia). pose proof (proj1 k7) as K7.
 split;[exact (proj1 (lin3ex6u_y01h_rows.coords n j))|].
 destruct j as [|z].
 - split;[exact (lin3h78_wide.rapid_e4 ka 0 K3)|].
   split;[exact (lin3h85_turn.lined_e4 ka 0 K7)|].
   split;[exact (lin3h85_turn.compatible_e4 ka 0 K3)|]. change (dh (ds 0)) with (ka+9). clear - K. lia.
 - rewrite (row_profile ka z). assert (Zk:z<=ka) by (clear - H EM;lia).
   destruct (lin3e658_general.broad_profile ka z K7 Zk) as (_ & Ra & _).
   split;[exact Ra|]. split;[exact (lin3e695_line.profiles_lined ka z K7 Zk)|].
   split;[exact (proj2 (proj2 (lin3e648_wide.profiles ka z K7 Zk)))|].
   change (dh (profile ka z)) with (lin3e270_range.span ka (lin3e584_row.rowIndex z)).
   unfold lin3e270_range.span,lin3e584_row.rowIndex. clear - K Zk. lia.
Qed.
Lemma size j : j<=195+ka -> Pnx (dP (ds j))=dP (ds (S j)).
Proof. intro H. exact (eq_sym (proj1 (lin3ex6u_c_x03_v_i35_ten.dsc_chain ka j K H))). Qed.
Lemma link j i : j<=195+ka -> childClock (ds j) (bT j) i=rowIn (ds (S j)) (bT (S j)) i.
Proof. intro H. symmetry. exact (lin3i35_chain.clock_link (ds j) (ds (S j)) (bT j) i (lin3ex6u_c_x03_v_i35_ten.dsc_chain ka j K H)). Qed.
Lemma chain_two : lin3e41_tow.ChD d2 (ds 0).
Proof. exact (lin3e41_fin.ch34_K ka 80 80 0 (ka+9) (S (ka+9)) 0 ltac:(clear - K;lia)). Qed.
Lemma link_two i : childClock d2 amK i=rowIn (ds 0) (bT 0) i.
Proof. symmetry. exact (lin3i35_chain.clock_link d2 (ds 0) amK i chain_two). Qed.
Lemma compatible_two : compatible d2.
Proof.
 split;[exact (lin3e579_speed.scale_even 1)|].
 split;[change (dc d2) with (lin3e40_l3.c3h ka);change (dh d2) with (ka+7);unfold lin3e40_l3.c3h,lin3e39_inst.c3K;apply Z.mod_pos_bound;apply lin3e9_inv.mZ_pos|].
 unfold lin3e573_order.capital,lin3e27_geo.vL. change (dlam d2) with (lamT 1). change (dkap d2) with (kapT ka 1).
 change (dc d2) with (lin3e40_l3.c3h ka). change (dh d2) with (ka+7).
 rewrite Z.add_comm. exact (lin3e41_fin.hres3_T ka ltac:(clear - K;lia)).
Qed.
Lemma below_two : Pnx (upperP ka)=dP d2.
Proof. exact (eq_sym (lin3h87_two.e2_next ka)). Qed.
Lemma call_all v : v<m -> callG n v=rowIn d2 amK v.
Proof.
 intro H. assert (E:ka-4=n) by (unfold level;clear;lia).
 pose proof (lin3ex6u_c_i37_inst.call_input ka 80 80 0 v k7 (Lim (4*S (S v)+3) ltac:(clear - H;lia))) as X. rewrite E in X. exact X.
Qed.
Lemma rect j : j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) (5+2*Hf j).
Proof. exact (lin3ex6u_y01h_rows.rects n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm j). Qed.
Definition rect_u := lin3ex6u_y01h_rows.rect_twod n M m h2x q2 c Hf qf K Lim Ch Nm.
Definition tolls_u := lin3ex6u_y01h_rows.tolls n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm.
Definition toll_u := lin3ex6u_y01h_rows.toll_two n M m h2x q2 c Hf qf K Lim Nm.
Lemma base j : childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j) 0=bT j.
Proof. exact (eq_sym (lin3i27_grow.baseT_low n d2 ds j)). Qed.
Lemma late j : j<=c -> 8*ka+400<=Hf j /\ thirdDate (Hf j)+qf j<Mj j.
Proof.
 intro J. split;[pose proof (proj2 (proj2 (proj2 Sz)) j J) as H;clear - H;lia|].
 destruct j as [|i];[exact (proj1 (proj2 Ch))|]. exact (proj1 (proj2 (proj2 (proj2 Ch))) i J).
Qed.
Lemma cutsC a : forall i P g, i+a=S c -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) -> cutsL P g (rowsC n d2 ds i a) (Mj (S c)) (Mj i) (Mj i) (wordC i a).
Proof.
 pose proof cM as CM. induction a as [|a IH];intros i P g Ei EP Eg.
 - assert (i=S c) by (clear - Ei;lia). subst i. apply lin3w09_cut.cl_nil. apply le_n.
 - assert (J:i<=c) by (clear - Ei;lia). assert (JM:i<=M) by (clear - J CM;lia). assert (J95:i<=195+ka) by (clear - JM EM K;lia).
   destruct (late i J) as [Big Lt]. destruct (facts_row i JM) as (L & Ra & Li & Co & Dh).
   exact (lin3ex6u_c_w09_rect.ck_paidL P g (ds i) (bT i) _ _ _ _ (rowsC n d2 ds (S i) a) (Mj (S c)) (Hf i) (Mj i) (Mj i) (S (S i)) (qf i) (wordC (S i) a)
    (rect i JM) (base i) EP (fun v _=>Eg v) (IH (S i) _ _ ltac:(clear - Ei;lia) (size i J95) (fun v=>link i v J95)) (quota i) (le_n _) (le_n _)
    L Ra Li Co (age_all ka _ _ _ _ Dh Big) (tolls_u i J) Lt (le_n _)).
Qed.
Lemma two_late : 8*ka+400<=h2x /\ thirdDate h2x+q2<m.
Proof. split;[pose proof (proj1 (proj2 (proj2 Sz))) as H;clear - H;lia|exact (proj1 Ch)]. Qed.
Lemma two_size : dh d2<=4*ka+20. Proof. change (dh d2) with (ka+7). clear - K. lia. Qed.
Lemma two_rapid : rapid d2. Proof. exact (lin3e318_three.middle_rapid ka 80 80 0 ltac:(clear - K;lia)). Qed.
Lemma cuts_all : cutsL (Pnx (upperP ka)) (callG n) ((d2,amK)::rowsC n d2 ds 0 (S c)) (Hf c) m m wsAll.
Proof.
 destruct two_late as [Big Lt].
 exact (lin3ex6u_c_w09_rect.ck_paidL _ _ d2 amK _ _ _ _ (rowsC n d2 ds 0 (S c)) (Hf c) h2x m m 1 q2 (wordC 0 (S c))
  rect_u eq_refl below_two call_all (cutsC (S c) 0 _ _ eq_refl (eq_sym (proj1 chain_two)) link_two) (proj1 Sz) (le_n _) (le_n _)
  eq_refl two_rapid (lin3i37_inst.lined_d3 ka 80 80 0 (proj1 k7)) compatible_two
  (age_all ka d2 1 _ _ two_size Big) toll_u Lt (le_n _)).
Qed.
Lemma towerC a : forall i P g, i+S a=S c -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) ->
 towerV (rowsC n d2 ds i (S a)) P g (Mj i) (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Mj (S c)).
Proof.
 pose proof cM as CM. induction a as [|a IH];intros i P g Ei EP Eg.
 - assert (i=c) by (clear - Ei;lia). subst i. destruct (late c (le_n _)) as [Big Lt].
   apply (lin3ex6u_c_i37_inst.tv_rect' (ds c) (bT c) _ _ _ _ _ _ _ (Mj c) (Hf c) _ _ _ (rect c (Nat.lt_le_incl _ _ CM)) (base c) EP (fun v _=>Eg v));
   [clear - Lt;lia|clear;lia|clear;lia|]. apply lin3i36_visit.tv_nil. apply le_n.
 - assert (J:i<=c) by (clear - Ei;lia). assert (JM:i<=M) by (clear - J CM;lia). assert (J95:i<=195+ka) by (clear - JM EM K;lia). destruct (late i J) as [Big Lt].
   apply (lin3ex6u_c_i37_inst.tv_rect' (ds i) (bT i) _ _ _ _ _ _ _ (Mj i) (Hf i) _ _ _ (rect i JM) (base i) EP (fun v _=>Eg v));
   [clear - Lt;lia|clear;lia|clear;lia|].
   exact (IH (S i) _ _ ltac:(clear - Ei;lia) (size i J95) (fun v=>link i v J95)).
Qed.
Lemma tower_u : towerV ((d2,amK)::rowsC n d2 ds 0 (S c)) (Pnx (upperP ka)) (callG n) m (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Hf c).
Proof.
 destruct two_late as [Big Lt].
 apply (lin3ex6u_c_i37_inst.tv_rect' d2 amK _ _ _ _ _ _ _ m h2x _ _ _ rect_u eq_refl below_two call_all);
  [clear - Lt;lia|unfold lin3ex6u_y01h_rows.U2;clear;lia|unfold lin3ex6u_y01h_rows.K2;clear;lia|].
 exact (towerC c 0 _ _ eq_refl (eq_sym (proj1 chain_two)) link_two).
Qed.
Lemma visits_all FbN : visitsV (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Hf c) (stackV (callV n FbN) ((d2,amK)::rowsC n d2 ds 0 (S c))).
Proof.
 apply (lin3i36_visit.tower_visits _ _ _ _ _ _ _ _ tower_u).
 exact (lin3x24_calls.call_visitsV n (4*m+11) (proj1 k7) Lim Room FbN m (le_n _)).
Qed.
Lemma tie_at j : c<=j<M -> Hf j=dt Hf qf (S j). Proof. exact (proj1 Ti j). Qed.
Lemma tie_count a : forall i, i+a=M -> c<i -> 13*4^(S a)-3+lin3i37_bridge.tcnt (ten i (S a)) (qsj i (S a))=dt Hf qf i.
Proof.
 induction a as [|a IH];intros i Ei Ci.
 - assert (i=M) by (clear - Ei;lia). subst i. cbn [lin3i37_inst.rowsTen qsL lin3i37_bridge.tcnt tl hd]. unfold lin3ex6u_y01h_rows.dt,thirdDate. rewrite (proj1 (proj2 Ti)).
   change (13*4^1-3) with 49. clear. lia.
 - pose proof (IH (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)) as E. rewrite <-(tie_at i ltac:(clear - Ei Ci;lia)) in E.
   change (lin3i37_bridge.tcnt (ten i (S (S a))) (qsj i (S (S a)))) with (4*lin3i37_bridge.tcnt (ten (S i) (S a)) (qsj (S i) (S a))+qf i).
   unfold lin3ex6u_y01h_rows.dt,thirdDate. rewrite (Nat.pow_succ_r' 4 (S a)). pose proof (Nat.pow_nonzero 4 (S a) ltac:(discriminate)) as N. revert E N.
   generalize (lin3i37_bridge.tcnt (ten (S i) (S a)) (qsj (S i) (S a))) (4^S a) (Hf i) (qf i). clear. intros. lia.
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
   pose proof (rect M (le_n _)) as R. rewrite (proj1 (proj2 Ti)) in R. rewrite <-(base M).
   intros v Hv. change (13*4^0-3+0) with 10 in Hv. unfold thirdDate in Hv.
   apply (lin3ex6u_c_h50_bridge.rect_fund (ds M) _ _ _ _ R v);[clear - Hv;lia|].
   pose proof (quota M) as Q. assert (V:v<=51) by (clear - Hv Q;lia).
   apply (Nat.le_trans _ (51/2));[apply Nat.Div0.div_le_mono;exact V|]. apply Nat.leb_le. reflexivity.
 - rewrite <-(lin3i37_inst.third_ten (S a)).
   pose proof (tie_count a (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)) as E. rewrite <-(tie_at i ltac:(clear - Ei Ci;lia)) in E.
   assert (Ji:i<=M) by (clear - Ei;lia). assert (J95:i<=195+ka) by (clear - Ji EM K;lia).
   pose proof (rect i Ji) as R. rewrite <-E in R.
   exact (lin3ex6u_c_i37_inst.tie_step (ds i) (bT i) (13*4^(S a)-3) (lin3i37_bridge.tcnt (ten (S i) (S a)) (qsj (S i) (S a))) (qf i) (ten (S i) (S a)) (qsj (S i) (S a)) P g _ _ _ _ _
    R (base i) EP eq_refl Eg eq_refl (quota i) (le_n _) (le_n _)
    (IH (S i) _ _ ltac:(clear - Ei;lia) ltac:(clear - Ci;lia) (size i J95) (fun v=>link i v J95))).
Qed.
Definition ltAll : rowsT := ten (S c) (M-c).
Definition qsAll : list nat := qsj (S c) (M-c).
Definition lcAll : rowsT := cutL n d2 ds 0 (S c) (M-c).
Lemma index_all : 13*4^(M-c)-3+lin3i37_bridge.tcnt ltAll qsAll=Hf c.
Proof.
 pose proof cM as CM. unfold ltAll,qsAll. replace (M-c) with (S (M-S c)) by (clear - CM;lia).
 rewrite (tie_count (M-S c) (S c) ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c)). symmetry. exact (tie_at c (conj (le_n _) CM)).
Qed.
Theorem orbit_all : lin3ex6_mid.midOrbitR n m 80 lcAll ltAll qsAll (13*4^(M-c)-3) (Pnx (dP (ds c))) (childClock (ds c) (bT c)) wsAll.
Proof.
 split;[|unfold lin3ex6_mid.late;rewrite index_all;pose proof (proj2 (proj2 (proj2 Sz)) c (le_n _)) as A;pose proof two_late as B;unfold thirdDate in B;clear - A B;lia].
 pose proof cM as CM. unfold lin3w09_root.midOrbitR. cbv zeta. replace (ka-6) with M by (clear - EM;lia). rewrite index_all.
 assert (EL:S M=S c+(M-c)) by (clear - CM;lia).
 unfold lcAll at 3 4 6 7. rewrite !cut_rows. fold lcAll.
 split;[rewrite lin3i37_inst.moved_ten,EL;exact (cut_split n d2 ds (S c) 0 (M-c))|].
 split;[split;[unfold lcAll;rewrite cut_bot,<-EL;reflexivity|exact (cut_aligned n d2 ds (S c) 0 (M-c))]|].
 split;[|split;[unfold lcAll;rewrite cut_len,(size c ltac:(clear - CM EM K;lia));exact (lin3i34_ten.dsc_size ka (S c))|]].
 { cbn [lin3i38_kept.topP]. clear Nm Ti Sz. change (rowsC n d2 ds 0 (S c)) with ((ds 0,bT 0)::rowsC n d2 ds 1 c).
   assert (G:forall a i P,lin3i38_kept.topP P ((ds i,bT i)::rowsC n d2 ds (S i) a)=Pnx (dP (ds (i+a)))).
   { induction a as [|a IH];intros i P;[rewrite Nat.add_0_r;reflexivity|]. replace (i+S a) with (S i+a) by (clear;lia). exact (IH (S i) (Pnx (dP (ds i)))). }
   exact (G c 0 _). }
 split;[unfold lcAll,ltAll;rewrite cut_len,ten_len;clear - CM;lia|].
 split;[pose proof index_all as X;pose proof (proj2 (proj2 Ti)) as Y;clear - X Y;lia|].
 split;[exact visits_all|].
 split;[unfold ltAll,qsAll;replace (M-c) with (S (M-S c)) by (clear - CM;lia);
   exact (ties_ok (M-S c) (S c) _ _ ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c) (size c ltac:(clear - CM EM K;lia)) (fun v=>link c v ltac:(clear - CM EM K;lia)))|].
 split;[exact Lim|]. split;[exact Room|].
 exact cuts_all.
Qed.
End Orbit.
