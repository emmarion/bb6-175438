(* lin3yb7_w_xy1_crows (stage lin3xy1), written by work/lin3xy1/gen.py: the line rows with a kind per row, any of them may carry (rows_givenC, rows_bumpedC), from rectangles with marker bound (8+4h+q)/2. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3ya3_rows lin3yb1_rows2 lin3yb1_carry lin3yb1_again lin3xf3_ofree lin3xf3_root.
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
Local Notation bump := lin3i38_root.bump.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation carryEnd := lin3yb1_carry.carryEnd.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Notation rowEnd := lin3ya3_rows.rowEnd.
From L3 Require lin3yb1_crows lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit.
Local Notation linkC := lin3yb1_crows.linkC.
Local Notation endB := lin3yb1_crows.endB.
Local Notation liftB := lin3yb1_crows.liftB.
Local Notation headKeeps := lin3yb1_crows.headKeeps.
Section Rows.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat) (u2:nat) (v2:lin3e257_budget.fields) (uu:nat->nat) (vv:nat->lin3e257_budget.fields) (c2:bool) (cr:nat->bool).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Local Notation ten := (lin3i37_inst.rowsTen n d2 ds).
Local Notation qsj := (qsL qf).
Local Notation under := (lin3yb1_crows.under c2 cr).
Local Notation DD := (lin3yb1_crows.DD h2x Hf c2 cr).
Local Notation rowAt := (lin3yb1_crows.rowAt n h2x Hf uu vv c2 cr).
Local Notation wordAt := (lin3yb1_crows.wordAt n h2x Hf uu vv c2 cr).
Local Notation wordN := (lin3yb1_crows.wordN n h2x Hf uu vv c2 cr).
Local Notation listed := (lin3yb1_crows.listed n m h2x c Hf u2 v2 uu vv c2 cr).
Local Notation allAt := (lin3yb1_crows.allAt n M m h2x Hf u2 v2 uu vv c2 cr).
Local Notation allTo := (lin3yb1_crows.allTo n M h2x Hf u2 v2 uu vv c2 cr).
Local Notation rowKind := (lin3yb1_crows.rowKind n h2x c Hf qf uu vv c2 cr).
Local Notation twoKind := (lin3yb1_crows.twoKind n m h2x q2 u2 v2 c2).
Local Notation lift_word := (lin3yb1_crows.lift_word n h2x Hf uu vv c2 cr).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Hypothesis Rect : forall j,j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) ((8+4*Hf j+qf j)/2).
Hypothesis Two : lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (8+4*h2x+q2) ((8+4*h2x+q2)/2).
Variables (f2:lin3f27_link.front->lin3f27_link.front) (ff:nat->lin3f27_link.front->lin3f27_link.front).
Hypothesis Cc : forall j,c<=j -> cr j=false.
Hypothesis K2 : twoKind f2.
Hypothesis Kd : forall j,j<=M -> rowKind j (ff j).
Lemma cM : c<M. Proof. exact (proj2 (proj2 Ch)). Qed.
Lemma rows_up a : forall i P g, i+a=S c -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) -> lin3xg2_row.rowsPass P g (rowsC n d2 ds i a) (Mj (S c)) (Mj i) (Mj i) (wordN i a).
Proof.
 pose proof cM as CM. induction a as [|a IH];intros i P g Ei EP Eg.
 - assert (i=S c) by (clear - Ei;lia). subst i. apply lin3xg2_row.rows_nil.
 - assert (J:i<=c) by (clear - Ei;lia). assert (JM:i<=M) by (clear - J CM;lia). assert (J95:i<=195+ka) by (clear - JM EM K;lia).
   destruct (lin3xg2_orbit.late n M m h2x q2 c Hf qf Ch Sz i J) as [Big Lt].
   pose proof (proj1 (Kd i JM) J) as Kn.
   pose proof (IH (S i) _ _ ltac:(clear - Ei;lia) (lin3xg2_orbit.size n K i J95) (fun v=>lin3xg2_orbit.link n K i v J95)) as Up.
   pose proof (lin3yb7_w_xy1_one.gate_rect _ _ _ _ _ _ _ (Rect i JM) (lin3yb7_w_xy1_orbit.half2 _ _) (eq_sym (lin3i27_grow.baseT_low n d2 ds i))) as Gt.
   destruct (cr i) eqn:Cr.
   + assert (a<>0) by (intro;subst a;assert (c<=i) by (clear - Ei;lia);rewrite (Cc i) in Cr by assumption;discriminate Cr). destruct a as [|a];[congruence|].
     change (wordN i (S (S a))) with ((ds i,bT i,uu i,Mj i,vv i)::wordAt (S i) (S a)). rewrite <-(lift_word (S i) a). change (under (S i)) with (cr i).
     refine (lin3yb1_crows.rows_consC (cr i) P g (ds i) (bT i) (rowsC n d2 ds (S i) (S a)) (Mj (S c)) (Hf i) _ (Mj i) (Mj i) _ _ EP (fun v _=>Eg v) Gt (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Lt) (le_n _) Kn Cr _ Up).
     rewrite (lin3xg2_orbit.size n K i J95),(lin3xg2_orbit.link n K i _ J95). exact (lin3yb1_crows.head_keeps n M m h2x q2 c Hf qf uu vv c2 cr Ch ff Kd (S i) a ltac:(clear - Ei;lia) Cr).
   + change (wordN i (S a)) with ((ds i,bT i,uu i,Mj i,vv i)::wordAt (S i) a).
     assert (Ew:wordAt (S i) a=wordN (S i) a) by (destruct a as [|a];[reflexivity|];rewrite <-lift_word;change (under (S i)) with (cr i);rewrite Cr;reflexivity). rewrite Ew.
     exact (lin3xg2_row.rows_cons P g (ds i) (bT i) (rowsC n d2 ds (S i) a) (Mj (S c)) (Hf i) _ (Mj i) (Mj i) _ (wordN (S i) a) EP (fun v _=>Eg v) Gt (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Lt) (le_n _) Kn Up).
Qed.
Lemma ends_at : ka<=16*Hf c+43 -> ka<=16*m+43 -> lin3xg2_call.endsCall n m ((d2,amK)::rowsC n d2 ds 0 (S c)) (Hf c) listed.
Proof.
 intros A B. assert (K7:7<=ka) by (clear - K;lia). pose proof (proj1 Ch) as L2. unfold lin3ex6u_y01h_rows.dt2 in L2.
 unfold lin3yb1_crows.listed. rewrite <-(lift_word 0 c). change (under 0) with c2.
 refine (lin3yb1_crows.ends_genC n m K7 B Lim Room c2 d2 amK _ (Hf c) h2x u2 v2 _ (lin3xg2_orbit.below_two n) (lin3xg2_orbit.call_all n m K Lim) (lin3yb7_w_xy1_one.gate_rect d2 amK _ _ h2x q2 _ Two (lin3yb7_w_xy1_orbit.half2 _ _) eq_refl)
  ltac:(clear - L2;lia) (proj1 K2) _
  (rows_up (S c) 0 _ _ eq_refl (eq_sym (proj1 (lin3xg2_orbit.chain_two n K))) (lin3xg2_orbit.link_two n K)) (lin3ex6u_c_i37_inst.call_amount ka 80 80 0 m K7 (Lim (4*S (S m)+3) ltac:(clear;lia))) A).
 intro C. rewrite <-(proj1 (lin3xg2_orbit.chain_two n K)),(lin3xg2_orbit.link_two n K). exact (lin3yb1_crows.head_keeps n M m h2x q2 c Hf qf uu vv c2 cr Ch ff Kd 0 c (le_n _) C).
Qed.
Theorem orbit_at : lin3xg2_call.midOrbitG n m 80 (lin3xg2_orbit.lcAll n M c) (lin3xg2_orbit.ltAll n M c) (lin3xg2_orbit.qsAll M c qf) (13*4^(M-c)-3) (Pnx (dP (ds c))) (childClock (ds c) (bT c)) listed.
Proof.
 pose proof cM as CM. unfold lin3xg2_call.midOrbitG. cbv zeta. replace (ka-6) with M by (clear - EM;lia). rewrite (lin3xg2_orbit.index_all n M m h2x q2 c Hf qf Ch Ti).
 assert (EL:S M=S c+(M-c)) by (clear - CM;lia).
 unfold lin3xg2_orbit.lcAll at 3 4 6 7. rewrite !cut_rows. fold (lin3xg2_orbit.lcAll n M c).
 split;[rewrite lin3i37_inst.moved_ten,EL;exact (cut_split n d2 ds (S c) 0 (M-c))|].
 split;[split;[unfold lin3xg2_orbit.lcAll;rewrite cut_bot,<-EL;reflexivity|exact (cut_aligned n d2 ds (S c) 0 (M-c))]|].
 split;[|split;[unfold lin3xg2_orbit.lcAll;rewrite cut_len,(lin3xg2_orbit.size n K c ltac:(clear - CM EM K;lia));exact (lin3i34_ten.dsc_size ka (S c))|]].
 { cbn [lin3i38_kept.topP]. clear Ti Sz. change (rowsC n d2 ds 0 (S c)) with ((ds 0,bT 0)::rowsC n d2 ds 1 c).
   assert (G:forall a i P,lin3i38_kept.topP P ((ds i,bT i)::rowsC n d2 ds (S i) a)=Pnx (dP (ds (i+a)))).
   { induction a as [|a IH];intros i P;[rewrite Nat.add_0_r;reflexivity|]. replace (i+S a) with (S i+a) by (clear;lia). exact (IH (S i) (Pnx (dP (ds i)))). }
   exact (G c 0 _). }
 split;[unfold lin3xg2_orbit.lcAll,lin3xg2_orbit.ltAll;rewrite cut_len,ten_len;clear - CM;lia|].
 split;[pose proof (lin3xg2_orbit.index_all n M m h2x q2 c Hf qf Ch Ti) as X;pose proof (proj2 (proj2 Ti)) as Y;clear - X Y;lia|].
 split;[exact (lin3yb7_w_xy1_orbit.visits_all n M m h2x q2 c Hf qf K EM Lim Room Ch Rect Two)|].
 split;[unfold lin3xg2_orbit.ltAll,lin3xg2_orbit.qsAll;replace (M-c) with (S (M-S c)) by (clear - CM;lia);
   exact (lin3yb7_w_xy1_orbit.ties_ok n M q2 c Hf qf K EM Lf (lin3yb7_ready.slots_of _ _ _ _ _ _ Sz) Ti Rect (M-S c) (S c) _ _ ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c) (lin3xg2_orbit.size n K c ltac:(clear - CM EM K;lia)) (fun v=>lin3xg2_orbit.link n K c v ltac:(clear - CM EM K;lia)))|].
 split;[exact Lim|]. split;[exact Room|].
 apply ends_at;[pose proof (proj2 (proj2 (proj2 Sz)) c (le_n _)) as A;clear - A;lia|pose proof (proj1 (proj2 (proj2 Sz))) as A;pose proof (proj1 Ch) as B;unfold lin3ex6u_y01h_rows.dt2,lin3e565_seed.thirdDate in B;clear - A B;lia].
Qed.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis Gz : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>(Z.of_nat (Mj j)+1)%Z).
Hypothesis Fr : forall f0,lin3xg2_free.lastG ff 0 (S M) (f2 f0)=F1.
Local Notation frontsAt := (lin3yb1_crows.frontsAt M f2 ff).
(* MAIN 1: one kind per row, any of them carrying *)
Theorem rows_givenC : linkC false d2 amK u2 (S m) (S m) v2 f2 -> lin3ya7_rest.rowsGiven n m CR QE.
Proof.
 intro L2. destruct K2 as (_ & D & _). do 7 eexists. exists allAt. split;[exact orbit_at|]. split;[exact (lin3yb1_crows.shape_at n M m h2x q2 c Hf qf u2 v2 uu vv c2 cr Ch Ti ff Cc Kd)|].
 split;[exact (lin3yb1_crows.len_all n M h2x Hf u2 v2 uu vv c2 cr EM (S m))|].
 split;[replace (n-2) with M by (clear - EM;unfold level in EM;lia);exact (lin3yb1_crows.grow_at n M m h2x q2 c Hf qf u2 v2 uu vv c2 cr K EM f2 ff K2 Kd CR QE Late Gz (S m) ltac:(clear - D;lia))|].
 intros f0 lo hi Lo Hi. pose proof (lin3ya8_z_xt0_tall.links_ok allAt (frontsAt f0) 10 _ (f0,3) lo hi (lin3yb1_crows.links_at n M m h2x q2 c Hf qf u2 v2 uu vv c2 cr K EM f2 ff K2 Kd CR QE Late Gz false (S m) f0 ltac:(clear;lia) L2 ltac:(discriminate)) Lo Hi) as H. rewrite (lin3yb1_crows.last_at M f2 ff f0),(Fr f0) in H. exact H.
Qed.
(* MAIN 2: row two visited once more by the root as well *)
Theorem rows_bumpedC : keepRow d2 amK u2 m -> linkC true d2 amK u2 (S m) (S (S m)) v2 f2 -> lin3yb1_rows2.rowsBumpedG n m CR QE.
Proof.
 intros Go L2. destruct K2 as (_ & D & _). do 7 eexists. exists (allTo (S (S m))). split;[exact orbit_at|].
 split.
 { intro X. destruct Go as (A & B). pose proof (lin3yb1_again.visited_keep d2 amK u2 (S m) v2 (wordAt 0 (S c)) X (conj (Nat.lt_lt_succ_r _ _ A) B)) as H.
   rewrite <-(lin3xg2_orbit.below_two n) in H.
   assert (E1:forall v,rowIn (lin3e41_fin.d3K ka 0 0 0) amK v=rowIn d2 amK v) by (intro v;unfold lin3e570_row.rowIn;cbn [lin3e41_fin.d3K dlam dkap];reflexivity).
   rewrite E1. exact H. }
 split.
 { pose proof cM as CM. intros wz (E & _). rewrite E. unfold lin3xg2_orbit.ltAll,lin3xg2_orbit.qsAll,lin3yb1_crows.listed,lin3yb1_crows.allTo.
   replace (M-c) with (S (M-S c)) by (clear - CM;lia). rewrite (lin3yb1_crows.ties_at n M h2x c Hf qf uu vv c2 cr Ti ff Cc Kd (M-S c) (S c) ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c)).
   replace (S M) with (S c+S (M-S c)) by (clear - CM;lia). rewrite lin3yb1_crows.app_at. reflexivity. }
 split;[exact (lin3yb1_crows.len_all n M h2x Hf u2 v2 uu vv c2 cr EM (S (S m)))|].
 split;[replace (n-2) with M by (clear - EM;unfold level in EM;lia);exact (lin3yb1_crows.grow_at n M m h2x q2 c Hf qf u2 v2 uu vv c2 cr K EM f2 ff K2 Kd CR QE Late Gz (S (S m)) ltac:(clear - D;lia))|].
 intros lo hi Lo Hi. pose proof (lin3ya8_z_xt0_tall.links_ok (allTo (S (S m))) (frontsAt FE) 10 _ (FE,3) lo hi (lin3yb1_crows.links_at n M m h2x q2 c Hf qf u2 v2 uu vv c2 cr K EM f2 ff K2 Kd CR QE Late Gz true (S (S m)) FE ltac:(clear;lia) L2 ltac:(discriminate)) Lo Hi) as H.
 rewrite (lin3yb1_crows.last_at M f2 ff FE),(Fr FE) in H. exact H.
Qed.
End Rows.
