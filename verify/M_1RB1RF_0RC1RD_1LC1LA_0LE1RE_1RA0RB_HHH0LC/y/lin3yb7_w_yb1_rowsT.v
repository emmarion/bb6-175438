(* lin3yb7_w_yb1_rowsT (stage lin3yb1), written by work/lin3yb1/gen_rowsT.py from lin3yb7_w_xy2_rows (and three lemmas of lin3xy2_tape): THE LINE'S ROWS WITH A KIND PER ROW, THE ROW ABOVE A CARRYING ROW MAY BE TIED.
   One change: rowKind asks lin3yb7_w_yb1_tied.raiseM (one visit more takes the row's runs from deadline m to S m) where lin3yb7_w_xy2_rows asks keepM (which has the row's date before m).  lin3yb7_w_yb1_tied.keep_raise: keepM gives raiseM, so this file contains lin3yb7_w_xy2_rows.
   Cc stays: no row above the last listed row c carries.  rows_givenM, rows_bumpedM -> lin3xy2_step.rowsGivenM.  No level, no step bound. *)
From L3 Require lin3yb7_ready lin3x24_calls.
From L3 Require lin3ya3_rows lin3yb1_rows2 lin3yb1_carry lin3yb1_again lin3xf3_ofree lin3xf3_root.
From L3 Require lin3e227_relay lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e257_budget lin3e288_reserve lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e584_row lin3e636_ports lin3e659_bound lin3e664_prefix lin3e695_drop lin3e714_train lin3e716_iter lin3e716_rear lin3e729_slots lin3ex6_open lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h32_rows lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i38_root lin3i42_link lin3v20_mid lin3w03_size lin3w09_root lin3x03_calls lin3x03_root lin3x17_row lin3xg2_call lin3xg2_free lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xs6_z_xg2_free lin3xt3_lcut lin3ya7_rest lin3ya8_z_xt0_lkind lin3ya8_z_xt0_tall lin3w09_cut lin3h18_touch lin3h17_e512_turn lin3ex6u_c_i37_inst.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free.
From L3 Require lin3yb1_crows lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit.
From L3 Require lin3ya3_rows lin3yb1_rows2 lin3yb1_carry lin3yb1_again lin3xf3_ofree lin3xf3_root.
From L3 Require lin3e227_relay lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e257_budget lin3e288_reserve lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e584_row lin3e636_ports lin3e659_bound lin3e664_prefix lin3e695_drop lin3e714_train lin3e716_iter lin3e716_rear lin3e729_slots lin3ex6_open lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h32_rows lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i38_root lin3i42_link lin3v20_mid lin3w03_size lin3w09_root lin3x03_calls lin3x03_root lin3x17_row lin3xg2_call lin3xg2_free lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xs6_z_xg2_free lin3xt3_lcut lin3ya7_rest lin3ya8_z_xt0_lkind lin3ya8_z_xt0_tall lin3w09_cut lin3h18_touch lin3h17_e512_turn lin3ex6u_c_i37_inst.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free.
From L3 Require lin3yb1_crows lin3ya8_z_xv4_link lin3xs6_z_xb7_link lin3i49_form lin3i03_meter lin3xy2_low lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit.
From L3 Require Import lin3b2_rle lin3xy2_tape lin3xy2_mid lin3xy2_step.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3f27_fold lin3f27_link lin3i38_root lin3xg2_row lin3yb1_crows lin3yb1_carry lin3yb1_again lin3ya3_rows lin3w09_cut lin3e766_roll lin3e570_row lin3e732_parent lin3e323_base lin3e20_zone lin3e672_lean lin3v09_root lin3i49_form lin3e729_caller lin3e729_slots lin3e570_ready lin3e570_chain lin3e666_tail lin3e674_clock.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e565_seed lin3e570_row lin3e659_bound lin3e664_solid lin3e664_prefix lin3e695_drop lin3e716_iter lin3e716_turn lin3e716_rear lin3e318_three lin3i36_visit lin3i38_kept.
From L3 Require Import lin3b2_rle lin3e34_tr lin3e551_read lin3e594_prefix lin3e570_quiet lin3e695_turn lin3e695_edge lin3e664_head.
From L3 Require lin3yb7_w_xy2_rows lin3yb7_w_yb1_tied.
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
Local Notation rowD := lin3f27_fold.rowD.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation rowFund := lin3e570_row.rowFund.
Local Notation tapeMap := (list run -> list run).
Local Notation raiseM := lin3yb7_w_yb1_tied.raiseM.
Local Notation linkM := lin3yb7_w_xy2_rows.linkM.
Definition headRaise (P:nat) (x:Z) (h1:nat) (L:list item) : Prop := exists d' r' u' v' o' L0,L=((d',r',u',h1,v'),o')::L0 /\ dP d'=P /\ rowIn d' r' h1=x /\ raiseM d' r' u' h1 v' o'.
Lemma end_anyT b d r h1 u m v o L : endBM b d r h1 u m v o -> (b=true -> headRaise (Pnx (dP d)) (childClock d r h1) h1 L) ->
 forall A R t c X,visitsV (dP d) (rowIn d r) m A -> overV A d r R h1 t c -> runsZ (Pnx (dP d)) t R=mRuns L X ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post (rearAfter d r (fromM u o) (u/2) (m-fromM u o) (slotM d v o (mRuns (liftM b L) X))) /\ keepM d r u m o.
Proof.
 intros E H A R t c X V O Ew. destruct b;cbn [endBM liftM] in *.
 - destruct E as (E & ->). destruct (H eq_refl) as (d' & r' & u' & v' & o' & L0 & -> & EP & Ex & Kp). cbn [mRuns itemRuns mBump] in Ew |- *.
   destruct (Kp (mRuns L0 X)) as (w & T' & Wk & Eb). rewrite EP,Ex,<-Ew in Wk. rewrite EP in Eb.
   destruct (E A R t c w T' V O Wk) as (T & post & dst & Run & End & Kd & (Hu & Vi & Ra & Li) & Next). rewrite Eb in Kd. exists T,post,dst.
   split;[exact Run|]. split;[exact End|]. split;[exact Kd|]. exact (conj Hu (conj Vi (conj Ra (conj Li Next)))).
 - destruct (E A R t c V O) as (T & post & dst & Run & End & Kd & F). rewrite Ew in Kd. exists T,post,dst. exact (conj Run (conj End (conj Kd F))).
Qed.
Theorem rows_consT P g d r l h h1 u m mA v L :
 P=dP d -> (forall x,x<mA -> g x=rowIn d r x) -> lin3xg2_row.rowGate d r h1 -> thirdDate h1<=m -> m<=mA ->
 lin3yb1_carry.carryEnd d r h1 u m v -> headRaise (Pnx (dP d)) (childClock d r h1) h1 L ->
 rowsPassM (Pnx (dP d)) (childClock d r) l h h1 h1 L -> rowsPassM P g ((d,r)::l) h m mA (((d,r,u,m,v),None)::mBump L).
Proof.
 intros -> Eg [Rg Pay] Hu Hm RP Hk Up A R t c V S0. cbn [stackV] in S0. pose proof (visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg (Nat.le_trans _ _ _ Hu Hm) Pay V1) as V2.
 destruct (Up _ _ _ _ V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (end_anyT true d r h1 u m v None L (conj RP eq_refl) (fun _=>Hk) A T1 post1 c1 _ (visits_less _ _ _ _ _ Hm V1) O1 W1) as (T & post & dst & Run2 & End & Kp & (Lt & _)).
 exists T,post,dst. split;[exact (evstep_trans _ _ _ _ Run1 (progress_evstep _ _ _ Run2))|]. split;[exact End|].
 cbn [mRuns itemRuns topP]. exact (kept_runM d r u m v None T post _ Lt Kp).
Qed.
Theorem ends_genM n m (K:7<=level n) (HD:level n<=16*m+43) (Lim:forall Q, Q<=4*m+11 -> @rootLimit true (level n) Q) (Room:forall Q, Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) b d2 r2 l h h1 u fv o ws :
 Pnx (upperP (level n))=dP d2 -> (forall v,v<m -> callG n v=rowIn d2 r2 v) -> lin3xg2_row.rowGate d2 r2 h1 -> thirdDate h1<=m -> endBM b d2 r2 h1 u m fv o -> (b=true -> headRaise (Pnx (dP d2)) (childClock d2 r2 h1) h1 ws) ->
 rowsPassM (Pnx (dP d2)) (childClock d2 r2) l h h1 h1 ws ->
 lin3h18_touch.callAmount (level n) (2*m+4) (@lin3h17_e512_turn.refund true (level n) (2*m+4-2))=rowIn d2 r2 m ->
 lin3xy2_mid.endsCallM n m ((d2,r2)::l) h (mRuns (mBump (((d2,r2,u,m,fv),o)::liftM b ws))).
Proof.
 intros HP Eg (Rg & Pay) H1 E2 Hk Up EA FbN R t c S1.
 pose proof (lin3x24_calls.call_visitsV n (4*m+11) K Lim Room FbN m (le_n _)) as V.
 rewrite HP in V. pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1. pose proof (lin3w09_cut.over_visitsL _ d2 r2 m h1 Rg H1 Pay V1) as V2.
 cbn [lin3i36_visit.stackV] in S1. destruct (Up _ _ _ _ V2 S1) as (T0 & post0 & c0' & Run0 & O1 & W1).
 destruct (end_anyT b d2 r2 h1 u m fv o ws E2 Hk _ _ _ _ _ V1 O1 W1) as (T & post & c1 & Run1 & St & Kp & (Hu & Vi & Ra & Li & Next)).
 symmetry in HP. pose proof (lin3i38_kept.keep_last d2 r2 (fromM u o) _ m Hu Next) as CK.
 destruct (lin3x03_root.last_callC n m 0 HD K (lin3xg2_call.lim0 n m Lim) (lin3xg2_call.room0 n m Room) d2 r2 FbN T post c1 _ _ HP Vi Ra Li CK EA St Kp) as (T1 & post1 & c2 & Run2 & Fr & Y & Kp2).
 rewrite (lin3i38_kept.rear_last d2 r2 (fromM u o) _ m _ Hu) in Kp2.

 pose proof (kept_runM d2 r2 u (S m) fv o T1 post1 _ ltac:(clear - Hu;lia) ltac:(replace (S m-1) with m by (clear;lia);exact Kp2)) as W2. rewrite HP in W2.
 exists c2. split;[exact (evstep_progress_trans _ _ _ _ Run0 (progress_trans _ _ _ _ Run1 Run2))|].
 exists T1,post1. split;[exact Fr|]. split;[exact Y|].
 cbn [lin3f27_fold.rowsRuns mBump mRuns itemRuns lin3i38_kept.topP]. rewrite HP. exact W2.
Qed.
Section Rows.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat) (u2:nat) (v2:lin3e257_budget.fields) (uu:nat->nat) (vv:nat->lin3e257_budget.fields) (c2:bool) (cr:nat->bool) (o2:option (list run->list run)) (oo:nat->option (list run->list run)).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Local Notation ten := (lin3i37_inst.rowsTen n d2 ds).
Local Notation qsj := (qsL qf).
Definition under (j:nat) : bool := match j with O => c2 | S i => cr i end.
Definition DD (j:nat) : nat := if under j then S (Mj j) else Mj j.
Definition rowAt (j:nat) : item := ((ds j,bT j,uu j,DD j,vv j),oo j).
Fixpoint wordAt (i a:nat) : list item := match a with O => [] | S a' => rowAt i::wordAt (S i) a' end.
Definition wordN (i a:nat) : list item := match a with O => [] | S a' => ((ds i,bT i,uu i,Mj i,vv i),oo i)::wordAt (S i) a' end.
Definition listed : list item := ((d2,amK,u2,m,v2),o2)::wordAt 0 (S c).
Definition ghost (L:list item) : list lin3f27_fold.rowD := map fst L.
Lemma lift_word i a : liftM (under i) (wordN i (S a))=wordAt i (S a).
Proof. cbn [wordN wordAt]. unfold liftM,rowAt,DD. destruct (under i);reflexivity. Qed.
Definition rowKind (j:nat) (f:lin3f27_link.front->lin3f27_link.front) : Prop :=
 (j<=c -> if cr j then carryEnd (ds j) (bT j) (Hf j) (uu j) (Mj j) (vv j) /\ oo j=None else passM (ds j) (bT j) (Hf j) (uu j) (Mj j) (vv j) (oo j)) /\
 linkM (under j) (ds j) (bT j) (uu j) (Mj j) (DD j) (vv j) (oo j) f /\ dt Hf qf j<=uu j<=Mj j /\
 (c<j -> (uu j=dt Hf qf j /\ vv j=cutFields (ds j) (bT j) (Hf j) (qf j)) /\ oo j=None) /\
 (under j=true -> raiseM (ds j) (bT j) (uu j) (Mj j) (vv j) (oo j)) /\ (cr j=true -> forall fr,f fr<>FV).
Definition twoKind (f:lin3f27_link.front->lin3f27_link.front) : Prop :=
 endBM c2 d2 amK h2x u2 m v2 o2 /\ dt2 h2x q2<=u2<m /\ (c2=true -> forall fr,f fr<>FV).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Hypothesis Sl : lin3yb7_ready.rowSlots q2 qf.
Hypothesis Lmz : ka<=16*m+43.
Hypothesis Ti : rowTies M c Hf qf.
Hypothesis Rect : forall j,j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) ((8+4*Hf j+qf j)/2).
Hypothesis Two : lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (8+4*h2x+q2) ((8+4*h2x+q2)/2).
Variables (f2:lin3f27_link.front->lin3f27_link.front) (ff:nat->lin3f27_link.front->lin3f27_link.front).
Hypothesis Cc : forall j,c<=j -> cr j=false.
Hypothesis K2 : twoKind f2.
Hypothesis Kd : forall j,j<=M -> rowKind j (ff j).
Lemma cM : c<M. Proof. exact (proj2 (proj2 Ch)). Qed.
Lemma head_keeps i a : i+S a<=S c -> under i=true -> headRaise (dP (ds i)) (rowIn (ds i) (bT i) (Mj i)) (Mj i) (wordN i (S a)).
Proof.
 intros Ei U. pose proof cM as CM. do 6 eexists. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. exact (proj1 (proj2 (proj2 (proj2 (proj2 (Kd i ltac:(clear - Ei CM;lia)))))) U).
Qed.
Lemma rows_up a : forall i P g, i+a=S c -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) -> rowsPassM P g (rowsC n d2 ds i a) (Mj (S c)) (Mj i) (Mj i) (wordN i a).
Proof.
 pose proof cM as CM. induction a as [|a IH];intros i P g Ei EP Eg.
 - assert (i=S c) by (clear - Ei;lia). subst i. apply rows_nilM.
 - assert (J:i<=c) by (clear - Ei;lia). assert (JM:i<=M) by (clear - J CM;lia). assert (J95:i<=195+ka) by (clear - JM EM K;lia).
   assert (Lt:thirdDate (Hf i)+qf i<=Mj i) by exact (proj1 (proj2 Ch) i (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ J cM))).
   pose proof (proj1 (Kd i JM) J) as Kn.
   pose proof (IH (S i) _ _ ltac:(clear - Ei;lia) (lin3xg2_orbit.size n K i J95) (fun v=>lin3xg2_orbit.link n K i v J95)) as Up.
   pose proof (lin3yb7_w_xy1_one.gate_rect _ _ _ _ _ _ _ (Rect i JM) (lin3yb7_w_xy1_orbit.half2 _ _) (eq_sym (lin3i27_grow.baseT_low n d2 ds i))) as Gt.
   destruct (cr i) eqn:Cr.
   + assert (a<>0) by (intro;subst a;assert (c<=i) by (clear - Ei;lia);rewrite (Cc i) in Cr by assumption;discriminate Cr). destruct a as [|a];[congruence|].
     change (wordN i (S (S a))) with (((ds i,bT i,uu i,Mj i,vv i),oo i)::wordAt (S i) (S a)). rewrite <-(lift_word (S i) a). change (under (S i)) with (cr i).
     destruct Kn as (Kn & ->). unfold liftM at 1. rewrite Cr. refine (rows_consT P g (ds i) (bT i) (rowsC n d2 ds (S i) (S a)) (Mj (S c)) (Hf i) _ (Mj i) (Mj i) _ _ EP (fun v _=>Eg v) Gt (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Lt) (le_n _) Kn _ Up).
     rewrite (lin3xg2_orbit.size n K i J95),(lin3xg2_orbit.link n K i _ J95). exact (head_keeps (S i) a ltac:(clear - Ei;lia) Cr).
   + change (wordN i (S a)) with (((ds i,bT i,uu i,Mj i,vv i),oo i)::wordAt (S i) a).
     assert (Ew:wordAt (S i) a=wordN (S i) a) by (destruct a as [|a];[reflexivity|];rewrite <-lift_word;change (under (S i)) with (cr i);rewrite Cr;reflexivity). rewrite Ew.
     exact (rows_consM P g (ds i) (bT i) (rowsC n d2 ds (S i) a) (Mj (S c)) (Hf i) _ (Mj i) (Mj i) _ _ (wordN (S i) a) EP (fun v _=>Eg v) Gt (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Lt) (le_n _) Kn Up).
Qed.
Lemma ends_at : lin3xy2_mid.endsCallM n m ((d2,amK)::rowsC n d2 ds 0 (S c)) (Hf c) (mRuns (mBump listed)).
Proof.
 assert (K7:7<=ka) by (clear - K;lia). pose proof (proj1 Ch) as L2. unfold lin3ex6u_y01h_rows.dt2 in L2.
 unfold listed. rewrite <-(lift_word 0 c). change (under 0) with c2.
 refine (ends_genM n m K7 Lmz Lim Room c2 d2 amK _ (Hf c) h2x u2 v2 o2 _ (lin3xg2_orbit.below_two n) (lin3xg2_orbit.call_all n m K Lim) (lin3yb7_w_xy1_one.gate_rect d2 amK _ _ h2x q2 _ Two (lin3yb7_w_xy1_orbit.half2 _ _) eq_refl)
  ltac:(clear - L2;lia) (proj1 K2) _
  (rows_up (S c) 0 _ _ eq_refl (eq_sym (proj1 (lin3xg2_orbit.chain_two n K))) (lin3xg2_orbit.link_two n K)) (lin3ex6u_c_i37_inst.call_amount ka 80 80 0 m K7 (Lim (4*S (S m)+3) ltac:(clear;lia)))).
 intro C. rewrite <-(proj1 (lin3xg2_orbit.chain_two n K)),(lin3xg2_orbit.link_two n K). exact (head_keeps 0 c (le_n _) C).
Qed.
Theorem orbit_at : lin3xy2_mid.midOrbitM n m 80 (lin3xg2_orbit.lcAll n M c) (lin3xg2_orbit.ltAll n M c) (lin3xg2_orbit.qsAll M c qf) (13*4^(M-c)-3) (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (mRuns (mBump listed)).
Proof.
 pose proof cM as CM. unfold lin3xy2_mid.midOrbitM. cbv zeta. replace (ka-6) with M by (clear - EM;lia). rewrite (lin3xg2_orbit.index_all n M m h2x q2 c Hf qf Ch Ti).
 assert (EL:S M=S c+(M-c)) by (clear - CM;lia).
 unfold lin3xg2_orbit.lcAll at 3 4 6 7. rewrite !cut_rows. fold (lin3xg2_orbit.lcAll n M c).
 split;[rewrite lin3i37_inst.moved_ten,EL;exact (cut_split n d2 ds (S c) 0 (M-c))|].
 split;[split;[unfold lin3xg2_orbit.lcAll;rewrite cut_bot,<-EL;reflexivity|exact (cut_aligned n d2 ds (S c) 0 (M-c))]|].
 split;[|split;[unfold lin3xg2_orbit.lcAll;rewrite cut_len,(lin3xg2_orbit.size n K c ltac:(clear - CM EM K;lia));exact (lin3i34_ten.dsc_size ka (S c))|]].
 { cbn [lin3i38_kept.topP]. clear Ti Sl. change (rowsC n d2 ds 0 (S c)) with ((ds 0,bT 0)::rowsC n d2 ds 1 c).
   assert (G:forall a i P,lin3i38_kept.topP P ((ds i,bT i)::rowsC n d2 ds (S i) a)=Pnx (dP (ds (i+a)))).
   { induction a as [|a IH];intros i P;[rewrite Nat.add_0_r;reflexivity|]. replace (i+S a) with (S i+a) by (clear;lia). exact (IH (S i) (Pnx (dP (ds i)))). }
   exact (G c 0 _). }
 split;[unfold lin3xg2_orbit.lcAll,lin3xg2_orbit.ltAll;rewrite cut_len,ten_len;clear - CM;lia|].
 split;[pose proof (lin3xg2_orbit.index_all n M m h2x q2 c Hf qf Ch Ti) as X;pose proof (proj2 (proj2 Ti)) as Y;clear - X Y;lia|].
 split;[exact (lin3yb7_w_xy1_orbit.visits_all n M m h2x q2 c Hf qf K EM Lim Room Ch Rect Two)|].
 split;[unfold lin3xg2_orbit.ltAll,lin3xg2_orbit.qsAll;replace (M-c) with (S (M-S c)) by (clear - CM;lia);
   exact (lin3yb7_w_xy1_orbit.ties_ok n M q2 c Hf qf K EM Lf Sl Ti Rect (M-S c) (S c) _ _ ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c) (lin3xg2_orbit.size n K c ltac:(clear - CM EM K;lia)) (fun v=>lin3xg2_orbit.link n K c v ltac:(clear - CM EM K;lia)))|].
 split;[exact Lim|]. split;[exact Room|].
 exact ends_at.
Qed.
Lemma len_at a : forall i, length (wordAt i a)=a.
Proof. induction a as [|a IH];intro i;[reflexivity|]. cbn [wordAt length]. rewrite IH. reflexivity. Qed.
Lemma app_at a : forall i b, wordAt i (a+b)=wordAt i a++wordAt (i+a) b.
Proof.
 induction a as [|a IH];intros i b;[rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add wordAt app]. rewrite (IH (S i) b). replace (S i+a) with (i+S a) by (clear;lia). reflexivity.
Qed.
Lemma tie_at i : c<i<=M -> rowAt i=((ds i,bT i,thirdDate (Hf i)+qf i,thirdDate (Hf i)+qf i,cutFields (ds i) (bT i) (Hf i) (qf i)),None).
Proof.
 intro H. destruct (Kd i (proj2 H)) as (_ & _ & _ & T & _). destruct (T (proj1 H)) as ((Eu & Ev) & Eo). unfold rowAt,DD. rewrite Eu,Ev,Eo.
 destruct i as [|i];[exfalso;clear - H;lia|]. cbn [under lin3ex6u_y01h_rows.Mf]. rewrite (Cc i ltac:(clear - H;lia)),(proj1 Ti i ltac:(clear - H;lia)). reflexivity.
Qed.
Lemma ties_at a : forall i, i+a=M -> c<i -> plain (lin3v20_mid.tieC (ten i (S a)) (qsj i (S a)))=wordAt i (S a).
Proof.
 induction a as [|a IH];intros i Ei Ci.
 - assert (i=M) by (clear - Ei;lia). subst i. cbn [lin3i37_inst.rowsTen qsL wordAt].
   assert (E0:13*4^0-3+0=Hf M) by (rewrite (proj1 (proj2 Ti));reflexivity).
   rewrite (lin3xg2_free.tieC_step _ _ _ [] _ [] 0 (Hf M) eq_refl E0). unfold plain. cbn [map lin3v20_mid.tieC]. rewrite (tie_at M (conj Ci (le_n _))). reflexivity.
 - pose proof (lin3xg2_orbit.tie_count n M c Hf qf Ti a (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)) as E. rewrite <-(proj1 Ti i ltac:(clear - Ei Ci;lia)) in E.
   change (ten i (S (S a))) with ((ds i,bT i,13*4^(S a)-3)::ten (S i) (S a)). change (qsj i (S (S a))) with (qf i::qsj (S i) (S a)).
   pose proof (IH (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)) as E'. rewrite (lin3xg2_free.tieC_step _ _ _ _ _ _ _ (Hf i) eq_refl E). unfold plain in E' |- *. cbn [map]. rewrite E'.
   change (wordAt i (S (S a))) with (rowAt i::wordAt (S i) (S a)). rewrite (tie_at i ltac:(clear - Ei Ci;lia)). reflexivity.
Qed.
Lemma grow_later d r u v mm : u<=v<=mm -> (Z.of_nat (rowGrow d r v mm)<=growB (Z.of_nat u) (Z.of_nat mm) (Z.of_nat (dP d)))%Z.
Proof.
 intros (A & B). refine (Z.le_trans _ _ _ (lin3xs6_z_xg2_free.grow_one d r v mm B) _). unfold growB.
 pose proof (Z.mul_le_mono_nonneg_r (Z.of_nat mm-Z.of_nat v) (Z.of_nat mm-Z.of_nat u) (Z.of_nat (dP d)+3) ltac:(clear;lia) ltac:(clear - A;lia)) as X. clear - X A. lia.
Qed.
Local Notation Mz j := (Z.of_nat (Mj j)+1)%Z.
Lemma dead_two j : DD j<=S (Mj j). Proof. unfold DD. destruct (under j);lia. Qed.
Lemma grow_dead d r u v mm m1 : u<=v<=mm -> mm<=m1 -> (Z.of_nat (rowGrow d r v mm)<=growB (Z.of_nat u) (Z.of_nat m1) (Z.of_nat (dP d)))%Z.
Proof.
 intros A B. refine (Z.le_trans _ _ _ (grow_later d r u v mm A) _). unfold growB.
 pose proof (Z.mul_le_mono_nonneg_r (Z.of_nat mm-Z.of_nat u) (Z.of_nat m1-Z.of_nat u) (Z.of_nat (dP d)+3) ltac:(clear;lia) ltac:(clear - B;lia)) as X. clear - X B. lia.
Qed.
Lemma grow_one i mm : i<=M -> uu i<=mm<=S (Mj i) -> (Z.of_nat (rowGrow (ds i) (bT i) (uu i) mm)<=growB (Z.of_nat (dt Hf qf i)) (Mz i) (sizeZ (Z.of_nat (P0K ka)) (S i)))%Z.
Proof.
 intros I H. rewrite <-(lin3xs6_z_xg2_free.size_row n M K EM i ltac:(clear - I EM K;lia)). replace (Mz i) with (Z.of_nat (S (Mj i))) by (clear;lia).
 exact (grow_dead _ _ _ _ _ _ (conj (proj1 (proj1 (proj2 (proj2 (Kd i I))))) (proj1 H)) (proj2 H)).
Qed.
Lemma grow_words a : forall i, i+a<=S M ->
 (Z.of_nat (rowsGrow (ghost (wordAt i a)))<=growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) i a)%Z.
Proof.
 induction a as [|a IH];intros i Ei;[apply Z.le_refl|].
 cbn [wordAt growS ghost map]. unfold rowAt at 1. cbn [fst]. fold (ghost (wordAt (S i) a)). rewrite lin3xs6_z_xg2_free.grow_cons,Nat2Z.inj_add.
 apply Z.add_le_mono;[|exact (IH (S i) ltac:(clear - Ei;lia))]. apply grow_one;[clear - Ei;lia|]. pose proof (proj2 (proj1 (proj2 (proj2 (Kd i ltac:(clear - Ei;lia)))))) as D.
 split;[|exact (dead_two i)]. unfold DD. destruct (under i);clear - D;lia.
Qed.
Lemma growB_pos u v P : (0<=u<=v -> 0<=P -> 0<=growB u v P)%Z.
Proof. intros H P0. unfold growB. pose proof (Z.mul_nonneg_nonneg (v-u) (P+3) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma sizeZ_pos X i : (0<=X -> 0<=sizeZ X i)%Z.
Proof. intro H. induction i as [|i IH];cbn [sizeZ];lia. Qed.
Lemma grow_in a : forall i j, i<=j<i+a -> i+a<=S M ->
 (growB (Z.of_nat (dt Hf qf j)) (Mz j) (sizeZ (Z.of_nat (P0K ka)) (S j))<=growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) i a)%Z.
Proof.
 assert (Ps:forall j,j<=M -> (0<=growB (Z.of_nat (dt Hf qf j)) (Mz j) (sizeZ (Z.of_nat (P0K ka)) (S j)))%Z).
 { intros j J. apply growB_pos;[|apply sizeZ_pos;lia]. pose proof (proj1 (proj2 (proj2 (Kd j J)))) as D. clear - D. lia. }
 assert (Pt:forall a i,i+a<=S M -> (0<=growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) i a)%Z).
 { intro b. induction b as [|b IH];intros i I;[apply Z.le_refl|cbn [growS]]. pose proof (Ps i ltac:(clear - I;lia)). specialize (IH (S i) ltac:(clear - I;lia)). lia. }
 induction a as [|a IH];intros i j H I;[exfalso;clear - H;lia|]. cbn [growS]. destruct (Nat.eq_dec i j) as [->|N].
 - specialize (Pt a (S j) ltac:(clear - I;lia)). lia.
 - specialize (IH (S i) j ltac:(clear - H N;lia) ltac:(clear - I;lia)). pose proof (Ps i ltac:(clear - I;lia)). lia.
Qed.
Local Notation T := (dP (lin3e584_row.profile (level n) M)).
Variables CR QE : nat.
Local Notation rootG := (rowGrow (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE)).
Hypothesis Late : CR<S QE.
Hypothesis Gz : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j).
Definition allTo (m1:nat) : list item := ((d2,amK,u2,m1,v2),o2)::wordAt 0 (S M).
Lemma grow_two m1 : u2<=m1<=S (S m) -> (Z.of_nat (rowGrow d2 amK u2 m1)<=growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0))%Z.
Proof.
 intros (H1 & H2). destruct K2 as (_ & (D1 & D2) & _). pose proof (grow_dead d2 amK (dt2 h2x q2) u2 m1 (S (S m)) (conj D1 H1) H2) as B. rewrite (lin3xs6_z_xg2_free.size_two n M K EM) in B.
 replace (Z.of_nat m+2)%Z with (Z.of_nat (S (S m))) by (clear;lia). exact B.
Qed.
Theorem grow_at m1 : u2<=m1<=S (S m) -> rowsGrow (ghost (allTo m1))+rootG<=8*T.
Proof.
 intro H1. apply Nat2Z.inj_le. unfold allTo. cbn [ghost map fst]. fold (ghost (wordAt 0 (S M))). rewrite lin3xs6_z_xg2_free.grow_cons,!Nat2Z.inj_add,Nat2Z.inj_mul,(lin3xs6_z_xg2_free.top_row n M),(lin3xs6_z_xg2_free.size_row n M K EM (S M) ltac:(clear - EM K;lia)).
 pose proof (grow_words (S M) 0 (le_n _)) as A. pose proof (grow_two m1 H1) as B.
 pose proof (lin3xs6_z_xg2_free.grow_one (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE) (Nat.lt_le_incl _ _ Late)) as C.
 change (dP (lin3e257_measured.lowD (level n) 3)) with up in C. rewrite lin3xs6_z_xg2_free.up_z in C.
 pose proof Gz as G. unfold lin3xf3_ofree.growthO in G. rewrite Nat2Z.inj_succ,<-Z.add_1_r in C.
 change (Z.of_nat 8) with 8%Z. revert A B C G.
 generalize (rowsGrow (ghost (wordAt 0 (S M)))) (rowGrow d2 amK u2 m1) rootG. intros a b g.
 generalize (growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) 0 (S M)). intro s.
 generalize (growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0)). intro b'.
 generalize (growB (Z.of_nat CR) (Z.of_nat QE+1) (8*Z.of_nat (P0K ka)+16)) (sizeZ (Z.of_nat (P0K ka)) (S (S M))). clear. intros. lia.
Qed.
(* one row alone, at its deadline or one more, fits its window *)
Lemma window d g : up<=dP d -> Pnx (dP d)<=T -> g+rootG<=8*T -> Pnx (dP d)+39+g+4<=lin3e714_train.limit (dP d).
Proof.
 intros A B Gr. assert (EZ:exists z,M=S z) by (exists (M-1);clear - EM K;lia). destruct EZ as (z & EZ).
 pose proof (lin3w03_size.limit_up ka z ltac:(clear - EM EZ;lia)) as L. rewrite <-EZ in L. pose proof (lin3i49_form.limit_mono up (dP d) A) as Lm.
 pose proof (lin3xs6_z_xg2_free.up_z n) as U.
 revert L Lm Gr B U A. generalize (lin3e714_train.limit up) (lin3e714_train.limit (dP d)) rootG T up (P0K ka).
 unfold Pnx. generalize (dP d). clear. intros. lia.
Qed.
Lemma sum_one g s2 : (Z.of_nat g<=growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0))%Z \/ s2<=M /\ (Z.of_nat g<=growB (Z.of_nat (dt Hf qf s2)) (Mz s2) (sizeZ (Z.of_nat (P0K ka)) (S s2)))%Z -> g+rootG<=8*T.
Proof.
 intro H. apply Nat2Z.inj_le. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,(lin3xs6_z_xg2_free.top_row n M),(lin3xs6_z_xg2_free.size_row n M K EM (S M) ltac:(clear - EM K;lia)).
 pose proof (grow_words (S M) 0 (le_n _)) as A. pose proof (Z.le_trans _ _ _ (Nat2Z.is_nonneg _) (grow_two (S m) ltac:(pose proof (proj1 (proj2 K2)) as D;clear - D;lia))) as B.
 pose proof (Z.le_trans _ _ _ (Nat2Z.is_nonneg _) A) as A0. clear A.
 assert (H':(Z.of_nat g<=growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0)+growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) 0 (S M))%Z).
 { destruct H as [H|(H1 & H)];[lia|]. pose proof (grow_in (S M) 0 s2 ltac:(clear - H1;lia) (le_n _)). lia. }
 pose proof (lin3xs6_z_xg2_free.grow_one (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE) (Nat.lt_le_incl _ _ Late)) as C.
 change (dP (lin3e257_measured.lowD (level n) 3)) with up in C. rewrite lin3xs6_z_xg2_free.up_z in C.
 pose proof Gz as G. unfold lin3xf3_ofree.growthO in G. rewrite Nat2Z.inj_succ,<-Z.add_1_r in C.
 change (Z.of_nat 8) with 8%Z. revert H' C G. generalize rootG. intro g'.
 generalize (growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) 0 (S M)). intro s.
 generalize (growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0)). intro b'.
 generalize (growB (Z.of_nat CR) (Z.of_nat QE+1) (8*Z.of_nat (P0K ka)+16)) (sizeZ (Z.of_nat (P0K ka)) (S (S M))). clear. intros. lia.
Qed.
Lemma win_row j mm : j<=M -> uu j<=mm<=S (Mj j) -> Pnx (dP (ds j))+39+rowGrow (ds j) (bT j) (uu j) mm+4<=lin3e714_train.limit (dP (ds j)).
Proof.
 intros J H. apply window;[exact (lin3xs6_z_xg2_free.low_row n K j ltac:(clear - J EM K;lia))|exact (lin3xs6_z_xg2_free.high_row n M K EM (M-j) j ltac:(clear - J;lia))|].
 apply (sum_one _ j). right. split;[exact J|exact (grow_one j mm J H)].
Qed.
Lemma win_two mm : u2<=mm<=S (S m) -> Pnx (dP d2)+39+rowGrow d2 amK u2 mm+4<=lin3e714_train.limit (dP d2).
Proof.
 intro H. apply window.
 - rewrite <-(lin3xg2_orbit.below_two n). unfold Pnx. generalize up. clear. intros. lia.
 - rewrite <-(proj1 (lin3xg2_orbit.chain_two n K) : dP (ds 0)=Pnx (dP d2)). pose proof (lin3xs6_z_xg2_free.high_row n M K EM M 0 eq_refl) as X. unfold Pnx in X. clear - X. lia.
 - apply (sum_one _ 0). left. exact (grow_two mm H).
Qed.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
(* one row below, any rows above *)
Lemma walk_cons mg P f f1 f2' lo hi g g' a B B' : walkB mg P f f1 (lo+2*a) hi g 1 B -> walkB (mg+1) (Pnx P) f1 f2' lo (hi+g) g' a B' -> walkB mg P f f2' lo hi (g+g') (S a) (fun X=>B (B' X)).
Proof.
 intros H1 H2 q s Q St. destruct (H1 q s ltac:(clear - Q;lia) St) as (o1 & l1 & e1 & q1 & R1 & M1 & A1 & A1' & D1).
 change (lin3f27_fold.liftP 1 P) with (Pnx P) in M1. change (Z.of_nat 1) with 1%Z in M1.
 destruct (H2 q1 e1 ltac:(clear - Q A1 A1';lia) M1) as (ob2 & l2 & e2 & q3 & R2 & M2 & A2 & A2' & D2).
 do 3 eexists. exists q3. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 R2)|].
 split;[replace (mg+Z.of_nat (S a))%Z with (mg+1+Z.of_nat a)%Z by (clear;lia);exact M2|]. split;[clear - A1 A2;lia|]. split;[clear - A1' A2';lia|].
 intro T0. cbv beta. rewrite D1,D2. reflexivity.
Qed.
Lemma walk_words a : forall i mg fr P lo hi, i+a=S M -> P=dP (ds i) -> (1<=mg)%Z -> (under i=true -> fr<>FV) ->
 Z.to_nat (mg+Z.of_nat a-536870912)+(lin3f27_fold.liftP a P+39)<=lo -> hi+rowsGrow (ghost (wordAt i a))+4<=lin3e714_train.limit P ->
 walkB mg P (fr,3) (lin3xg2_free.lastG ff i a fr,3) lo hi (rowsGrow (ghost (wordAt i a))) a (mRuns (wordAt i a)).
Proof.
 induction a as [|a IH];intros i mg fr P lo hi Ei EP M1 Nf Lo Hi.
 - intros q s Q St. pose proof (lin3xs6_z_xb7_link.link_rows mg P (fr,3) lo hi [] I q s Q St) as (ob & l & e & q' & Run & Mt & A1 & A2 & _ & Dn). exists ob,l,e,q'. exact (conj Run (conj Mt (conj A1 (conj A2 Dn)))).
 - assert (JM:i<=M) by (clear - Ei;lia). destruct (Kd i JM) as (_ & Lk & D & _ & _ & Fc).
   change (ghost (wordAt i (S a))) with ((ds i,bT i,uu i,DD i,vv i)::ghost (wordAt (S i) a)) in Hi |- *. cbn [lin3f27_fold.rowsGrow] in Hi |- *.
   change (lin3f27_fold.liftP (S a) P) with (lin3f27_fold.liftP a (Pnx P)) in Lo. change (mRuns (wordAt i (S a))) with (fun X=>runM (ds i) (bT i) (uu i) (DD i) (vv i) (oo i) (mRuns (wordAt (S i) a) X)).
   change (lin3xg2_free.lastG ff i (S a) fr) with (lin3xg2_free.lastG ff (S i) a (ff i fr)).
   apply (walk_cons mg P _ (ff i fr,3)).
   + rewrite EP. apply Lk;[exact M1|exact Nf| | |].
     * pose proof (win_row i (Mj i) JM ltac:(clear - D;lia)) as W. clear - W. lia.
     * pose proof (lin3i49_form.lift_le a (Pnx P)) as L1. rewrite <-EP. clear - Lo L1. lia.
     * rewrite <-EP. clear - Hi. lia.
   + destruct a as [|a].
     * intros q s Q St. pose proof (lin3xs6_z_xb7_link.link_rows (mg+1) (Pnx P) (ff i fr,3) lo (hi+rowGrow (ds i) (bT i) (uu i) (DD i)) [] I q s Q St) as (ob & l & e & q' & Run & M' & A1 & A2 & _ & Dn). exists ob,l,e,q'. exact (conj Run (conj M' (conj A1 (conj A2 Dn)))).
     * rewrite EP. apply IH;[clear - Ei;lia|exact (lin3xg2_orbit.size n K i ltac:(clear - Ei EM K;lia))|clear - M1;lia|intro C;exact (Fc C fr)| |].
       -- rewrite EP in Lo. replace (mg+1+Z.of_nat (S a))%Z with (mg+Z.of_nat (S (S a)))%Z by (clear;lia). exact Lo.
       -- pose proof (lin3i49_form.limit_mono (dP (ds i)) (Pnx (dP (ds i))) ltac:(unfold Pnx;clear;lia)) as Lm. rewrite EP in Hi. clear - Hi Lm. lia.
Qed.
Theorem walk_at b m1 f0 lo hi : S m<=m1<=S (S m) -> linkM b d2 amK u2 (S m) m1 v2 o2 f2 -> (b=true -> f0<>FV) ->
 Z.to_nat (10+Z.of_nat n-536870912)+(lin3f27_fold.liftP n (Pnx up)+39)<=lo -> hi+rowsGrow (ghost (allTo m1))+4<=lin3e714_train.limit (Pnx up) ->
 walkB 10 (Pnx up) (f0,3) (lin3xg2_free.lastG ff 0 (S M) (f2 f0),3) lo hi (rowsGrow (ghost (allTo m1))) n (mRuns (allTo m1)).
Proof.
 intros H1 Lk Nf Lo Hi. destruct K2 as (_ & D & Fc). assert (En:n=S (S M)) by (clear - EM;unfold level in EM;lia).
 change (ghost (allTo m1)) with ((d2,amK,u2,m1,v2)::ghost (wordAt 0 (S M))) in Hi |- *. cbn [lin3f27_fold.rowsGrow] in Hi |- *.
 change (mRuns (allTo m1)) with (fun X=>runM d2 amK u2 m1 v2 o2 (mRuns (wordAt 0 (S M)) X)). apply (eq_ind n (fun k0=>Z.to_nat (10+Z.of_nat k0-536870912)+(lin3f27_fold.liftP k0 (Pnx up)+39)<=lo)) with (2:=En) in Lo. cbv beta in Lo. change (lin3f27_fold.liftP (S (S M)) (Pnx up)) with (lin3f27_fold.liftP (S M) (Pnx (Pnx up))) in Lo.
 pose proof (lin3xg2_orbit.below_two n) as E2. pose proof (proj1 (lin3xg2_orbit.chain_two n K)) as E3.
 assert (G:walkB 10 (Pnx up) (f0,3) (lin3xg2_free.lastG ff 0 (S M) (f2 f0),3) lo hi (rowGrow d2 amK u2 m1+rowsGrow (ghost (wordAt 0 (S M)))) (S (S M)) (fun X=>runM d2 amK u2 m1 v2 o2 (mRuns (wordAt 0 (S M)) X)));[|exact (eq_ind_r (fun k0=>walkB 10 (Pnx up) (f0,3) (lin3xg2_free.lastG ff 0 (S M) (f2 f0),3) lo hi (rowGrow d2 amK u2 m1+rowsGrow (ghost (wordAt 0 (S M)))) k0 (fun X=>runM d2 amK u2 m1 v2 o2 (mRuns (wordAt 0 (S M)) X))) G En)].
 apply (walk_cons 10 (Pnx up) _ (f2 f0,3)).
 - rewrite E2. apply Lk;[clear;lia|exact Nf| | |].
   + pose proof (win_two (S m) ltac:(clear - D;lia)) as W. clear - W. lia.
   + pose proof (lin3i49_form.lift_le (S M) (Pnx (Pnx up))) as L1. rewrite <-E2. clear - Lo L1. lia.
   + rewrite <-E2. clear - Hi. lia.
 - apply walk_words;[reflexivity|rewrite E2;exact (eq_sym E3)|clear;lia|intro C;exact (Fc C f0)| |].
   + replace (10+1+Z.of_nat (S M))%Z with (10+Z.of_nat (S (S M)))%Z by (clear;lia). exact Lo.
   + pose proof (lin3i49_form.limit_mono (Pnx up) (Pnx (Pnx up)) ltac:(unfold Pnx;clear;lia)) as Lm. clear - Hi Lm. lia.
Qed.
Hypothesis Fr : forall f0,lin3xg2_free.lastG ff 0 (S M) (f2 f0)=F1.
Local Notation lt := (lin3xg2_orbit.ltAll n M c).
Local Notation qs := (lin3xg2_orbit.qsAll M c qf).
Lemma words_join m1 X : mRuns (((d2,amK,u2,m1,v2),o2)::wordAt 0 (S c)) (lin3f27_fold.rowsRuns (lin3v20_mid.tieC lt qs) X)=mRuns (allTo m1) X.
Proof.
 pose proof cM as CM. rewrite <-runs_plain,<-runs_app. f_equal. unfold allTo,lin3xg2_orbit.ltAll,lin3xg2_orbit.qsAll.
 replace (M-c) with (S (M-S c)) by (clear - CM;lia). rewrite (ties_at (M-S c) (S c) ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c)).
 replace (S M) with (S c+S (M-S c)) by (clear - CM;lia). rewrite app_at. reflexivity.
Qed.
Lemma top_size : n-3=M-1. Proof. clear - EM. unfold level in EM. lia. Qed.
Lemma top_row : lin3e584_row.profile (level n) (S (n-3))=lin3e584_row.profile (level n) M.
Proof. rewrite top_size. f_equal. clear - EM K. lia. Qed.
(* MAIN 1: one kind per row, any of them carrying or leaning *)
Theorem rows_givenM : linkM false d2 amK u2 (S m) (S m) v2 o2 f2 -> rowsGivenM n m CR QE (fun B B1=>B1=B) (fun _=>True).
Proof.
 intro L2. destruct K2 as (_ & D & _). unfold rowsGivenM. do 7 eexists. exists (mRuns (mBump listed)),(lin3v20_mid.tieC lt qs),(rowsGrow (ghost (allTo (S m)))),(mRuns (allTo (S m))).
 split;[exact orbit_at|]. split;[reflexivity|]. split;[intros tz (E & _);exact E|]. split;[intro X;exact (words_join (S m) X)|].
 split;[split;[eexists;reflexivity|rewrite top_row;exact (grow_at (S m) ltac:(clear - D;lia))]|].
 intros f0 lo hi _ Lo Hi. pose proof (walk_at false (S m) f0 lo hi ltac:(clear;lia) L2 ltac:(discriminate) Lo Hi) as H. rewrite (Fr f0) in H. exact H.
Qed.
(* MAIN 2: row two visited once more by the root as well *)
Theorem rows_bumpedM : keepM d2 amK u2 m o2 -> linkM true d2 amK u2 (S m) (S (S m)) v2 o2 f2 ->
 rowsGivenM n m CR QE (lin3xy2_low.visitedMap (Pnx up) (rowIn (lin3e41_fin.d3K ka 0 0 0) amK (S m))) (fun f=>f=FE).
Proof.
 intros Go L2. destruct K2 as (_ & D & _). unfold rowsGivenM. do 7 eexists. exists (mRuns (mBump (mBump listed))),(lin3v20_mid.tieC lt qs),(rowsGrow (ghost (allTo (S (S m))))),(mRuns (allTo (S (S m)))).
 split;[exact orbit_at|]. split.
 { intro X. destruct Go as (A & B). pose proof (visited_keepM d2 amK u2 (S m) v2 o2 (mRuns (wordAt 0 (S c)) X) (conj (Nat.lt_lt_succ_r _ _ A) B)) as H.
   rewrite <-(lin3xg2_orbit.below_two n) in H.
   assert (E1:forall v,rowIn (lin3e41_fin.d3K ka 0 0 0) amK v=rowIn d2 amK v) by (intro v;unfold lin3e570_row.rowIn;cbn [lin3e41_fin.d3K dlam dkap];reflexivity).
   rewrite E1. exact H. }
 split;[intros tz (E & _);exact E|]. split;[intro X;exact (words_join (S (S m)) X)|].
 split;[split;[eexists;reflexivity|rewrite top_row;exact (grow_at (S (S m)) ltac:(clear - D;lia))]|].
 intros f0 lo hi -> Lo Hi. pose proof (walk_at true (S (S m)) FE lo hi ltac:(clear;lia) L2 ltac:(discriminate) Lo Hi) as H. rewrite (Fr FE) in H. exact H.
Qed.
End Rows.
