(* lin3ya3_rows, by hand (stage lin3ya3): THE LINE'S ROWS WITH A KIND PER ROW, handed over as lin3ya7_rest.rowsGiven.
   rowEnd    : tape side of the LOWEST row (row two): what the call above needs when it is left; any first date u and any word fv.
   ends_gen  : endsCall from rowEnd of row two and rowsPass of everything above it, whatever those rows are: the line copy of lin3xu8_entry.two_gen (there: Pass tl).
   rowKind j u v f : row j+3 starts at date u with word v and leaves the front f: its pass (listed rows only), its guard as ONE LINK, its date between the table's date and the deadline.
   rows_given: one kind per row, row two any, last front F1 -> rowsGiven.  No kind is named here: paid, tied, tall, unpaid are instances (lin3ya3_kinds).
   No level, no step bound. *)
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
(* 1. TAPE.  A row under its own deadline: runs, stands at m, keeps its word, and can go on *)
Definition rowEnd (d:ldat) (r:Z) (h1 u m:nat) (fv:lin3e257_budget.fields) : Prop := forall A R t c,
 visitsV (dP d) (rowIn d r) m A -> lin3i36_visit.overV A d r R h1 t c ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  lin3e716_rear.kept d r m (lin3e659_bound.wideMarker d r (m-1)) T post
   (lin3e716_iter.rearAfter d r u (u/2) (m-u) (lin3e729_slots.slotRuns (dP d) fv (runsZ (Pnx (dP d)) t R))) /\
  (u<m /\ lin3e664_prefix.viable d r /\ lin3e318_three.rapid d /\ lin3e695_drop.linedUp d) /\
  (forall a,lin3e716_iter.canKeep d r (u+a) (lin3e716_iter.savedCount d r u (u/2) a)).
Theorem end_pass d r h1 u m fv : rowEnd d r h1 u m fv -> lin3xg2_row.rowPass d r h1 u m fv.
Proof.
 intros E A R t c V O. destruct (E A R t c V O) as (T & post & dst & Run & End & Kp & (Hu & _) & _). exists T,post,dst.
 split;[exact (progress_evstep _ _ _ Run)|]. split;[exact End|]. apply (lin3i38_kept.kept_word d r u m _ T post _ _ (Nat.lt_le_incl _ _ Hu) Kp).
 destruct (m-u) as [|j] eqn:Ej;[exfalso;clear - Ej Hu;lia|]. cbn [lin3e716_iter.savedCount]. f_equal. clear - Ej Hu. lia.
Qed.
(* a paid row *)
Theorem end_cut d r i h1 q m : lin3xg2_row.cutFit d r i h1 q m -> rowEnd d r h1 (thirdDate h1+q) m (cutFields d r h1 q).
Proof.
 intros ((Hq & Fu) & (Vi & L & Ra & Li & Du) & Hu & Fit & Fo & Mk) A R t c V O.
 destruct (lin3i38_kept.cut_rowK A d r i m h1 q R t c V Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O) as (T & post & dst & Run & End & Kp).
 exists T,post,dst. split;[exact Run|]. split;[exact End|]. split;[exact Kp|]. split;[exact (conj Hu (conj Vi (conj Ra Li)))|].
 exact (lin3e716_iter.keep_later d r (thirdDate h1+q) _ i Vi L Ra Du (Nat.Div0.div_le_upper_bound (thirdDate h1+q) 2 (thirdDate h1+q) ltac:(clear;lia)) Fit Fo Mk).
Qed.
(* a row of lin3xt3: paid, crossed, or spent *)
Theorem end_one d r h1 u m fv : lin3xt3_lcut.oneRow (dP d) (rowIn d r) d r h1 m m (d,r,u,m,fv) -> rowEnd d r h1 u m fv.
Proof.
 intros C A R t c V O. destruct (lin3xt3_lcut.one_rowK A _ _ d r h1 m m _ R t c C V O) as (u' & fv' & T & post & dst & E & Hu & Run & End & Kp & _ & Vi & Ra & Li & Next).
 injection E as <- <-. exists T,post,dst. exact (conj Run (conj End (conj Kp (conj (conj Hu (conj Vi (conj Ra Li))) Next)))).
Qed.
Section Call.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation DL := (2*m+4).
Hypothesis K : 7<=ka.
Hypothesis HD : ka<=16*m+43.
Hypothesis Lim : forall Q, Q<=4*m+11 -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
(* row two any row that ends, above it any rows that pass *)
Theorem ends_gen d2 r2 l h h1 u fv ws :
 Pnx up=dP d2 -> (forall v,v<m -> callG n v=rowIn d2 r2 v) -> lin3xg2_row.rowGate d2 r2 h1 -> thirdDate h1<=m -> rowEnd d2 r2 h1 u m fv ->
 lin3xg2_row.rowsPass (Pnx (dP d2)) (childClock d2 r2) l h h1 h1 ws ->
 lin3h18_touch.callAmount ka DL (rfd (DL-2))=rowIn d2 r2 m -> ka<=16*h+43 ->
 lin3xg2_call.endsCall n m ((d2,r2)::l) h ((d2,r2,u,m,fv)::ws).
Proof.
 intros HP Eg (Rg & Pay) H1 E2 Up EA HU FbN R t c S0. pose proof (lin3x03_calls.stack_from h _ _ _ _ _ _ (le_n h) S0) as S1.
 pose proof (lin3x03_calls.call_visitsU n (2*DL+3) K (lin3x03_root.lim_call n m 0 (lin3xg2_call.lim0 n m Lim)) (lin3x03_root.room_call n m 0 (lin3xg2_call.room0 n m Room)) h HU FbN m ltac:(clear;lia)) as V.
 rewrite HP in V. pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1. pose proof (lin3w09_cut.over_visitsL _ d2 r2 m h1 Rg H1 Pay V1) as V2.
 cbn [lin3i36_visit.stackV] in S1. destruct (Up _ _ _ _ V2 S1) as (T0 & post0 & c0' & Run0 & O1 & W1).
 destruct (E2 _ _ _ _ V1 O1) as (T & post & c1 & Run1 & (_ & St) & Kp & (Hu & Vi & Ra & Li) & Next). rewrite W1 in Kp.
 symmetry in HP. pose proof (lin3i38_kept.keep_last d2 r2 u _ m Hu Next) as CK.
 destruct (lin3x03_root.last_callC n m 0 HD K (lin3xg2_call.lim0 n m Lim) (lin3xg2_call.room0 n m Room) d2 r2 FbN T post c1 _ _ HP Vi Ra Li CK EA St Kp) as (T1 & post1 & c2 & Run2 & Fr & Y & Kp2).
 rewrite (lin3i38_kept.rear_last d2 r2 u _ m _ Hu) in Kp2.
 pose proof (lin3i38_kept.kept_word d2 r2 u (S m) _ T1 post1 _ _ ltac:(clear - Hu;lia) Kp2
   ltac:(replace (S m-u) with (S (m-u)) by (clear - Hu;lia);cbn [lin3e716_iter.savedCount];f_equal;clear - Hu;lia)) as W2.
 rewrite HP in W2.
 exists c2. split;[exact (evstep_progress_trans _ _ _ _ Run0 (progress_trans _ _ _ _ Run1 Run2))|].
 exists T1,post1. split;[exact Fr|]. split;[exact Y|].
 cbn [lin3i38_root.bump lin3f27_fold.rowsRuns lin3i38_kept.topP]. rewrite HP. exact W2.
Qed.
End Call.

(* 2. THE LEDGER.  uu j, vv j = the date and the word row j+3 starts with; u2, v2 = those of row two *)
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
Definition rowAt (j:nat) : lin3f27_fold.rowD := (ds j,bT j,uu j,Mj j,vv j).
Fixpoint wordAt (i a:nat) : list lin3f27_fold.rowD := match a with O => [] | S a' => rowAt i::wordAt (S i) a' end.
Definition listed : list lin3f27_fold.rowD := (d2,amK,u2,m,v2)::wordAt 0 (S c).
Definition allAt : list lin3f27_fold.rowD := (d2,amK,u2,S m,v2)::wordAt 0 (S M).
Definition rowKind (j:nat) (f:lin3f27_link.front->lin3f27_link.front) : Prop :=
 (j<=c -> lin3xg2_row.rowPass (ds j) (bT j) (Hf j) (uu j) (Mj j) (vv j)) /\
 lin3ya8_z_xt0_lkind.rowLink (ds j) (bT j) (uu j) (Mj j) (vv j) f /\ dt Hf qf j<=uu j<=Mj j /\
 (c<j -> uu j=dt Hf qf j /\ vv j=cutFields (ds j) (bT j) (Hf j) (qf j)).
Definition twoKind (f:lin3f27_link.front->lin3f27_link.front) : Prop :=
 rowEnd d2 amK h2x u2 m v2 /\ lin3ya8_z_xt0_lkind.rowLink d2 amK u2 (S m) v2 f /\ dt2 h2x q2<=u2<m.
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Hypothesis Rect : forall j,j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) (5+2*Hf j).
Hypothesis Two : lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x).
Variables (f2:lin3f27_link.front->lin3f27_link.front) (ff:nat->lin3f27_link.front->lin3f27_link.front).
Hypothesis K2 : twoKind f2.
Hypothesis Kd : forall j,j<=M -> rowKind j (ff j).
Lemma cM : c<M. Proof. exact (proj2 (proj2 Ch)). Qed.
Lemma rows_up a : forall i P g, i+a=S c -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) -> lin3xg2_row.rowsPass P g (rowsC n d2 ds i a) (Mj (S c)) (Mj i) (Mj i) (wordAt i a).
Proof.
 pose proof cM as CM. induction a as [|a IH];intros i P g Ei EP Eg.
 - assert (i=S c) by (clear - Ei;lia). subst i. apply lin3xg2_row.rows_nil.
 - assert (J:i<=c) by (clear - Ei;lia). assert (JM:i<=M) by (clear - J CM;lia). assert (J95:i<=195+ka) by (clear - JM EM K;lia).
   destruct (lin3xg2_orbit.late n M m h2x q2 c Hf qf Ch Sz i J) as [Big Lt].
   exact (lin3xg2_row.rows_cons P g (ds i) (bT i) (rowsC n d2 ds (S i) a) (Mj (S c)) (Hf i) _ (Mj i) (Mj i) _ (wordAt (S i) a) EP (fun v _=>Eg v)
    (lin3xg2_row.gate_rect _ _ _ _ _ _ (Rect i JM) (eq_sym (lin3i27_grow.baseT_low n d2 ds i))) (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Lt) (le_n _) (proj1 (Kd i JM) J)
    (IH (S i) _ _ ltac:(clear - Ei;lia) (lin3xg2_orbit.size n K i J95) (fun v=>lin3xg2_orbit.link n K i v J95))).
Qed.
Lemma ends_at : ka<=16*Hf c+43 -> ka<=16*m+43 -> lin3xg2_call.endsCall n m ((d2,amK)::rowsC n d2 ds 0 (S c)) (Hf c) listed.
Proof.
 intros A B. assert (K7:7<=ka) by (clear - K;lia). pose proof (proj1 Ch) as L2. unfold lin3ex6u_y01h_rows.dt2 in L2.
 exact (ends_gen n m K7 B Lim Room d2 amK _ (Hf c) h2x u2 v2 _ (lin3xg2_orbit.below_two n) (lin3xg2_orbit.call_all n m K Lim) (lin3xg2_row.gate_rect d2 amK _ _ h2x q2 Two eq_refl)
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
 { cbn [lin3i38_kept.topP]. clear Ti Sz. change (rowsC n d2 ds 0 (S c)) with ((ds 0,bT 0)::rowsC n d2 ds 1 c).
   assert (G:forall a i P,lin3i38_kept.topP P ((ds i,bT i)::rowsC n d2 ds (S i) a)=Pnx (dP (ds (i+a)))).
   { induction a as [|a IH];intros i P;[rewrite Nat.add_0_r;reflexivity|]. replace (i+S a) with (S i+a) by (clear;lia). exact (IH (S i) (Pnx (dP (ds i)))). }
   exact (G c 0 _). }
 split;[unfold lin3xg2_orbit.lcAll,lin3xg2_orbit.ltAll;rewrite cut_len,ten_len;clear - CM;lia|].
 split;[pose proof (lin3xg2_orbit.index_all n M m h2x q2 c Hf qf Ch Ti) as X;pose proof (proj2 (proj2 Ti)) as Y;clear - X Y;lia|].
 split;[exact (lin3xg2_orbit.visits_all n M m h2x q2 c Hf qf K EM Lim Room Ch Sz Rect Two)|].
 split;[unfold lin3xg2_orbit.ltAll,lin3xg2_orbit.qsAll;replace (M-c) with (S (M-S c)) by (clear - CM;lia);
   exact (lin3xg2_orbit.ties_ok n M h2x q2 c Hf qf K EM Lf Sz Ti Rect (M-S c) (S c) _ _ ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c) (lin3xg2_orbit.size n K c ltac:(clear - CM EM K;lia)) (fun v=>lin3xg2_orbit.link n K c v ltac:(clear - CM EM K;lia)))|].
 split;[exact Lim|]. split;[exact Room|].
 apply ends_at;[pose proof (proj2 (proj2 (proj2 Sz)) c (le_n _)) as A;clear - A;lia|pose proof (proj1 (proj2 (proj2 Sz))) as A;pose proof (proj1 Ch) as B;unfold lin3ex6u_y01h_rows.dt2,lin3e565_seed.thirdDate in B;clear - A B;lia].
Qed.
Lemma len_at a : forall i, length (wordAt i a)=a.
Proof. induction a as [|a IH];intro i;[reflexivity|]. cbn [wordAt length]. rewrite IH. reflexivity. Qed.
Lemma app_at a : forall i b, wordAt i (a+b)=wordAt i a++wordAt (i+a) b.
Proof.
 induction a as [|a IH];intros i b;[rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add wordAt app]. rewrite (IH (S i) b). replace (S i+a) with (i+S a) by (clear;lia). reflexivity.
Qed.
Lemma tie_at i : c<i<=M -> rowAt i=(ds i,bT i,thirdDate (Hf i)+qf i,thirdDate (Hf i)+qf i,cutFields (ds i) (bT i) (Hf i) (qf i)).
Proof.
 intro H. destruct (Kd i (proj2 H)) as (_ & _ & _ & T). destruct (T (proj1 H)) as (Eu & Ev). unfold rowAt. rewrite Eu,Ev.
 destruct i as [|i];[exfalso;clear - H;lia|]. cbn [lin3ex6u_y01h_rows.Mf]. rewrite (proj1 Ti i ltac:(clear - H;lia)). reflexivity.
Qed.
Lemma ties_at a : forall i, i+a=M -> c<i -> lin3v20_mid.tieC (ten i (S a)) (qsj i (S a))=wordAt i (S a).
Proof.
 induction a as [|a IH];intros i Ei Ci.
 - assert (i=M) by (clear - Ei;lia). subst i. cbn [lin3i37_inst.rowsTen qsL wordAt].
   assert (E0:13*4^0-3+0=Hf M) by (rewrite (proj1 (proj2 Ti));reflexivity).
   rewrite (lin3xg2_free.tieC_step _ _ _ [] _ [] 0 (Hf M) eq_refl E0). rewrite (tie_at M (conj Ci (le_n _))). reflexivity.
 - pose proof (lin3xg2_orbit.tie_count n M c Hf qf Ti a (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)) as E. rewrite <-(proj1 Ti i ltac:(clear - Ei Ci;lia)) in E.
   change (ten i (S (S a))) with ((ds i,bT i,13*4^(S a)-3)::ten (S i) (S a)). change (qsj i (S (S a))) with (qf i::qsj (S i) (S a)).
   rewrite (lin3xg2_free.tieC_step _ _ _ _ _ _ _ (Hf i) eq_refl E),(IH (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)).
   change (wordAt i (S (S a))) with (rowAt i::wordAt (S i) (S a)). rewrite (tie_at i ltac:(clear - Ei Ci;lia)). reflexivity.
Qed.
Theorem shape_at wz : lin3v20_mid.midRows (lin3xg2_orbit.ltAll n M c) (lin3xg2_orbit.qsAll M c qf) listed wz -> wz=allAt.
Proof.
 pose proof cM as CM. intros (E & _). rewrite E. unfold lin3xg2_orbit.ltAll,lin3xg2_orbit.qsAll,listed,allAt.
 replace (M-c) with (S (M-S c)) by (clear - CM;lia). rewrite (ties_at (M-S c) (S c) ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c)).
 replace (S M) with (S c+S (M-S c)) by (clear - CM;lia). rewrite app_at. reflexivity.
Qed.
Lemma grow_later d r u v mm : u<=v<=mm -> (Z.of_nat (rowGrow d r v mm)<=growB (Z.of_nat u) (Z.of_nat mm) (Z.of_nat (dP d)))%Z.
Proof.
 intros (A & B). refine (Z.le_trans _ _ _ (lin3xs6_z_xg2_free.grow_one d r v mm B) _). unfold growB.
 pose proof (Z.mul_le_mono_nonneg_r (Z.of_nat mm-Z.of_nat v) (Z.of_nat mm-Z.of_nat u) (Z.of_nat (dP d)+3) ltac:(clear;lia) ltac:(clear - A;lia)) as X. clear - X A. lia.
Qed.
Lemma grow_words a : forall i, i+a<=S M ->
 (Z.of_nat (rowsGrow (wordAt i a))<=growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)) i a)%Z.
Proof.
 induction a as [|a IH];intros i Ei;[apply Z.le_refl|].
 cbn [wordAt growS]. unfold rowAt at 1. rewrite lin3xs6_z_xg2_free.grow_cons,Nat2Z.inj_add.
 apply Z.add_le_mono;[|exact (IH (S i) ltac:(clear - Ei;lia))].
 rewrite <-(lin3xs6_z_xg2_free.size_row n M K EM i ltac:(clear - Ei EM K;lia)). exact (grow_later _ _ _ _ _ (proj1 (proj2 (proj2 (Kd i ltac:(clear - Ei;lia)))))).
Qed.
Local Notation T := (dP (lin3e584_row.profile (level n) M)).
Variables CR QE : nat.
Local Notation rootG := (rowGrow (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE)).
Hypothesis Late : CR<S QE.
Hypothesis Gz : growthZ (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)).
Theorem grow_at : rowsGrow allAt+rootG<=8*T.
Proof.
 apply Nat2Z.inj_le. unfold allAt. rewrite lin3xs6_z_xg2_free.grow_cons,!Nat2Z.inj_add,Nat2Z.inj_mul,(lin3xs6_z_xg2_free.top_row n M),(lin3xs6_z_xg2_free.size_row n M K EM (S M) ltac:(clear - EM K;lia)).
 pose proof (grow_words (S M) 0 (le_n _)) as A. destruct K2 as (_ & _ & D1 & D2).
 pose proof (grow_later d2 amK (dt2 h2x q2) u2 (S m) (conj D1 (Nat.lt_le_incl _ _ (Nat.lt_lt_succ_r _ _ D2)))) as B. rewrite (lin3xs6_z_xg2_free.size_two n M K EM) in B.
 pose proof (lin3xs6_z_xg2_free.grow_one (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE) (Nat.lt_le_incl _ _ Late)) as C.
 change (dP (lin3e257_measured.lowD (level n) 3)) with up in C. rewrite lin3xs6_z_xg2_free.up_z in C.
 pose proof Gz as G. unfold growthZ in G. rewrite Nat2Z.inj_succ,<-Z.add_1_r in B,C.
 change (Z.of_nat 8) with 8%Z. revert A B C G.
 generalize (rowsGrow (wordAt 0 (S M))) (rowGrow d2 amK u2 (S m)) rootG. intros a b g.
 generalize (growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)) 0 (S M)). intro s.
 generalize (growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+1) (sizeZ (Z.of_nat (P0K ka)) 0)). intro b'.
 generalize (growB (Z.of_nat CR) (Z.of_nat QE+1) (8*Z.of_nat (P0K ka)+16)) (sizeZ (Z.of_nat (P0K ka)) (S (S M))). clear. intros. lia.
Qed.
Lemma window d g : up<=dP d -> Pnx (dP d)<=T -> g<=rowsGrow allAt -> Pnx (dP d)+39+g+4<=lin3e714_train.limit (dP d).
Proof.
 intros A B G. assert (EZ:exists z,M=S z) by (exists (M-1);clear - EM K;lia). destruct EZ as (z & EZ).
 pose proof (lin3w03_size.limit_up ka z ltac:(clear - EM EZ;lia)) as L. rewrite <-EZ in L. pose proof (lin3i49_form.limit_mono up (dP d) A) as Lm. pose proof grow_at as Gr.
 pose proof (lin3xs6_z_xg2_free.up_z n) as U.
 revert L Lm Gr B G U A. generalize (lin3e714_train.limit up) (lin3e714_train.limit (dP d)) (rowsGrow allAt) rootG T up (P0K ka).
 unfold Pnx. generalize (dP d). clear. intros. lia.
Qed.
Lemma win_row j g : j<=M -> g<=rowsGrow allAt -> Pnx (dP (ds j))+39+g+4<=lin3e714_train.limit (dP (ds j)).
Proof.
 intros J G. apply window;[exact (lin3xs6_z_xg2_free.low_row n K j ltac:(clear - J EM K;lia))|exact (lin3xs6_z_xg2_free.high_row n M K EM (M-j) j ltac:(clear - J;lia))|exact G].
Qed.
Lemma in_at a : forall i j, i<=j<i+a -> List.In (rowAt j) (wordAt i a).
Proof.
 induction a as [|a IH];intros i j H;[exfalso;clear - H;lia|]. cbn [wordAt]. destruct (Nat.eq_dec i j) as [->|N];[left;reflexivity|].
 right. apply IH. clear - H N. lia.
Qed.
Lemma links_words a : forall i mg fr P, i+a=S M -> P=dP (ds i) -> (1<=mg)%Z ->
 lin3ya8_z_xt0_tall.linksAt mg P (fr,3) (wordAt i a) (lin3xg2_free.frontsG ff i a fr).
Proof.
 induction a as [|a IH];intros i mg fr P Ei EP M1;[exact I|].
 assert (JM:i<=M) by (clear - Ei;lia). cbn [wordAt lin3xg2_free.frontsG]. cbv zeta. unfold rowAt at 1. cbn [lin3ya8_z_xt0_tall.linksAt].
 split;[exact (eq_sym EP)|]. split.
 - apply lin3ya8_z_xt0_lkind.link_of;[|exact (proj1 (proj2 (Kd i JM)) mg fr (conj M1 (Z.le_refl _)))].
   apply win_row;[exact JM|]. refine (lin3xs6_z_xg2_free.grow_in _ _ _ _ (vv i) _ _). right. exact (in_at (S M) 0 i ltac:(clear - JM;lia)).
 - destruct a as [|a];[exact I|]. rewrite EP. apply IH;[clear - Ei;lia|exact (lin3xg2_orbit.size n K i ltac:(clear - Ei EM K;lia))|clear - M1;lia].
Qed.
Definition frontsAt (f0:lin3f27_link.front) : list lin3i42_link.gfront := (f2 f0,3)::lin3xg2_free.frontsG ff 0 (S M) (f2 f0).
Theorem links_at f0 : lin3ya8_z_xt0_tall.linksAt 10 (Pnx up) (f0,3) allAt (frontsAt f0).
Proof.
 unfold allAt,frontsAt. cbn [lin3ya8_z_xt0_tall.linksAt]. split;[exact (eq_sym (lin3xg2_orbit.below_two n))|]. split.
 - apply lin3ya8_z_xt0_lkind.link_of;[|exact (proj1 (proj2 K2) 10%Z f0 ltac:(clear;lia))]. apply window.
   + rewrite <-(lin3xg2_orbit.below_two n). unfold Pnx. generalize up. clear. intros. lia.
   + rewrite <-(proj1 (lin3xg2_orbit.chain_two n K) : dP (ds 0)=Pnx (dP d2)). pose proof (lin3xs6_z_xg2_free.high_row n M K EM M 0 eq_refl) as H. unfold Pnx in H. clear - H. lia.
   + apply (lin3xs6_z_xg2_free.grow_in _ _ _ _ v2). left. reflexivity.
 - rewrite (lin3xg2_orbit.below_two n). apply links_words;[reflexivity|exact (eq_sym (proj1 (lin3xg2_orbit.chain_two n K)))|clear;lia].
Qed.
Lemma last_at f0 g0 : List.last (frontsAt f0) g0=(lin3xg2_free.lastG ff 0 (S M) (f2 f0),3).
Proof.
 unfold frontsAt. rewrite <-(lin3xg2_free.fronts_lastG ff (S M) 0 (f2 f0)).
 cbn [lin3xg2_free.frontsG]. cbv zeta. exact (last_def _ _ _ g0 (f2 f0,3)).
Qed.
(* MAIN: one kind per row *)
Theorem rows_given : (forall f0,lin3xg2_free.lastG ff 0 (S M) (f2 f0)=lin3f27_link.F1) -> lin3ya7_rest.rowsGiven n m CR QE.
Proof.
 intro Fr. do 7 eexists. exists allAt. split;[exact orbit_at|]. split;[exact shape_at|].
 split;[unfold allAt;cbn [length];rewrite len_at;clear - EM;unfold level in EM;lia|].
 split;[replace (n-2) with M by (clear - EM;unfold level in EM;lia);exact grow_at|].
 intros f0 lo hi Lo Hi. pose proof (lin3ya8_z_xt0_tall.links_ok allAt (frontsAt f0) 10 _ (f0,3) lo hi (links_at f0) Lo Hi) as H. rewrite (last_at f0),(Fr f0) in H. exact H.
Qed.
End Rows.
