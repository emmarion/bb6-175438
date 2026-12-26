(* lin3xt0_lkind (stage lin3xt0): THE LINE'S ROW LIST IN THE LINK FRAME.  Row index j a variable (row two apart, as in the whole line stack), any level.
   rowLink: what one row must give (an old guard freeG / free2G, or a link lin3xt0_tall.linkAt); kindL: pass and link; kind_tall: a row whose toll is paid at the half marker only, any row j;
   two_tall: the same for row two; links_all: the list; rowsLinked: what the level step reads (lin3xg2_kind.rowsFact with linksAt in place of rowsAll2); rows_linked: one kind per row gives it. *)
From L3 Require lin3xt0_tall lin3xt0_line lin3xt0_lnum lin3x12_line lin3xg2_free lin3xg2_call lin3xg2_kind lin3xk4_kind.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e267_class lin3e288_reserve lin3e318_three lin3e34_tr lin3e35_kap lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e579_class lin3e583_block lin3e584_row lin3e695_drop lin3e714_train lin3e93_sweep lin3ex6_open lin3ex6_tie lin3ex6u_c_x12_guard lin3ex6u_c_x14_guard lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h48_s7 lin3h51_adm lin3h53_stack lin3h58_exit lin3h81_after lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i42_link lin3i43_rows lin3i43_size lin3i49_form lin3v20_mid lin3w03_size lin3w09_cut lin3w10_size lin3x12_guard lin3x14_guard lin3x20_guard.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h42_rect lin3h48_s7 lin3h51_adm lin3h40_route lin3h58_exit.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation profile := lin3e584_row.profile.
Local Opaque lin3h22_values.amountAt.
Local Notation cutFields := lin3i38_kept.cutFields.
From L3 Require Import lin3ex6u_y01h_orbit lin3xg2_orbit.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation freeG := lin3x12_guard.freeG.
Local Notation cutFront := lin3x12_guard.cutFront.
Local Notation tieFront3 := lin3x20_guard.tieFront3.
Local Opaque lin3e39_inst.lamT Z.pow.
Local Open Scope Z_scope.
From L3 Require lin3xe5_rows lin3xe5_guard lin3xg2_rows.
From L3 Require Import lin3ex6u_y01h_free.
Local Open Scope nat_scope.
From L3 Require lin3i43_rows lin3xe5_guard lin3xe5_rows lin3xg2_row lin3xg2_call lin3x21_safe lin3x12_line lin3h05_origin lin3w03_size lin3v20_mid.
From L3 Require Import lin3xg2_free.
From L3 Require lin3xg2_kind lin3xk4_rows.

Section Kinds.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat).
Local Notation ka := (level n).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Hypothesis Tight2 : lin3x21_safe.tightL ka 0 (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x).
Hypothesis Rect : forall j, j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) (5+2*Hf j).
Lemma base_at j : childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j) 0=bT j.
Proof. exact (eq_sym (lin3i27_grow.baseT_low n d2 ds j)). Qed.
Let K7 : 7<=ka := proj1 (k7 n K).
Local Notation kindAt := (lin3xg2_kind.kindAt n h2x c Hf qf).
Definition rowLink (d:ldat) (r:Z) (u m:nat) v (f:lin3f27_link.front->lin3f27_link.front) : Prop := forall mg fr,(1<=mg<=1073000000)%Z ->
 lin3x12_guard.freeG mg d r u m v (fr,3) (f fr,3) \/ lin3x14_guard.free2G mg d r u m v (fr,3) (f fr,3) \/ lin3xt0_tall.linkAt mg (d,r,u,m,v) (fr,3) (f fr,3).
Definition kindL (j:nat) (f:lin3f27_link.front->lin3f27_link.front) : Prop :=
 (j<=c -> lin3xg2_row.rowPass (ds j) (bT j) (Hf j) (dt Hf qf j) (Mj j) (cutFields (ds j) (bT j) (Hf j) (qf j))) /\
 rowLink (ds j) (bT j) (dt Hf qf j) (Mj j) (cutFields (ds j) (bT j) (Hf j) (qf j)) f.
Theorem kind_old j f : kindAt j f -> kindL j f.
Proof. intros (A & B). split;[exact A|]. intros mg fr Mg. destruct (B mg fr Mg) as [G|G];[left|right;left];exact G. Qed.
(* the numbers of a tall row: toll at the half marker, marker 0 under AP at the last visit; nothing at a lower marker *)
Definition tallNum (i u mu:nat) : Prop := lin3xt0_lnum.tollLN ka i u (u/2) /\ lin3x12_line.zeroL ka i mu.
Lemma half_le u : u/2<=u. Proof. apply Nat.Div0.div_le_upper_bound. clear. lia. Qed.
Theorem kind_tall j : j<=c -> dt Hf qf j<Mj j -> tallNum (S j) (dt Hf qf j) (Mj j-1) -> kindL j (fun _=>cutFront (qf j)).
Proof.
 intros J Lt (N1 & N2). assert (JM:j<=M) by (pose proof (proj2 (proj2 Ch)) as CM;clear - J CM;lia).
 assert (Big:8*ka+400<=Hf j) by exact (proj2 (proj2 (proj2 Sz)) j J).
 destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). destruct (facts_row n M K EM j JM) as (_ & Ra & Li & Co & Dh).
 pose proof (Rect j JM) as R. pose proof (base_at j) as E0.
 assert (B:lin3e27_geo.vL (lamT (S (S j))) (kapT ka (S (S j))) (bT j)=lin3ex6u_y01h_rows.rowW ka j) by (exact (lin3xk4_rows.row_base n M Hf qf Rect j JM)).
 assert (Ms:(16336*lin3ex6u_y01h_rows.rowW ka j=lin3w11_mass.massR ka (S j))%Z) by (eapply lin3xg2_rows.row_mass;eassumption).
 assert (Tl:(tollL (dP (ds j))<=rowPrice (ds j) (bT j) (dt Hf qf j))%Z).
 { exact (lin3xt0_lnum.toll_line ka (S j) (ds j) (bT j) _ _ _ K7 (proj1 R) El Ek Ep B Ms (half_le _) N1). }
 assert (Un:(lin3e573_order.valueAt (ds j) (bT j) (Mj j-1) 0<=lin3e9_unit.AP (dP (ds j)))%Z).
 { exact (lin3x12_line.zero_line ka (S j) (ds j) _ _ (lin3ex6u_y01h_rows.rowW ka j) K7 (proj1 R) El Ek Ep B Ms N2). }
 assert (Age:_) by exact (age_all ka (ds j) (S (S j)) (Hf j) (qf j) Dh Big). split.
 - intros _. apply (lin3xg2_row.pass_cut (ds j) (bT j) (S (S j))).
   exact (lin3xg2_row.fit_rect (ds j) (bT j) _ _ (Hf j) (qf j) R E0 (S (S j)) (Mj j) (proj1 (proj2 Sz) j) El Ra Li Co Age Tl Lt).
 - intros mg fr Mg. right;right. rewrite <-E0 in Tl,Un |- *.
   refine (lin3xt0_line.line_tall ka (S (S j)) (ds j) _ _ (Hf j) (qf j) K7 El Ek Ep R (Mj j) mg fr ltac:(clear - JM EM;lia) (proj1 (proj2 Sz) j)
    Ra Li Co Age Tl Lt Un _ _ _);[|unfold lin3f10_guard.rOK;clear - Mg;lia|unfold lin3f10_guard.rOK;clear - Mg;lia].
   unfold thirdDate. clear - Big K JM EM. lia.
Qed.
Let Two := lin3xg2_rows.rect_twod n M m h2x q2 c Hf qf K Lim Ch Tight2.
(* row two, tall *)
Theorem two_tall : tallNum 0 (dt2 h2x q2) m ->
 (tollL (dP d2)<=rowPrice d2 amK (dt2 h2x q2))%Z /\ rowLink d2 amK (thirdDate h2x+q2) (S m) (cutFields d2 amK h2x q2) (fun _=>cutFront q2).
Proof.
 intros (N1 & N2). assert (Big:8*ka+400<=h2x) by exact (proj1 (proj2 (proj2 Sz))). pose proof (proj1 Ch) as Lt. destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep).
 pose proof (lin3xg2_rows.base_two n m K Lim) as B. rewrite lam3_T,(kap3K_T ka) in B.
 assert (Toll:(tollL (dP d2)<=rowPrice d2 amK (dt2 h2x q2))%Z).
 { exact (lin3xt0_lnum.toll_line ka 0 d2 amK _ _ _ K7 (proj1 Two) El Ek Ep B (lin3x12_line.line_two ka K7) (half_le _) N1). }
 split;[exact Toll|]. intros mg fr Mg. right;right.
 refine (lin3xt0_line.line_tall ka 1 d2 _ _ h2x q2 K7 El Ek Ep Two (S m) mg fr ltac:(clear - K;lia) (proj1 Sz)
  (two_rapid n K) (lin3i37_inst.lined_d3 ka 80 80 0 K7) (compatible_two n K)
  (age_all ka d2 1 _ _ (two_size n K) Big) Toll (Nat.lt_lt_succ_r _ _ Lt) _ _ _ _);[| |unfold lin3f10_guard.rOK;clear - Mg;lia|unfold lin3f10_guard.rOK;clear - Mg;lia].
 - replace (S m-1) with m by (clear;lia). exact (lin3x12_line.zero_line ka 0 d2 _ _ _ K7 (proj1 Two) El Ek Ep B (lin3x12_line.line_two ka K7) N2).
 - unfold thirdDate. clear - Big K. lia.
Qed.
(* row two, old numbers *)
Theorem two_old : lin3xe5_rows.cutNum1 ka 0 (dt2 h2x q2) m ->
 (tollL (dP d2)<=rowPrice d2 amK (dt2 h2x q2))%Z /\ rowLink d2 amK (thirdDate h2x+q2) (S m) (cutFields d2 amK h2x q2) (fun _=>cutFront q2).
Proof.
 intro N. split;[exact (lin3xg2_rows.toll_two n m h2x q2 K Lim N)|]. intros mg fr Mg. left. eapply lin3xk4_kind.guard_two;eassumption.
Qed.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Hcap : (Z.of_nat ka<=1072000000)%Z.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis Gz : growthZ (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)).
Hypothesis Toll2 : (tollL (dP d2)<=rowPrice d2 amK (dt2 h2x q2))%Z.
Hypothesis Link2 : rowLink d2 amK (thirdDate h2x+q2) (S m) (cutFields d2 amK h2x q2) (fun _=>cutFront q2).
Variable ff : nat->lin3f27_link.front->lin3f27_link.front.
Hypothesis Kd : forall j,j<=M -> kindL j (ff j).
Lemma link_of mg d r u mm v f g : Pnx (dP d)+39+rowGrow d r u mm+4<=lin3e714_train.limit (dP d) ->
 lin3x12_guard.freeG mg d r u mm v f g \/ lin3x14_guard.free2G mg d r u mm v f g \/ lin3xt0_tall.linkAt mg (d,r,u,mm,v) f g -> lin3xt0_tall.linkAt mg (d,r,u,mm,v) f g.
Proof.
 intros W [G|[G|G]];[| |exact G];apply lin3xt0_tall.free_link;[exact (lin3x14_guard.free_two _ _ _ _ _ _ _ _ W G)|exact G].
Qed.
Lemma links_words a : forall i mg fr P, i+a=S M -> P=dP (ds i) -> (1<=mg)%Z -> (mg+Z.of_nat a<=1073000000)%Z ->
 lin3xt0_tall.linksAt mg P (fr,3) (wordC n h2x Hf qf i a) (lin3xg2_free.frontsG ff i a fr).
Proof.
 induction a as [|a IH];intros i mg fr P Ei EP M1 M2;[exact I|].
 assert (JM:i<=M) by (clear - Ei;lia). assert (Mg:(1<=mg<=1073000000)%Z) by (clear - M1 M2;lia).
 cbn [wordC lin3xg2_free.frontsG]. cbv zeta. unfold cutRow at 1. cbn [lin3xt0_tall.linksAt].
 split;[exact (eq_sym EP)|]. split.
 - apply link_of;[|exact (proj2 (Kd i JM) mg fr Mg)].
   eapply lin3xg2_free.win_row;try eassumption. refine (lin3xg2_free.grow_in _ _ _ _ (cutFields (ds i) (bT i) (Hf i) (qf i)) _ _). right. exact (lin3xg2_free.word_in n h2x Hf qf (S M) 0 i ltac:(clear - JM;lia)).
 - destruct a as [|a];[exact I|]. rewrite EP. apply IH;[clear - Ei;lia|exact (size n K i ltac:(clear - Ei EM K;lia))|clear - M1;lia|clear - M2;lia].
Qed.
Theorem links_all f0 : lin3xt0_tall.linksAt 10 (Pnx (upperP ka)) (f0,3) (lin3ex6u_y01h_free.allRows n M m h2x q2 Hf qf) (allFrontsG ff M q2).
Proof.
 unfold lin3ex6u_y01h_free.allRows,allFrontsG,lin3ex6u_y01h_free.twoR. cbn [lin3xt0_tall.linksAt]. split;[exact (eq_sym (below_two n))|]. split.
 - apply link_of;[|exact (Link2 10%Z f0 ltac:(clear;lia))]. eapply lin3xg2_free.window;try eassumption.
   + rewrite <-(below_two n). unfold Pnx. generalize (upperP ka). clear. intros. lia.
   + rewrite <-(proj1 (chain_two n K) : dP (ds 0)=Pnx (dP d2)). pose proof (lin3xg2_free.high_row n M K EM M 0 eq_refl) as H. unfold Pnx in H. clear - H. lia.
   + apply (lin3xg2_free.grow_in _ _ _ _ (cutFields d2 amK h2x q2)). left. reflexivity.
 - rewrite (below_two n). apply links_words;[reflexivity|exact (eq_sym (proj1 (chain_two n K)))|clear;lia|clear - EM Hcap;lia].
Qed.
(* INTERFACE, rows as a whole: lin3xg2_kind.rowsFact with links in place of guards *)
Definition rowsLinked (N m CR QE:nat) : Prop := exists lc lt qs hc P g ws all fs,
 lin3xg2_call.midOrbitG N m 80 lc lt qs hc P g ws /\ (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) /\ length all=N /\
 rowsGrow all+rowGrow (lin3e257_measured.lowD (level N) 3) (@lin3h15_e504_hist.due true (level N) 0) CR (S QE)<=8*dP (profile (level N) (N-2)) /\
 (forall f0,lin3xt0_tall.linksAt 10 (Pnx (upperP (level N))) (f0,3) all fs) /\ (forall f0,List.last fs f0=(lin3f27_link.F1,3)).
Theorem rows_linked : lastG ff 0 (S M) (cutFront q2)=lin3f27_link.F1 -> rowsLinked n m CR QE.
Proof.
 intro Fr. do 7 eexists. exists (lin3ex6u_y01h_free.allRows n M m h2x q2 Hf qf),(allFrontsG ff M q2). split;[|split;[|split;[|split;[|split]]]].
 - eapply orbit_all;try eassumption. exact (fun j J=>proj1 (Kd j (Nat.le_trans _ _ _ J (Nat.lt_le_incl _ _ (proj2 (proj2 Ch))))) J).
 - eapply shape_all;eassumption.
 - rewrite count_all. clear - EM. unfold level in EM. lia.
 - replace (n-2) with M by (clear - EM;unfold level in EM;lia). eapply grow_all;eassumption.
 - exact links_all.
 - intro f0. rewrite last_all,Fr. reflexivity.
Qed.
End Kinds.
