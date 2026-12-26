(* lin3xx9_root (stage lin3xx9, by hand): THE LINE'S ROOT WHOSE CLIMBER PAYS ONLY AT THE EXTRA MARKER: C odd, no payment on the old markers, toll <= price of marker j = (C+1)/2 at date C.
   Same visit as the pinch and fold law lin3xs4_roots.extra_law: one climb past all j markers, one paid unit put under them, the root row starts at S C with j markers.
   extra_end    : the paid unit's rest is in the reader's range at every size (two-adic distance of the price from the toll, as for a row's own markers)
   extra_refusal: the way from the date C to the refusal, the paid unit below the j markers
   foot_paid    : the register reads the j markers' passes, the paid unit and the slot (lin3xx9_read.row_afterPh); growth: rowGrow at S C plus P+2, which is rowGrow at C
   law_extra    : lin3xx9_sweep.rootLawG (P+2) at CR = S C, for C = 1 and 3 mod 4.
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_inv lin3e9_unit lin3e38_lvl lin3e38_sz lin3e39_inst lin3e111_marg lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e525_tick lin3e558_quiet lin3e570_row lin3e573_order lin3e594_pass lin3e594_prefix lin3e659_bound lin3e661_place lin3e664_prefix lin3e664_solid lin3e665_align lin3e669_align lin3e669_place lin3e672_lean lin3e675_zero lin3e695_base lin3e714_train lin3e716_iter lin3e716_rear lin3e717_cap lin3e717_paid lin3e725_tag lin3e726_digits lin3e729_slots lin3f27_fold lin3f27_link lin3f57_clear lin3h05_origin lin3h07_all lin3h07_young lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_plan lin3h17_e546_gate lin3h68_root lin3h70_root lin3h78_wide lin3h90_root lin3h92_meter lin3h92_walk lin3h95_root lin3h95_scale lin3i42_link lin3w09_root lin3x03_budget lin3x03_mid lin3x03_root lin3x03_site lin3x08_ready lin3x08_tick lin3x10_root lin3x32_line lin3xb4_cap lin3xs6_z_i42_link lin3xs6_z_v13_link lin3xs6_z_x07_lend lin3xs6_z_x11_rowm lin3xs6_z_x17_rootq lin3xs6_z_x32_rootp lin3xs6_z_x47_link lin3ya7_exit lin3ya7_step lin3ya7_roots lin3xx9_sweep lin3f27_link lin3e35_kap lin3f62_scale lin3e657_gap lin3e318_three lin3e123_tg lin3e93_sweep lin3e38_k2 lin3e530_ledger lin3e544_head lin3e323_land lin3e38_sz lin3e505_clock lin3e323_base lin3e34_tr lin3x08_root lin3x08_plug lin3x47_link lin3b1_jump lin3xx9_read.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation intact := lin3e664_solid.intact.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation limit := lin3e714_train.limit.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Opaque lin3e227_relay.balanceAt.
Definition extraAt (n C:nat) : Prop :=
 lin3h68_root.firstOverL true (level n) C /\ C mod 2=1 /\ ~lin3h68_root.rootFirstL true (level n) C /\
 (tollL (upn n)<=valueAt (d0 n) (r0 n) C (markerAt 2 C))%Z /\ S C<lastTurnL (level n).
Section Marks.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (upperP (level n)).
Local Notation j := (markerAt 2 C).
Local Notation x := (valueAt (d0 n) (r0 n) C (markerAt 2 C)).
Hypothesis K : 7<=k.
Hypothesis E : extraAt n C.
Lemma ov : lin3h68_root.firstOverL true k C. Proof. exact (proj1 E). Qed.
Lemma mark_half : j=S (C/2) /\ C=2*(C/2)+1 /\ S C/2=j.
Proof.
 pose proof (proj1 (proj2 E)) as O. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite O in D.
 assert (A:(C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique (C+1) 2 (S (C/2)) 0);lia).
 unfold lin3e259_index.markerAt. split;[exact A|]. split;[exact D|]. rewrite <-Nat.add_1_r. reflexivity.
Qed.
Lemma low_at : (valueAt (d0 n) (r0 n) C (C/2)<=AP P)%Z.
Proof.
 pose proof (proj1 (proj2 E)) as O. pose proof (proj1 (proj2 (proj2 E))) as N. apply Z.nlt_ge. intro H. apply N. right. split;[exact O|exact H].
Qed.
Lemma low_all i : i<j -> (valueAt (d0 n) (r0 n) C i<=AP P)%Z.
Proof.
 intro I. destruct mark_half as (J & Cc & _). destruct (lin3h70_root.bottom_readyL true k K) as [V _]. pose proof V as (D & _ & Cap & _).
 exact (Z.le_trans _ _ _ (lin3e573_order.mark_order (d0 n) (r0 n) C i C (C/2) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) low_at).
Qed.
Lemma floors i : i<=C -> (dlo (d0 n)<=valueAt (d0 n) (r0 n) C i)%Z.
Proof. intro I. exact (lin3e669_align.floor_value _ _ C i (proj1 (lin3h70_root.bottom_readyL true k K)) I). Qed.
Lemma marks_ok : intact (d0 n) (r0 n) (S C) j /\ lin3e594_pass.paidSteps (d0 n) (r0 n) C j.
Proof.
 destruct mark_half as (J & Cc & _). destruct (lin3h70_root.bottom_readyL true k K) as [V _]. pose proof V as (D & _).
 assert (Of:forall i,i<j -> (dlo (d0 n)<=valueAt (d0 n) (r0 n) C i<=AP (dP (d0 n)))%Z).
 { intros i I. exact (conj (floors i ltac:(lia)) (low_all i I)). }
 split.
 - unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   exact (proj2 (proj2 (proj2 (proj2 (lin3e323_land.bottom_ledger k 3 ltac:(lia))))) _ (Of i ltac:(lia))).
 - intros i I. split.
   + exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (Of i I))).
   + exact (lin3x08_tick.bottom_landL true k C C i K ov (le_n _) ltac:(lia) (Of i I)).
Qed.
End Marks.
Section End_.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (upperP (level n)).
Hypothesis K : 7<=k.
Hypothesis E : extraAt n C.
Hypothesis Big : 2*(8*k+64)<=C.
Theorem extra_end y : y<=limit P -> lin3e717_paid.endBounds P y (Z.to_N (valueAt (d0 n) (r0 n) C (markerAt 2 C)-tollL P)).
Proof.
 intro Y. destruct (mark_half n C K E) as (J & Cc & _). set (j:=markerAt 2 C) in *. set (x:=valueAt (d0 n) (r0 n) C j).
 pose proof (proj1 (proj2 (proj2 (proj2 E)))) as T. fold j x in T.
 pose proof (lin3xb4_cap.plain_rootL k K) as Pl. destruct (lin3h70_root.bottom_readyL true k K) as [V Rap]. pose proof V as (D & _).
 destruct (lin3f62_scale.exponent_room k K) as [Cap _].
 assert (Dv:(4|dlam (d0 n))%Z) by (exists 17079353344%Z;reflexivity).
 assert (Ap:8*k+64<=P) by (change P with (lin3e38_lvl.PL k 1);cbn [lin3e38_lvl.PL];unfold Pnx,lin3e35_kap.PK,lin3e35_kap.PbK in *;lia).
 destruct (lin3e726_digits.clock_digits (d0 n) (r0 n) (lin3e38_k2.c2z k) (lin3e35_kap.PbK k) j (8*k+64) C D Dv
   (fun t H=>lin3h95_scale.root_residue k t ltac:(lia) H) ltac:(lia) Cap) as [w W]. fold x in W.
 pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as L. change (lin3e38_sz.RegSz P) in L.
 destruct (lin3e39_inst.pow4_div (8*k+64) P Ap) as [b Bq]. pose proof (lin3e38_sz.L_A P L) as G.
 assert (Sc:(192*lin3e111_marg.BQ y+Z.abs (9*Z.of_nat P+20+3*lin3e38_k2.c2z k)<=4^Z.of_nat (8*k+64))%Z) by exact (lin3h95_scale.root_scale_ok k K y Y).
 assert (Cl:(64*lin3e111_marg.BQ y<=x-tollL P)%Z).
 { unfold lin3e227_upper.tollL in *. rewrite (lin3e38_sz.UK_R P L) in *. set (M:=(4^Z.of_nat (8*k+64))%Z) in *.
   assert (E1:(3*(8*Z.of_N (lin3b1_jump.LpN P)-3*Z.of_nat P-4-x)=(32*b-3*w)*M-(9*Z.of_nat P+20+3*lin3e38_k2.c2z k))%Z) by lia.
   set (z:=(32*b-3*w)%Z) in *. assert (M0:(0<=M)%Z) by (unfold M;apply Z.pow_nonneg;lia). pose proof (lin3e123_tg.BQ_ge y) as B0.
   destruct (Z_lt_ge_dec z 0) as [Zn|Zn].
   - pose proof (Z.mul_le_mono_nonneg_r z (-1) M ltac:(lia) ltac:(lia)). lia.
   - assert (Nz:z<>0%Z) by (intro Nz;rewrite Nz in E1;lia). pose proof (Z.mul_le_mono_nonneg_r 1 z M ltac:(lia) ltac:(lia)). lia. }
 pose proof (lin3e123_tg.BQ_ge y) as B0. apply lin3e717_paid.end_form.
 - pose proof (lin3e717_cap.mark_across (d0 n) (r0 n) C (C/2) D ltac:(lia)) as Ma. rewrite <-J in Ma. fold x in Ma.
   pose proof (low_at n C E) as La. pose proof (lin3e669_align.floor_value _ _ (C-1) (C/2) V ltac:(lia)) as Fl. pose proof (proj1 (proj2 (proj2 (proj2 D)))) as D0.
   rewrite (lin3e38_sz.AP_R _ L) in La. unfold lin3e227_upper.tollL in *. rewrite (lin3e38_sz.UK_R P L) in *. rewrite lin3e93_sweep.p4_eq. lia.
 - pose proof (lin3e725_tag.plain_digit _ _ C j Pl ltac:(lia)) as Dg. fold x in Dg. pose proof (lin3e717_paid.toll_digit k K) as F. lia.
Qed.
End End_.
(* the growth at S C plus the paid unit is the growth at C *)
Lemma grow_one n C mm : C mod 2=1 -> S C<mm -> lin3f27_link.rowGrow (d0 n) (r0 n) (S C) mm+(upn n+2)=lin3f27_link.rowGrow (d0 n) (r0 n) C mm.
Proof.
 intros O L. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite O in D.
 assert (H:S C/2=S (C/2)) by (symmetry;apply (Nat.div_unique (S C) 2 (S (C/2)) 0);lia).
 unfold lin3f27_link.rowGrow. rewrite H. change (dP (d0 n)) with (upn n).
 remember (mm-S C) as t eqn:Et. replace (mm-C) with (S t) by lia. destruct t as [|t];[exfalso;lia|]. cbn [lin3e716_iter.savedCount].
 replace (C+S t) with (S C+t) by lia. clear. lia.
Qed.
Definition Brx (n C:nat) (v:lin3e257_budget.fields) (X:list run) : list run := lin3e716_rear.paidRear (d0 n) (r0 n) C (markerAt 2 C) (slotRuns (upn n) v X).
Theorem ready_extra n C : 7<=level n -> extraAt n C -> lin3ya7_exit.readyAt n (S C) (markerAt 2 C).
Proof.
 intros K E. destruct (mark_half n C K E) as (J & Cc & _).
 assert (M:markerAt 2 (S C)=markerAt 2 C).
 { rewrite J. unfold lin3e259_index.markerAt. symmetry. apply (Nat.div_unique (S C+1) 2 (S (C/2)) 1);lia. }
 rewrite <-M. exact (lin3x08_ready.ready_after n C K (proj1 E) (proj1 (proj2 E)) (proj2 (proj2 (proj2 (proj2 E))))).
Qed.
Theorem extra_refusal n C v (FbN:N) (T:list run) (post:list lev) (c:Q*tape) ws X : 7<=level n -> extraAt n C ->
 lin3e505_clock.ordinary C v -> intact (d0 n) (r0 n) C (markerAt 2 C) ->
 freeAtT n FbN T C (@lin3h15_e505_step.line true (level n) C v post) c -> runsZ (Pnx (upn n)) post T=rowsRuns ws X ->
 exists dst,c -[tm]->+ dst /\ lin3ya7_exit.refusedAt n (S C) (markerAt 2 C) (Brx n C v (rowsRuns ws X)) FbN dst.
Proof.
 intros K E O So Far W0. destruct (mark_half n C K E) as (J & Cc & _). set (j:=markerAt 2 C) in *. set (B:=slotRuns (upn n) v (rowsRuns ws X)).
 destruct (marks_ok n C K E) as (New & Steps). fold j in New,Steps. destruct (lin3h70_root.bottom_readyL true (level n) K) as [V Rap]. pose proof V as (D & _).
 pose proof (ready_extra n C K E) as RR. fold j in RR. pose proof RR as (Early & Keep & Late).
 assert (C0:0<C) by lia.
 assert (FD:lin3h05_origin.first_dateO true (level n)<=C) by exact (lin3x03_site.date_early n C K (proj1 (proj1 E)) (proj2 (proj1 E))).
 assert (W:lin3e594_prefix.saved (d0 n) (r0 n) C j=@lin3h15_e504_class.writes true (level n) C j) by (apply lin3h90_root.bottom_writesL;[clear - K;lia|exact C0]).
 assert (Old:runsZ (upn n) (@lin3h15_e505_step.line true (level n) C v post) T=trailRuns (lin3e594_prefix.passGaps (d0 n) (r0 n) C j) B).
 { unfold B. rewrite <-W0. revert O. destruct v as [[[mm G] a] b]. intro O. pose proof (proj2 O) as Y. change (mm=j) in Y. subst mm.
   unfold lin3e594_prefix.passGaps. rewrite W. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame,lin3e729_slots.slotRuns.
   cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 pose proof (lin3x08_tick.goes_walk _ _ _ _ B (lin3e669_place.install_any (d0 n) (r0 n) C j D So ltac:(lia) Steps (proj1 (proj2 (proj2 (proj2 E)))))) as Act.
 assert (Fr1:freeAtT n FbN B C [(lin3e594_prefix.passGaps (d0 n) (r0 n) C j,None,None)] c).
 { refine (lin3x03_site.free_split n FbN T C _ c _ _ Far _). rewrite Old. reflexivity. }
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia). rewrite (@lin3h15_e525_plan.amount_at true) in Act. rewrite <-lin3h07_all.free_true in Fr1.
 destruct (lin3h92_walk.walk_budgetO true n FbN B C _ c B _ FD (lin3x03_budget.budget_beforeU n C K ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Fr1 Act) as (c1 & R1 & F1).
 rewrite lin3h07_all.free_true in F1. pose proof (lin3e716_rear.keep_paid (d0 n) (r0 n) C j B New) as Kp.
 pose proof (lin3x10_root.ready_any n C K (proj1 E) Late) as RA.
 destruct (lin3e716_iter.run_kept (lin3x10_root.onDate n C FbN) (d0 n) (r0 n) (S C) j _ _ c1 _ (lastTurnL (level n)) (lastTurnL (level n)-S C)
   (lin3x10_root.date_split n C FbN) (lin3x10_root.date_walks n C K RA FbN) V Rap
   (lin3e695_base.root_lined (level n) K) Keep (conj (le_n _) F1) Kp ltac:(clear - Late;lia)) as (T' & w' & dst & Run & [_ At] & [I Wd]).
 replace (S C+(lastTurnL (level n)-S C)) with (lastTurnL (level n)) in At,I,Wd by (clear - Late;lia).
 assert (LC:lin3e716_iter.savedCount (d0 n) (r0 n) (S C) j (lastTurnL (level n)-S C)=lin3e659_bound.wideMarker (d0 n) (r0 n) (lastTurnL (level n)-1)).
 { remember (lastTurnL (level n)-S C) as i eqn:Ei. destruct i as [|i];[exfalso;clear - Ei Late;lia|]. cbn [lin3e716_iter.savedCount]. f_equal. clear - Ei. lia. }
 rewrite LC in I,Wd. exists dst. split;[exact (progress_evstep_trans _ _ _ _ R1 Run)|]. exists T',w'. exact (conj At (conj I Wd)).
Qed.
Theorem foot_paid n C v : 7<=level n -> extraAt n C -> 2*(8*level n+64)<=C -> lin3i42_link.botOKG (upn n) (lin3f27_link.FE,3) v ->
 lin3xx9_sweep.rootFootG (upn n+2) n (S C) (markerAt 2 C) (Brx n C v) (lin3i42_link.botG (lin3f27_link.FE,3) v).
Proof.
 intros K E Big Sl mm fr lo hi q s Um Nf G Q F. destruct (mark_half n C K E) as (J & Cc & Hs). pose proof (extra_end n C K E Big) as En.
 assert (Gv:lin3xs6_z_v13_link.rowGuardV 9 (d0 n) (r0 n) (S C) (markerAt 2 C) mm v (fr,3) lo (hi+(upn n)+2)).
 { rewrite <-Nat.add_assoc. destruct G as (R0 & R1 & L & Ok & Gd & Pf & Ga & Gb & Lo & Hi). unfold lin3xs6_z_v13_link.rowGuardV. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[exact L|]. split;[exact Ok|]. split;[exact Gd|]. split;[exact Pf|]. split;[exact Ga|]. split;[exact Gb|].
   split;[|exact (conj Lo Hi)]. remember (mm-S C) as t eqn:Et. destruct t as [|t];[exfalso;clear - Et Um;lia|exact Sl]. }
 destruct (lin3xx9_read.row_afterPh 9 (d0 n) (r0 n) (S C) (markerAt 2 C) mm v _ fr lo hi q s Gv En Um ltac:(rewrite Hs;lia) Q Nf F) as (obj & len & e & q' & Run & M & A & B & L & Dn).
 exists obj,len,e,q'. split;[exact Run|]. split;[exact M|]. split;[exact A|]. split;[|split;[exact L|exact Dn]].
 revert B. unfold lin3x47_link.growP,lin3f27_link.rowGrow. rewrite Hs. change (dP (d0 n)) with (upn n). clear. lia.
Qed.
Theorem law_extra n m t0 : t0=1 \/ t0=3 -> 7<=level n -> level n<=16*m+43 -> let C:=lin3x03_mid.cutDate m t0 in extraAt n C -> 2*(8*level n+64)<=C ->
 (forall Q,Q<C -> lin3h05_origin.roomAtO true n Q) ->
 exists f,lin3xx9_sweep.rootLawG (upn n+2) n m (S C) (markerAt 2 C) (Brx n C (lin3x03_mid.cutRow n m t0)) (f,3).
Proof.
 intros T K HD C E Big Room. destruct (mark_half n C K E) as (J & Cc & Hs). assert (T3:t0<=3) by (clear - T;lia).
 assert (Lm:forall Q,Q<C -> @lin3h17_e546_gate.rootLimit true (level n) Q) by exact (proj1 (proj1 E)).
 assert (Sl:exists f,lin3i42_link.botOKG (upn n) (lin3f27_link.FE,3) (lin3x03_mid.cutRow n m t0) /\ lin3xs6_z_x07_lend.frontV (lin3x03_mid.cutRow n m t0)=(f,3)).
 { unfold C,lin3x03_mid.cutDate in Lm. destruct T as [->| ->];eexists;[apply (lin3xs6_z_x32_rootp.root_slot n m K)|apply (lin3xs6_z_x17_rootq.root_slot n m K)];intros Q H;apply Lm;clear - H;lia. }
 destruct Sl as (f & Sl & Fr). exists f. split;[exact (ready_extra n C K E)|]. split;[rewrite Hs;clear;lia|]. split.
 { apply (lin3ya7_roots.tags_first n C _ K);[lia|]. exact (low_all n C K E). }
 split.
 - intros FbN ws X c (T1 & post1 & Fre & Y & W2). destruct (lin3x03_root.root_quietC n m t0 T3 HD K Lm Room FbN T1 post1 c Y Fre) as (c3 & Run3 & (Far & O & _ & So)).
   assert (I0:intact (d0 n) (r0 n) C (markerAt 2 C)).
   { unfold lin3e664_solid.intact. rewrite lin3h90_root.bottom_writesL;[exact So|clear - K;lia|clear - Cc;lia]. }
   destruct (extra_refusal n C _ FbN T1 post1 c3 ws X K E O I0 Far W2) as (dst & Run4 & At).
   exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (progress_evstep _ _ _ Run4))|exact At].
 - rewrite <-Fr. exact (foot_paid n C _ K E Big Sl).
Qed.
