(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e122_to_i44_rear e137_to_e293_walk e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact
 e270_to_e615_leaf e318_to_i23_rows e331_to_e709_stage e39_to_w48_pow e415_to_e415_join e445_to_i49_final e478_to_e478_gen e494_to_h10_route
 e495_to_e498_short e556_to_i44_tape e573_to_e601_four e623_to_w03_size e726_to_xu2_inst e768_to_ya5_kstop e83_to_e105_model e9_to_e16_pi ex4_to_xp0_read
 exg_to_xv1_date exv_to_exv_law exv_to_zg_exit f01_to_xw2_walk f10_to_f10_stage h90_to_h90_root h95_to_xx3_read i38_to_x03_budget v06_to_x47_face.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation FV := lin3f27_link.FV.
Local Notation FE := lin3f27_link.FE.

Module lin3xw5_facts.
(* Numbers of the line's last turn, for every level 1 mod 4 from 9 up. A = 2^pK k, Q = lastTurnL k, y = measuredL k Q, w = 266864896 y (= 1021*256*1021
   y).
   turn_lineL : A <= 160 w, and 160 w < A one turn earlier.
   date_line : first_dateO true k <= Q.
   y_pos : 0 < y.
   kept_at_last : marker 0 of a root row is at most AP at date Q.
   fee_next : it is at most 64 p4 above the toll at date Q+1 when 5 w <= A. *)
Import lin3e83_law lin3e221_loop lin3h92_meter.
Local Open Scope Z_scope.
Local Notation Q k := (lastTurnL k).
Local Notation Y k := (measuredL k (lastTurnL k)).
Local Notation lam2 := lin3e27_geo.lam2.
Local Notation upk k := (lin3e223_place.upperP k).
(* price of marker 0 of a root row at a date, on the line *)
Definition mark0 (k u:nat) : Z := lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) u 0.
Local Opaque Yq pK lin3e35_kap.P0K lastTurnL lin3e699_guard.lastTurn.
Lemma measured_eq k q : lin3e699_pin.measured k q=16336*measuredL k q.
Proof.
 unfold lin3e699_pin.measured,measuredL. assert (E:Yq k 20 5=16336*Yq k 17 4).
 { Local Transparent Yq. unfold Yq.
rewrite !p2_pow. change (4*Z.of_nat 20-6-8*Z.of_nat (5-2)) with 50. change (4*Z.of_nat 17-6-8*Z.of_nat (4-2)) with 46.
   change (Z.of_nat (5-2)) with 3. change (Z.of_nat (4-2)) with 2. change (2^50) with (16*2^46). change (1021^3) with (1021*1021^2). ring. }
 rewrite E. ring.
Qed.
Lemma yq_line k : (7<=k)%nat -> 0<Yq k 17 4.
Proof.
 intro K. pose proof (lin3w13_rootg.yq_pos k ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K)))) as P. pose proof (measured_eq k 0) as E. unfold lin3e699_pin.measured,measuredL in E. change (Z.of_nat (0+2)) with 2 in E.
 assert (L:0<lam2^2) by (vm_compute;reflexivity). apply (Z.mul_pos_cancel_r _ (lam2^2) L). rewrite Z.mul_assoc in E.
 apply (Z.mul_pos_cancel_l 16336 _ eq_refl). rewrite Z.mul_assoc,<-E. apply Z.mul_pos_pos;assumption.
Qed.
Lemma meas_pos k q : (7<=k)%nat -> 0<measuredL k q.
Proof. intro K. unfold measuredL. apply Z.mul_pos_pos;[exact (yq_line k K)|]. apply Z.pow_pos_nonneg;[reflexivity|lia]. Qed.
Lemma y_pos k : (7<=k)%nat -> 0<Y k.
Proof. exact (meas_pos k _). Qed.
Lemma scale_pos k : 0<2^pK k.
Proof. exact (lin3xv1_date.pow_pos k). Qed.
Lemma ok_regular k q : (7<=k)%nat -> lin3e699_guard.turnsOK k q=true -> turnsOKL k q=true.
Proof.
 intros K H. unfold lin3e699_guard.turnsOK in H. unfold turnsOKL. apply Z.ltb_lt in H. apply Z.ltb_lt.
 pose proof (measured_eq k q) as E. unfold lin3e699_pin.measured in E.
 unfold lin3e699_guard.charge in H. unfold chargeL.
 replace (160*1021*256*1021*Yq k 20 5*lam2^Z.of_nat (q+2)) with (160*1021*256*1021*(Yq k 20 5*lam2^Z.of_nat (q+2))) in H by ring. rewrite E in H. lia.
Qed.
Local Transparent lastTurnL.
Lemma boundL k : (lastTurnL k<=lin3e35_kap.P0K k)%nat /\ (lastTurnL k=lin3e35_kap.P0K k \/ turnsOKL k (lastTurnL k)=false) /\ forall i,(i<lastTurnL k)%nat -> turnsOKL k i=true.
Proof. exact (lin3e653_find.boundary_spec (turnsOKL k) (lin3e35_kap.P0K k)). Qed.
Local Opaque lastTurnL.
Lemma turn_stop k : turnsOKL k (Q k)=false.
Proof.
 destruct (boundL k) as (_ & [E|E] & _);[|exact E]. destruct (turnsOKL k (Q k)) eqn:T;[|reflexivity]. pose proof (lin3i38_budget.charge_lateL _ _ T). lia.
Qed.
Lemma past_regular k : (7<=k)%nat -> (lin3e699_guard.lastTurn k<=Q k)%nat.
Proof.
 intro K. destruct (Nat.le_gt_cases (lin3e699_guard.lastTurn k) (Q k)) as [H|H];[exact H|exfalso].
 pose proof (ok_regular k _ K (proj2 (proj2 (lin3e699_bound.turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K))) _ H)) as T. rewrite (turn_stop k) in T. discriminate T.
Qed.
(* the last turn is late: Q > 2(8k+64) *)
Lemma turn_late k : (8<=k)%nat -> (2*(8*k+64)<Q k)%nat.
Proof.
 intro K. assert (E:level (k-7+3)=(k-7+7)%nat) by (unfold level;lia). pose proof (lin3x05_shape.root_big _ _ E) as B. replace (level (k-7+3)) with k in B by (unfold level;lia).
 pose proof (lin3xv1_date.root_before_stop k ltac:(lia)). pose proof (past_regular k ltac:(lia)). lia.
Qed.
Theorem date_line k : (8<=k)%nat -> (lin3h05_origin.first_dateO true k<=Q k)%nat.
Proof. intro K. pose proof (turn_late k K) as L. apply lin3h05_origin.correct_dateO. cbn [lin3e368_origin.origin]. left. lia. Qed.
Theorem turn_lineL k : (8<=k)%nat -> 2^pK k<=160*(266864896*Y k) /\ 160*(266864896*measuredL k (Q k-1))<2^pK k.
Proof.
 intro K. split.
 - pose proof (turn_stop k) as T. unfold turnsOKL,chargeL in T. apply Z.ltb_ge in T. revert T. generalize (Y k). intros. lia.
 - pose proof (turn_late k K) as L. pose proof (proj2 (proj2 (boundL k)) (Q k-1)%nat ltac:(lia)) as T. unfold turnsOKL,chargeL in T. apply Z.ltb_lt in T. revert T. generalize (measuredL k (Q k-1)). intros. lia.
Qed.
Lemma scale_nine k : (9<=k)%nat -> 64<=pK k.
Proof.
 intro K. pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as A.
Local Transparent pK.
change (pK k) with (Z.of_nat (lin3e35_kap.P0K k)).
Local Opaque pK.
lia.
Qed.
(* one reading of zero_sharp in the measured integer *)
Lemma kept_by k q : (9<=k)%nat -> 2026*(266864896*measuredL k q)<=100*2^pK k -> mark0 k (S q)<=lin3e9_unit.AP (upk k).
Proof.
 intros K H. unfold mark0. apply (lin3x14_root.zero_sharp k (S q) ltac:(lia)).
 - rewrite lin3y01g_num.base_form,<-lin3y01g_num.scale_ok. apply Z.pow_le_mono_r;[reflexivity|]. pose proof (scale_nine k K). lia.
 - rewrite lin3y01g_num.base_form,<-lin3y01g_num.scale_ok. unfold lin3h98_mass.seedHi.
   pose proof (measured_eq k q) as E. unfold lin3e699_pin.measured in E.
   replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) in E by lia. rewrite Z.pow_succ_r in E by lia.
   pose proof (meas_pos k q ltac:(lia)) as P.
   assert (L0:0<lam2) by (vm_compute;reflexivity).
   apply (Z.mul_le_mono_pos_l _ _ lam2 L0).
   replace (lam2*(lam2^Z.of_nat (S q)*(lin3h78_sharp.mHi*(17*Yq k 20 5*9601)))) with ((lin3h78_sharp.mHi*17*9601)*(Yq k 20 5*(lam2*lam2^Z.of_nat (S q)))) by ring. rewrite E.
   assert (N:100*(lin3h78_sharp.mHi*17*9601*16336)<=(lam2*(lam2-1)*8283750*16336)*(2026*266864896)) by (vm_compute;discriminate).
   replace (lam2*((lam2-1)*8283750*16336*2^pK k)) with ((lam2*(lam2-1)*8283750*16336)*2^pK k) by ring.
   replace (lin3h78_sharp.mHi*17*9601*(16336*measuredL k q)) with (lin3h78_sharp.mHi*17*9601*16336*measuredL k q) by ring.
   set (c1:=lin3h78_sharp.mHi*17*9601*16336) in *. set (c2:=lam2*(lam2-1)*8283750*16336) in *.
   assert (C2:0<=c2) by (vm_compute;discriminate). clearbody c1 c2. clear E.
   set (y:=measuredL k q) in *. set (a:=2^pK k) in *. clearbody y a.
   apply (Z.mul_le_mono_pos_l _ _ 100 eq_refl).
   apply (Z.le_trans _ (c2*(2026*266864896)*y)).
   + replace (100*(c1*y)) with ((100*c1)*y) by ring. apply Z.mul_le_mono_nonneg_r;[lia|exact N].
   + replace (c2*(2026*266864896)*y) with (c2*(2026*(266864896*y))) by ring. replace (100*(c2*a)) with (c2*(100*a)) by ring. apply Z.mul_le_mono_nonneg_l;[exact C2|exact H].
Qed.
Theorem kept_at_last k : (9<=k)%nat -> mark0 k (Q k)<=lin3e9_unit.AP (upk k).
Proof.
 intro K. pose proof (turn_late k ltac:(lia)) as L. pose proof (proj2 (turn_lineL k ltac:(lia))) as B.
 pose proof (kept_by k (Q k-1)%nat K) as H. replace (S (Q k-1)) with (Q k) in H by lia. apply H. pose proof (meas_pos k (Q k-1) ltac:(lia)) as P. pose proof (scale_pos k) as A.
 revert B P A. generalize (measuredL k (Q k-1)) (2^pK k). clear. intros. lia.
Qed.
Theorem fee_next k : (9<=k)%nat -> 5*(266864896*Y k)<=2^pK k -> mark0 k (S (Q k))-lin3e227_upper.tollL (upk k)<=64*lin3e93_sweep.p4 (upk k).
Proof.
 intros K H. unfold mark0. apply (lin3xb4_cap.fee_capL k (Q k) ltac:(lia) (scale_nine k K)). rewrite measured_eq. pose proof (y_pos k ltac:(lia)) as P. revert H P. generalize (Y k) (2^pK k). clear. intros. lia.
Qed.
End lin3xw5_facts.

Module lin3ya7_step.
(* A single row guard and suffix reader cover immediate and late returns. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3ya7_exit.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
(* One extra turn of width covers every root slot, including the
   longer word left when a contact is missed. *)
Definition rootSlack n := upn n+3.
Definition footConc n CR h (Br:list run->list run) (f:lin3i42_link.gfront) mm q s : Prop :=
 exists obj len e q',lin3i03_meter.StepM s obj len e /\ lin3i42_link.stateG 10 (Pnx (upn n)) f q' e /\
  q<=q'+1 /\ q'<=q+(rowGrow (d0 n) (r0 n) CR mm+rootSlack n) /\ q+(mm-CR)*(upn n+3)<=q'+1 /\
  forall T,den (rearAfter (d0 n) (r0 n) CR h (mm-CR) (Br T)) 0inf=obj (den T 0inf).
(* the foot of the root row, below its passes *)
Definition rootFoot (n CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop := forall mm fr q s,
 CR<mm -> fr<>FV -> lin3h97_row.rowOK (d0 n) (r0 n) CR ->
 lin3v13_scan.guardsV (d0 n) (r0 n) CR h (mm-CR) ->
 Pnx (upn n)+39<=q -> q+(rowGrow (d0 n) (r0 n) CR mm+rootSlack n)+3<=limit (upn n) ->
 lin3i47_metfront.frontR 9 (upn n) fr (q+savedAt n CR h mm) s -> footConc n CR h Br f mm q s.
(* The free suffix is M X on entry, M1 X on refusal. Only the third-turn
   case visits the next row, otherwise the root accepts any suffix unchanged. *)
Definition rootLawOn (n m CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront)
 (M M1:list run->list run) : Prop :=
 readyAt n CR h /\ h<=CR/2+1 /\ lin3e725_tag.pricesFit (d0 n) (r0 n) CR h /\
 (forall FbN X c,lin3w09_root.callEnd n m FbN (M X) c -> exists c1,c -[tm]->* c1 /\ refusedAt n CR h (Br (M1 X)) FbN c1) /\
 rootFoot n CR h Br f.
Definition rootLaw n m CR h Br f := rootLawOn n m CR h Br f (fun X=>X) (fun X=>X).
Section Guard.
Variables (n CR h L:nat).
Local Notation ka := (level n).
Hypothesis K : 5<=ka.
Hypothesis RR : readyAt n CR h.
Hypothesis Tags : lin3e725_tag.pricesFit (d0 n) (r0 n) CR h.
Hypothesis Late : CR<=L.
Hypothesis Last : exitPrice n L.
Hypothesis Big : 2*(8*ka+64)<=CR.
Lemma pl0 : lin3e725_tag.plainRow (d0 n) (r0 n).
Proof. exact (lin3xb4_cap.plain_rootL ka K). Qed.
Theorem guard_any :
 lin3h97_row.rowOK (d0 n) (r0 n) CR /\
 lin3v13_scan.guardsV (d0 n) (r0 n) CR h (S L-CR) /\
 lin3e725_tag.pricesFit (d0 n) (r0 n) (S L) (savedAt n CR h (S L)).
Proof.
 refine (lin3xf5_scan.root_through ka (r0 n) CR h (S L) K Big ltac:(lia) pl0 (proj1 (proj2 RR)) Tags _).
 replace (S L-1) with L by lia. destruct Last as [Zero|Sp];[left|right;exact Sp].
 apply lin3i43_root.pos_wide;[clear - Late Big;lia|exact Zero].
Qed.
End Guard.
(* The root can trade one more initial marker for a smaller final read.
   This covers a returned slot and the two other root rears. *)
Theorem foot_read n CR h Br f gr :
 h<=CR/2+1 -> h+gr<=CR/2+4*upn n+13 ->
 (128<=upn n -> lin3xv7_root.readP 1 9 (upn n) Br f gr) -> rootFoot n CR h Br (f,3).
Proof.
 intros Hh Gr Rd mm fr q s Um Nf Ok Gd L1 H1 (b & F).
 unfold footConc,rootSlack,lin3f27_link.rowGrow in *. unfold savedAt in F.
 change (dP (d0 n)) with (upn n) in *.
 pose proof (proj1 Ok) as L. change (dP (d0 n)) with (upn n) in L.
 remember (mm-CR) as t eqn:Et. assert (T0:0<t) by lia.
 destruct (lin3v13_scan.rewind_read _ _ CR h t 9 fr q b s Br gr (lin3i42_link.stateG 10 (Pnx (upperP (level n))) (f,3)) T0 ltac:(unfold lin3f10_guard.rOK;lia) Ok Nf Gd ltac:(unfold Pnx in L1;lia)
   ltac:(change (dP (lin3e257_measured.lowD (level n) 3)) with (upperP (level n));lia) F) as (o & l & e & q' & Run & M & A & B & D).
 { change (dP (lin3e257_measured.lowD (level n) 3)) with (upperP (level n)). intros e E. exact (lin3v13_scan.at_size _ _ _ _ _ (Rd L (q+t*((upperP (level n))+3)+h) e ltac:(change (Z.to_nat (9-536870912)) with 0;unfold Pnx in *;lia) ltac:(lia) E)). }
 change (dP (lin3e257_measured.lowD (level n) 3)) with (upperP (level n)) in A,B. exists o,l,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
Qed.
(* Only the root may lose a cell. *)
Definition winOK (n z CR mm qe g:nat) : Prop := let T:=topT n z in
 z+(T+39)<=qe /\ 2*T+1<=qe+(mm-CR)*(upn n+3) /\
 qe+g<=16*T /\ qe+g+16<=limit (upn n).
End lin3ya7_step.

Module lin3yb1_own.
(* The line level's own numbers, k = level N = 1 mod 4, k >= 9.
   rootC k   : the root date, the first date whose root row does not fit (lin3h68_root.rootDateL true).
   rootM k   : the root's last call m, rootC = 4m+12+t; rootT k = t <= 3. The theorems own_* : for every such level, the opening, room and limit up to the root, the depth, C + 3 <= lastTurnL, and the sizes of all three endings, for CR = C or C+1. *)
Import lin3e221_loop.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation P0K := lin3e35_kap.P0K.
Local Notation rootLimit := (@lin3h17_e546_gate.rootLimit true).
Definition rootC (k:nat) : nat := lin3h68_root.rootDateL true k.
Definition rootM (k:nat) : nat := (rootC k-12)/4.
Definition rootT (k:nat) : nat := (rootC k-12) mod 4.
Local Opaque lin3h68_root.rootDateL lin3e671_law.rootDate lastTurnL lin3e699_guard.lastTurn P0K.
Theorem own_over k : 7<=k -> lin3h68_root.firstOverL true k (rootC k).
Proof. intro K. exact (lin3h68_root.root_dateL true k ltac:(lia)). Qed.
Section Own.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation C := (rootC (level n)).
Local Notation m := (rootM (level n)).
Local Notation Q := (lastTurnL (level n)).
Local Notation F := (4^(5+z)).
Hypothesis Kz : k=z+7.
Hypothesis K9 : 9<=k.
Lemma own_big : 2*(8*k+64)<=C.
Proof. pose proof (lin3x05_shape.root_big n z Kz). pose proof (lin3h68_root.date_window true k ltac:(lia)). unfold rootC. lia. Qed.
Theorem own_date : C=lin3x03_mid.cutDate m (rootT k) /\ rootT k<=3.
Proof.
 pose proof own_big as B. unfold rootT,rootM,lin3x03_mid.cutDate. pose proof (Nat.div_mod_eq (C-12) 4). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Lemma own_eq : C=4*m+12+rootT k. Proof. pose proof (proj1 own_date) as E. unfold lin3x03_mid.cutDate in E. lia. Qed.
(* sizes in F = 4^(k-2): root 3.31 .. 3.32, last turn 3.40 .. 3.42 *)
Lemma own_band : 331*F<=100*C /\ 100*C<=332*F+100 /\ 340*F<=100*Q /\ 861*Q<=2944*F /\ 3*P0K k+11=368*F /\ 1024*(z+1)<=F.
Proof.
 pose proof (lin3v06_coarse.dates_digits n z Kz) as (D1 & D2 & D3 & D4). cbv zeta in D1,D2,D3,D4.
 pose proof (lin3v06_coarse.level_system n z Kz) as (P1 & P2 & _). cbv zeta in P1,P2.
 pose proof (lin3h68_root.date_window true k ltac:(lia)) as W. fold C in W. pose proof (lin3xw5_facts.past_regular k ltac:(lia)) as L.
 pose proof (lin3v20_room.last_small k ltac:(lia)) as S. change (lin3e83_law.pK k) with (Z.of_nat (P0K k)) in S.
 revert D1 D2 D3 P1 P2 W L S. generalize (lin3e671_law.rootDate k) (lin3e699_guard.lastTurn k) F (P0K k) Q C. clear. intros. lia.
Qed.
Lemma own_early : C+3<=Q.
Proof. pose proof (lin3xv1_date.root_margin10 k ltac:(lia)). pose proof (lin3h68_root.date_window true k ltac:(lia)) as W. fold C in W. pose proof (lin3xw5_facts.past_regular k ltac:(lia)). lia. Qed.
Hypothesis K41 : k mod 4=1.
Theorem own_room q : q<=C -> lin3h05_origin.roomAtO true n q.
Proof.
 intro H. pose proof own_band as (_ & B2 & _ & _ & B5 & B6). pose proof own_early as E. pose proof (lin3v20_room.line_room n K41 ltac:(clear - K9;lia)) as R1. cbv zeta in R1. destruct R1 as (R1 & _).
 apply lin3h18_room.exact_roomO;[(clear - K9;lia)| |(clear - E H R1;lia)]. change (lin3e83_law.pK k) with (Z.of_nat (P0K k)). revert B2 B5 B6 H Kz. generalize F (P0K k) C k. clear. intros. lia.
Qed.
Theorem own_limit q : q<C -> rootLimit k q.
Proof. exact (proj1 (own_over k ltac:(lia)) q). Qed.
(* the count of turns left, e = 0 at the last turn, 2 after a late one *)
Lemma own_turns e : e<=2 -> let u:=lin3h94_tail.turnsLeftO true (S n) (18+e+4*Q) in 160*F<=100*u /\ 100*u<=180*F /\ 1530*F<=100*u+400*Q.
Proof.
 intros E u. pose proof own_band as (_ & _ & B3 & B4 & _ & B6). pose proof (lin3w10_size.cntO_bounds (S n)) as Cn.
 replace (S n+2) with (S (5+z)) in Cn by (unfold level in Kz;lia). rewrite Nat.pow_succ_r' in Cn.
 assert (En:n=z+3 /\ 2<=z) by (unfold level in Kz;unfold level in K9;(clear - K9 Kz;lia)).
 pose proof (lin3y01g_num.turns_at n (18+e+4*Q)) as T. fold u in T.
 clearbody u. revert Cn T B3 B4 B6 E En. generalize (lin3e137_cnt.cntA (S n) true) F Q. clear. intros c F Q Cn T B3 B4 B6 E En.
 specialize (T ltac:(lia)). clear - B3 B4 B6 Cn E En T;lia.
Qed.
Local Notation up := (lin3e223_place.upperP k).
Local Notation T := (lin3e41_tow.dP (lin3e584_row.profile k (S z))).
Local Notation lift := (lin3x07_four.qeLift n).
Local Notation h2 := (S (S (lin3h05_origin.pairsO true Q))).
Local Notation turns h := (lin3h94_tail.turnsLeftO true (S n) h).

(* The late exit moves two turns from the final train into the root.
   All outcomes therefore start within the same interval. *)
Lemma short_offset : lin3x07_short.qeShort n=lift+up+2.
Proof.
 clear Kz z.
 assert (Shift:turns h2=turns (S (S h2))+2).
 { pose proof (lin3x07_four.turns_four n K41 K9) as H.
   unfold lin3h94_tail.turnsLeftO in *. revert H.
   generalize (lin3e137_cnt.cntA (S n) true) (lin3h94_tail.leftCountO true (S n)) h2.
   clear. intros c l h H.
   pose proof (Nat.Div0.mul_div_le (c-2*S (S h)-l) 2).
   replace (c-2*h-l) with (2*2+(c-2*S (S h)-l)) by lia. rewrite Nat.div_add_l by lia. lia. }
 unfold lin3x07_short.qeShort,lin3x07_four.qeLift,lin3e223_place.upperP,lin3e20_zone.Pnx.
 rewrite Shift,Nat.mul_add_distr_r. lia.
Qed.

(* The same price budget as an ordinary stack works already at Q.
   Every actual exit visits the root at least that many times. *)
Theorem own_window CR mm qe g : C<=CR<=S C -> Q<=mm -> lift<=qe<=lift+up+10 ->
 g<=8*T -> lin3ya7_step.winOK n z CR mm qe g.
Proof.
 intros H J E G.
 pose proof own_band as (B1 & B2 & B3 & B4 & B5 & B6).
 pose proof (own_turns 2 ltac:(lia)) as V. cbv zeta in V.
 replace (18+2+4*Q) with (S (S h2)) in V by
   (unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];clear;lia).
 set (u:=turns (S (S h2))) in *.
 assert (A:256*(S z+1)<=F /\ 2*F<=2*P0K k+5 /\ CR<=Q /\ Q<=4*F /\
   F+4<=u /\ 2*F+2<=u+4*(Q-CR) /\ u+4*(S (S Q)-CR)<=3*F).
 { clearbody u. revert B1 B2 B3 B4 B5 B6 H V. generalize F (P0K k) Q C. clear. intros. lia. }
 destruct A as (A1 & A2 & A3 & A4 & A5 & A6 & A7).
 destruct (lin3v05_band.top_facts k z Kz) as (_ & _ & L1 & L2 & _). cbv zeta in L1,L2.
 assert (Qe:u*(2*P0K k+5)<=qe<=u*(2*P0K k+5)+2*Q+16*(2*P0K k+5)+60).
 { unfold lin3x07_four.qeLift,lin3e227_relay.twoExtra,lin3h05_origin.countO in E.
   change (lin3e368_origin.origin true) with 1 in E. fold u in E.
   unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK in E.
   replace (2*P0K k+2+3) with (2*P0K k+5) in E by lia.
   clear - E. lia. }
 pose proof (lin3w11_size.cost F (2*P0K k+5) T up Q CR (S z) u qe A1 A2
   ltac:(unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK;clear;lia)
   ltac:(replace (2*P0K k+5-3) with (2*P0K k+2) by lia;exact L1)
   L2 A3 A4 A5 A6 A7 Qe) as (Lo & Hi & Gain & _).
 pose proof (lin3w03_size.limit_up k z Kz) as Lim.
 pose proof (Nat.mul_le_mono_r (Q-CR) (mm-CR) (up+3) ltac:(lia)) as More.
 unfold lin3ya7_step.winOK. cbv zeta. clear - Lo Hi Gain Lim More G. lia.
Qed.
End Own.
End lin3yb1_own.

Module lin3x32_line.
Local Notation F1 := lin3f27_link.F1.
Definition slotFront (t0:nat) : lin3f27_link.front := match t0 with 0=>FE | 1=>FV | _=>F1 end.
End lin3x32_line.

Module lin3ya7_roots.
(* The root laws of a line level.
   law_slot : any root whose row lies in a slot (dates ready, arrival rootPart, slot, first price tags); instances law_ordinary, law_empty. *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3ya7_step.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Lemma marker_near CR : markerAt 2 CR<=CR/2+1.
Proof. unfold lin3e259_index.markerAt. pose proof (Nat.div_mod CR 2 ltac:(discriminate)). pose proof (Nat.div_mod (CR+1) 2 ltac:(discriminate)). pose proof (Nat.mod_upper_bound CR 2 ltac:(discriminate)). pose proof (Nat.mod_upper_bound (CR+1) 2 ltac:(discriminate)). lia. Qed.
(* first tags from the prices one date earlier *)
Lemma tags_first n C h : 7<=level n -> h<=C -> (forall j,j<h -> (valueAt (d0 n) (r0 n) C j<=lin3e9_unit.AP (upn n))%Z) -> lin3e725_tag.pricesFit (d0 n) (r0 n) (S C) h.
Proof. intros K H A. exact (lin3e725_tag.tags_before (d0 n) (r0 n) C h (pl0 n ltac:(lia)) H A). Qed.
Theorem law_slot n m CR v f : lin3x08_ready.rootReady n CR -> lin3w09_root.rootPart n m CR v -> lin3i42_link.botOKG (upn n) (FE,3) v -> lin3x07_lend.frontV v=(f,3) ->
 lin3e725_tag.pricesFit (d0 n) (r0 n) CR (markerAt 2 CR) -> rootLaw n m CR (markerAt 2 CR) (slotRuns (upn n) v) (f,3).
Proof.
 intros Rd Rp Sl Fr Tg. split;[exact Rd|]. split;[exact (marker_near CR)|]. split;[exact Tg|]. split.
 - exact Rp.
 - refine (foot_read n CR (markerAt 2 CR) _ _ (lin3ya4_miss1.slotG 1 (upn n) v)
     (marker_near CR) _ _).
   + pose proof (lin3ya4_miss1.slotG_le 1 (upn n) v). pose proof (marker_near CR). lia.
   + intros L y s Lo Hi A. destruct lin3xv7_root.rok_nine as (R & R1).
     exact (lin3ya4_miss1.slot_near 1 9 (upn n) v f (le_n _) R R1 L Sl Fr y s Lo ltac:(lia) A).
Qed.
Theorem law_ordinary n m t0 : t0<=3 -> 5<=level n -> lin3x07_site.rootDatesV n (cutDate m t0) -> (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) ->
 rootLaw n m (cutDate m t0) (markerAt 2 (cutDate m t0)) (slotRuns (upn n) (cutRow n m t0)) (lin3x32_line.slotFront t0,3).
Proof.
 intros T K RD Room. pose proof (lin3x08_ready.ready_ordinary n _ K RD) as Rd. destruct RD as (Lim & _).
 pose proof (lin3x08_plug.root_ready n m t0 T K Lim Room Rd) as Rp.
 assert (EC:cutDate m t0=S (4*m+11+t0)) by (unfold lin3x03_mid.cutDate;clear;lia).
 assert (Lm:forall Q,Q<=4*m+11+t0 -> @lin3h17_e546_gate.rootLimit true (level n) Q) by (intros Q H;apply Lim;rewrite EC;clear - H;lia). clear Lim Room.
 assert (H:lin3i42_link.botOKG (upn n) (FE,3) (cutRow n m t0) /\ lin3x07_lend.frontV (cutRow n m t0)=(lin3x32_line.slotFront t0,3)).
 { destruct t0 as [|[|[|[|t0]]]];[| | | |exfalso;clear - T;lia].
   - replace (4*m+11+0) with (4*m+11) in Lm by (clear;lia). exact (lin3x15_rootz.root_slot n m K Lm).
   - replace (4*m+11+1) with (4*m+12) in Lm by (clear;lia). exact (lin3x32_rootp.root_slot n m K Lm).
   - replace (4*m+11+2) with (4*m+13) in Lm by (clear;lia). exact (lin3x14_rootg.root_slot n m K Lm).
   - replace (4*m+11+3) with (4*m+14) in Lm by (clear;lia). exact (lin3x17_rootq.root_slot n m K Lm). }
 refine (law_slot n m _ _ _ Rd Rp (proj1 H) (proj2 H) _). rewrite EC. set (C:=4*m+11+t0) in *.
 assert (M:markerAt 2 (S C)<=S (markerAt 2 C) /\ markerAt 2 (S C)<=C).
 { unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq (C+1) 2). pose proof (Nat.div_mod_eq (S C+1) 2). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(discriminate)).
   assert (11<=C) by (unfold C;clear;lia). lia. }
 apply lin3e725_tag.tags_before;[exact (pl0 n K)|exact (proj2 M)|]. intros j Hj.
 exact (lin3h98_mass.limit_under true (level n) C j K (Lm C (le_n _)) ltac:(clear - Hj M;lia)).
Qed.
Theorem law_empty n m t0 : 7<=level n -> t0=0 \/ t0=2 -> lin3x31_empty.emptyRootAt n m t0 -> (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) ->
 rootLaw n m (S (cutDate m t0)) (markerAt 2 (S (cutDate m t0))) (slotRuns (upn n) (lin3x31_empty.emptyRow n m t0)) (lin3x31_line.emptyFront t0,3).
Proof.
 intros K T0 Em Room. pose proof (lin3x31_empty.empty_ready n m t0 K T0 Em) as Rd. pose proof (lin3x31_empty.root_empty n m t0 K T0 Em Room) as Rp.
 assert (Sl:lin3i42_link.botOKG (upn n) (FE,3) (lin3x31_empty.emptyRow n m t0) /\ lin3x07_lend.frontV (lin3x31_empty.emptyRow n m t0)=(lin3x31_line.emptyFront t0,3)).
 { destruct T0 as [->| ->];[exact (lin3x31_guard.empty_slot0 n m K Em)|exact (lin3x31_guard.empty_slot2 n m K Em)]. }
 refine (law_slot n m _ _ _ Rd Rp (proj1 Sl) (proj2 Sl) _).
 pose proof (lin3x31_empty.even_date m t0 T0) as Ev. rewrite (lin3x31_empty.mark_next _ Ev).
 assert (C1:1<=cutDate m t0/2) by (apply (Nat.div_le_lower_bound _ 2 1);unfold lin3x03_mid.cutDate;clear;lia).
 pose proof (Nat.Div0.mul_div_le (cutDate m t0) 2) as Hh.
 apply (tags_first n _ _ K);[clear - C1 Hh;lia|]. intros j J.
 exact (lin3x31_guard.under_all n (cutDate m t0) K (proj1 (proj2 (proj2 Em))) j ltac:(clear - J;lia)).
Qed.
End lin3ya7_roots.

Module lin3yb1_grow5.
(* Budget for one more turn than either exit can take. The extra
   width pays for the longest root word. The stack leaves ten
   top widths intact, so the total growth is at most eight. *)
Import lin3e221_loop lin3e41_tow lin3e35_kap lin3e20_zone.
Lemma price_bound q w p u t : 2*q<=7*w -> u+7<=5*p -> w*p<=t -> q*(u+7)<=18*t.
Proof.
 intros Q U T. pose proof (Nat.mul_le_mono _ _ _ _ Q U) as L.
 replace (2*q*(u+7)) with (2*(q*(u+7))) in L by ring.
 replace (7*w*(5*p)) with (35*(w*p)) in L by ring. lia.
Qed.

Lemma root_budget n z CR QE : level n=z+7 -> 9<=level n ->
 lin3yb1_own.rootC (level n)<=CR<=S (lin3yb1_own.rootC (level n)) ->
 lin3h92_meter.lastTurnL (level n)<=QE<=S (lin3h92_meter.lastTurnL (level n)) ->
 let k:=level n in 4*S (lin3yb1_own.rootM k)+8<=CR /\
 S QE*(lin3e223_place.upperP k+7)<=18*dP (lin3e584_row.profile k (k-6)).
Proof.
 intros Kz K9 Hc Hq k. fold k in Hc,Hq,Kz,K9. split.
 - pose proof (lin3yb1_own.own_eq n z Kz K9) as E. fold k in E. lia.
 - destruct (lin3yb1_own.own_band n z Kz K9) as (_ & _ & _ & B & P & F).
   fold k in B,P. set (w:=4^(5+z)) in *.
   replace (k-6) with (S z) by (clear - Kz;lia).
   apply (price_bound (S QE) w (PK k)).
   + clear - Hq B F. lia.
   + unfold lin3e223_place.upperP,Pnx,PK. clear - P F. lia.
   + destruct (lin3v05_band.top_price k (S z) ltac:(clear - Kz;lia)) as (_ & T & _).
     exact T.
Qed.
End lin3yb1_grow5.
