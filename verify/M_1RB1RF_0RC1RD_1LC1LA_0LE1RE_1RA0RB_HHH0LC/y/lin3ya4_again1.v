(* lin3ya4_again1, by hand (stage lin3ya4): A LEANING OR CARRYING ROW TWO UNDER THE ROOT THAT WALKS IT ONCE MORE (C = 3 mod 4, 15 A <= 352 X), marker 0 of row two saved or gone, for every rear stop.
   root_again     : lin3ya4_rt3.edge8 as a map: from the root over B to the site over B1, for any lin3ya6_three.again k B B1.
   head_again     : the head: rear stop, the root's one gap, then row two read as any map F1 (ReadTwo), slack sl for the rows above.
   cross_lean, head_lean : row two leaning.   gen_carry_again : row two carrying, row three paid (its deadline one later, once).
   No level cap; no level, no step bound; not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3xs6_z_v23_chain lin3xs6_z_x32_frame lin3ya8_z_xs4_kid lin3ya4_prop lin3v19_hbot lin3f16_older lin3e38_lvl lin3f27_link lin3e786_test lin3e705_end lin3f79_base lin3i22_rear lin3v05_end lin3e671_law lin3e714_train lin3e259_index.
From L3 Require lin3ya4_rear0.
From L3 Require lin3e668_law lin3e437_six lin3e554_source lin3e766_view lin3f27_fold lin3f34_rows lin3i48_shape lin3i49_final lin3xi2_visit lin3xi2_spent lin3xu0_row lin3xu0_walk lin3ya8_z_xu8_entry lin3ya6_parts lin3e572_depth lin3e572_real lin3e653_start lin3e565_tail.
From L3 Require lin3ya4_car0 lin3ya4_car2 lin3xw1_rows lin3v23_low lin3v06_coarse lin3v05_band lin3xv6_cover.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xu0_arr lin3e223_place lin3xv6_kind lin3xv6_link lin3e35_kap lin3e27_geo.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation EntryB := lin3ya6_parts.EntryB.
Local Notation Pass := lin3ya8_z_xu8_entry.Pass.
Local Notation upperP := lin3e223_place.upperP.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation limit := lin3e714_train.limit.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation none := lin3ya4_prop.none.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt lin3e671_law.rootDate.
From L3 Require lin3ya4_rt1.
From L3 Require lin3ya4_rt3 lin3ya4_occ0 lin3ya4_again0 lin3ya6_three lin3ya6_lean lin3ya6_gone lin3xv4_state lin3xv4_two lin3xv4_link lin3x05_guard lin3x05_slot lin3xi2_seed lin3xs4_stop lin3ya4_gen lin3xv7_cover lin3ya1_gaps lin3ya4_prod lin3xs6_z_f10_guard lin3xs6_z_f27_link lin3xs6_z_f17_row lin3xv7_slot lin3xe3_root lin3e707_cost lin3x11_debris lin3xs6_z_f23_read lin3xs6_z_e714_step lin3e123_tg lin3xu3_core lin3e136_foldv lin3e131_foldw lin3xs6_z_i06_rear lin3ya8_z_xt2_prod lin3xt2_prod lin3xs4_roots lin3xs4_product lin3xv5_cover lin3e93_sweep lin3x48_gstop.
Section Again.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation x := (horizonX k).
Local Notation d2 := (lin3e437_six.secondD k).
Local Notation r2 := (lin3e554_source.initialUpper k).
Local Notation P := (upperP k).
Local Notation X := (4^Z.of_nat P)%Z.
Local Notation A := (12*Z.of_nat P+16+4*lin3x05_guard.contact k)%Z.
Local Notation FE := lin3f27_link.FE.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis M3 : C mod 4=3.
Hypothesis Hl : (15*A<=352*X)%Z.
Lemma k7a : 7<=k. Proof. clear -Kz. lia. Qed.
Definition lateTail (F1:list run->list run) (TD:lin3x48_gstop.tdT) := lin3ya4_rt1.overTail k (S C) (lin3ya4_occ0.edgeB k) F1 TD.
Theorem root_again B B1 c : lin3ya6_three.again k B B1 -> lin3xi2_seed.atRootB n B c -> exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (lin3ya4_rear0.rearOf k (S C) (mk2 C) (lin3ya4_occ0.edgeB k B1)) dst.
Proof.
 intros Ag At. destruct (lin3ya4_rt3.edge8 n0 z Kz M3 Hl) as (_ & _ & _ & L & _). destruct (L B B1 c Ag At) as (dst & R & S1). exists dst. split;[exact R|].
 revert S1. unfold lin3ya8_z_xt2_prod.rearG,lin3ya8_z_xt2_prod.ofOld,lin3xs4_roots.occR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rF].
 rewrite (lin3x05_slot.mark_odd _ (lin3xv7_cover.odd_three _ M3)). exact (fun S=>S).
Qed.
(* the root's one gap over ANY rear (lin3ya4_occ0.gap_read has row two's own form there) *)
Lemma gap_any T y s : (0<=lin3x05_guard.contact k)%Z -> (lin3x05_guard.contact k mod 4=3)%Z -> Pnx P+36<=y -> y+8*P+40<=limit P -> lin3xs6_z_f17_row.rowAt 19 P false y 3 s ->
 exists obj len e',lin3f79_base.StepOKL s obj len e' /\ lin3xs6_z_f27_link.frontAt 21 (Pnx P) FE (S y) e' /\ den (lin3ya4_occ0.edgeB k T) 0inf=obj (den T 0inf).
Proof.
 intros X0 X3 Y Lim H. pose proof k7a as K. destruct (lin3xv7_slot.slot_edge k K M3 X0 X3 Hl) as (m & G & Sl & G3 & Gb). pose proof (lin3xe3_root.big_up k K) as Big.
 set (Q:=Pnx P) in *. pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold lin3e714_train.limit in Lim;lia)) as S0.
 assert (Mono:(lin3e93_sweep.p4 P<=lin3e93_sweep.p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 pose proof (lin3xs6_z_f23_read.lift_any 19 (lin3e93_sweep.p4 P) Q lin3e93_sweep.KE 0 y 3 s ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
 destruct (lin3xs6_z_e714_step.bank_marker (19+1) (lin3e93_sweep.p4 Q) lin3e93_sweep.KE 0 y 3 s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold Q,Pnx in Y;lia) ltac:(discriminate) H1 ltac:(cbn [lin3e123_tg.mkGc];lia) ltac:(lia)) as (a & E & V).
 rewrite G3 in V. do 2 eexists. exists a. split;[exact (lin3xu3_core.itemX 0 s (lin3e136_foldv.VW (lin3e131_foldw.WM G)) a E)|]. split.
 - unfold lin3xs6_z_f27_link.frontAt. exact (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) V).
 - unfold lin3ya4_occ0.edgeB. rewrite Sl. reflexivity.
Qed.
(* what the child needs of row two there *)
Definition ReadTwo (F1:list run->list run) gr fr3 : Prop :=
 forall U y e,4*P+44<=y -> y+8*P+39<=limit P -> lin3xs6_z_f27_link.frontAt 21 (Pnx P) FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ lin3xs6_z_f27_link.frontAt 22 (Pnx (Pnx P)) fr3 y' e' /\ y+P+2<=y'<=y+gr /\ den (F1 U) 0inf=obj (den U 0inf).
Local Notation gmax := (finalK k/2+S (finalK k-x)*(Pnx P+3)+x/2+3*Pnx P+7*P+24).
Theorem head_again F1 gr fr3 sl TD hh cb : 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD (S C) (mk2 C) hh cb -> C+4<=lastTurn k ->
 ReadTwo F1 gr fr3 -> gr+sl<=gmax -> lin3ya4_car0.HeadS none none sl n (lateTail F1 TD) hh (6*P+18) cb 22 fr3.
Proof.
 intros C0 Pass Cq3 Two Gr. pose proof k7a as K. destruct (lin3ya4_rt3.edge8 n0 z Kz M3 Hl) as (_ & Y0 & Y3 & _).
 unfold lin3ya4_car0.HeadS. cbv zeta. set (q:=lastTurn k). intros U h a t g R Fb Td Pay.
 destruct (Pass _ h a t g R Fb Td Pay) as (e & y & obj & len & Run & Rw & Low & Up & I).
 fold q in Run,Rw,Low,Up,I. set (ut:=lin3e705_end.turnsLeft (S n) hh) in *.
 pose proof (lin3v19_hbot.turns_small n hh) as U1. fold ut in U1. pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls. fold q in Cq3.
 assert (Tq:S (q-S C)<=P0K k+1) by lia. assert (ES:S (q-C)*(P+3)=S (q-S C)*(P+3)+(P+3)) by (replace (S (q-C)) with (S (S (q-S C))) by lia;ring).
 pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as F976. change (976<=P) in F976.
 assert (EP:P=4*PK k+8) by (unfold lin3e223_place.upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (E4:4*(P+3)<=S (q-S C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Y4:4*P+44<=y) by (clear -Low E4 EP F976 C0;lia).
 assert (Yhi:y+8*P+40<=limit P).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r. pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as Q1. pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as Q2. clear -Up Q1 Q2 EP EK C0. nia. }
 destruct (gap_any (F1 U) y e Y0 Y3 ltac:(unfold Pnx;lia) Yhi Rw) as (o2 & l2 & e2 & Path & Mg21 & I2).
 destruct (Two U (S y) e2 ltac:(lia) ltac:(lia) Mg21) as (o3 & l3 & e3 & y3 & Run3 & Mg3 & W3 & D3).
 assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia).
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|]. split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[exact Mg3|]. split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v19_hbot.baseH,lin3ya4_prop.none. cbv zeta. fold q ut. split;[apply Nat.max_lub;[clear;lia|clear -Low W3 ES;lia]|clear -Yhi W3 Gr E2;lia]. }
 split;[unfold lin3v19_hbot.baseH;cbv zeta;fold q ut;clear -Up W3 Gr ES E2;lia|]. rewrite I,I2,D3. reflexivity.
Qed.
Lemma head_none TD hh rc cb mg fr : lin3ya4_car0.HeadS none none 0 n TD hh rc cb mg fr -> lin3xs6_z_w37_chain.childHeadX none none n TD hh rc cb mg fr.
Proof.
 intros H U h a t g R Fb Td Pay. destruct (H U h a t g R Fb Td Pay) as (e & y & o & l & R1 & R2 & R3 & (W1 & W2) & W3 & D). exists e,y,o,l.
 split;[exact R1|]. split;[exact R2|]. split;[exact R3|]. rewrite Nat.sub_0_r in W2. rewrite Nat.add_0_r in W3. exact (conj (conj W1 W2) (conj W3 D)).
Qed.
Lemma raised_here : raisedOK k 0.
Proof.
 pose proof k7a as K. apply (lin3ya6_gone.raised_two k K M3).
 - pose proof (lin3xv5_cover.Big n0 z Kz) as B. lia.
 - pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0. lia.
Qed.
Lemma final_fit : finalK k+4<=P /\ 976<=P.
Proof.
 pose proof k7a as K. pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as F976. change (976<=P) in F976. split;[|exact F976].
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (C12:4*finalK k<=C) by (unfold lin3e668_law.finalCall;pose proof (Nat.div_mod_eq (C-12) 4) as Dv;lia).
 pose proof (lin3f16_older.last_small k) as Ls. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _). assert (EP:P=4*PK k+8) by (unfold lin3e223_place.upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia). lia.
Qed.
(* room for one row two walked at most P turns *)
Lemma room_two y gr : y+8*P+39<=limit P -> gr<=4*Pnx P+13 -> y+(rM k 0-rU k 0)*(Pnx P+3)+2*rM k 0+gr<=limit (Pnx P).
Proof.
 intros Yhi Gr. destruct final_fit as (MP & F976). change (rM k 0) with (S (finalK k)). pose proof (Nat.mul_le_mono_r (S (finalK k)-rU k 0) P (Pnx P+3) ltac:(lia)) as Q.
 assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia). unfold lin3e714_train.limit in *. rewrite !Nat.pow_2_r in *. rewrite E2 in *. clear -Q MP F976 Yhi Gr. nia.
Qed.
Theorem read_lean : lin3xv4_state.LeanF k 0 -> rU k 0+5<=rM k 0 -> ReadTwo (lin3xv4_state.erowB k 0 true lin3xv4_state.Lean) ((rM k 0-rU k 0)*(Pnx P+3)+x/2+4*Pnx P+10) (lin3xv4_link.leanFront x).
Proof.
 intros Lf Far U y e Y Yhi Fr. pose proof k7a as K. pose proof (room_two y (4*Pnx P+13) Yhi ltac:(lia)) as Rm. pose proof (Nat.mul_le_mono_r 5 (rM k 0-rU k 0) (Pnx P+3) ltac:(lia)) as T5.
 destruct final_fit as (_ & F976). assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia). assert (Dp:dP (rD k 0)=Pnx P) by reflexivity.
 destruct (lin3ya4_again0.lean_raised k 0 K ltac:(lia) 21 y e Lf raised_here ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(lia)
   ltac:(rewrite Dp;change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);clear -T5 Y;lia) ltac:(rewrite Dp;lia) Fr) as (o & l & e' & y' & Run & Mg & W1 & W2 & D).
 rewrite Dp in Mg,W1,W2. change (rU k 0) with x in Mg,W2. do 2 eexists. exists e',y'. split;[exact Run|]. split;[exact Mg|]. split;[change (rU k 0) with x in *;clear -W1 W2 T5 E2;lia|exact (D U)].
Qed.
Theorem read_carry : Good k 0 -> kindOf k 0=Carry -> rU k 0+5<=rM k 0 -> ReadTwo (rowsRuns [rowV k 0 true Carry]) ((rM k 0-rU k 0)*(Pnx P+3)+x/2+2) FE.
Proof.
 intros G Cy Far U y e Y Yhi Fr. pose proof k7a as K. pose proof (room_two y (4*Pnx P+13) Yhi ltac:(lia)) as Rm. pose proof (Nat.mul_le_mono_r 5 (rM k 0-rU k 0) (Pnx P+3) ltac:(lia)) as T5.
 destruct final_fit as (_ & F976). assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia). assert (Dp:dP (rD k 0)=Pnx P) by reflexivity.
 destruct (lin3ya4_again0.carry_raised k 0 K ltac:(lia) 21 y e G Cy raised_here ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(lia)
   ltac:(rewrite Dp;change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);clear -T5 Y;lia) ltac:(rewrite Dp;lia) Fr) as (o & l & e' & y' & Run & Mg & W1 & W2 & D).
 rewrite Dp in Mg,W1,W2. do 2 eexists. exists e',y'. split;[exact Run|]. split;[exact Mg|]. split;[change (rU k 0) with x in *;clear -W1 W2 T5 E2;lia|exact (D U)].
Qed.
Lemma sweep_here : lin3ya4_rear0.RootSweep k (S C) (mk2 C).
Proof. pose proof k7a as K. exact (lin3ya4_occ0.sweep_occ k K (lin3ya1_gaps.scale64 k K) (lin3xv7_cover.odd_three _ M3) (proj1 (lin3ya4_rt3.edge8 n0 z Kz M3 Hl))). Qed.
(* row two leaning: the crossing and the head (the step is lin3ya4_three3.step_three) *)
Theorem cross_lean TD : lin3ya4_rear0.RearLaw n TD -> lin3xv4_state.LeanF k 0 -> lin3ya4_gen.SiteG n (lateTail (lin3xv4_state.erowB k 0 true lin3xv4_state.Lean) TD).
Proof.
 intros Law Lf U c Bt. pose proof k7a as K. destruct (lin3xv4_two.lean_two n0 U c K Lf Bt) as (root & R1 & At). destruct (root_again _ _ root (lin3ya6_lean.lean_again n0 z Kz Z1 U Lf) At) as (edge & Go & Site).
 destruct (Law _ edge Site) as (dst & Run & End). exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 Go) Run)|exact End].
Qed.
Theorem head_lean TD hh cb : 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD (S C) (mk2 C) hh cb -> lin3xv4_state.LeanF k 0 -> rU k 0+5<=rM k 0 ->
 lin3xs6_z_w37_chain.childHeadX none none n (lateTail (lin3xv4_state.erowB k 0 true lin3xv4_state.Lean) TD) hh (6*P+18) cb 22 (lin3xv4_link.leanFront x).
Proof.
 intros C0 Read Lf Far. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 exact (head_none _ _ _ _ _ _ (head_again _ _ _ 0 TD hh cb C0 Read Cq (read_lean Lf Far) ltac:(change (rM k 0) with (S (finalK k)) in *;change (rU k 0) with x in *;replace (S (finalK k)-x) with (S (finalK k-x)) by lia;unfold Pnx;lia))).
Qed.
Theorem carry_cross TD ws : lin3ya4_rear0.RearLaw n TD -> Good k 0 -> kindOf k 0=Carry -> Good k 1 -> kindOf k 1=Paid ->
 ws=rowV k 1 true Paid::lin3xw1_rows.kidVs k 2 (S z) -> lin3ya4_car0.CrossG n (lateTail (rowsRuns [rowV k 0 true Carry]) TD) (rowV k 1 false Paid::lin3xw1_rows.kidVs k 2 (S z)) ws.
Proof.
 intros Law G0 Cy G1 Pd -> X0 mid Bt. pose proof k7a as K.
 assert (F2:Fact k 0 (kindOf k 0)) by (clear -G0;unfold Good in G0;tauto). rewrite Cy in F2. assert (F3:Fact k 1 (kindOf k 1)) by (clear -G1;unfold Good in G1;tauto). rewrite Pd in F3. destruct F3 as (Yh & Pr).
 cbn [Fact] in F2. cbv zeta in F2. destruct F2 as (O & M4 & C5 & Ch). change (lin3xu0_walk.evenRow d2 r2 x (S (finalK k))) in O. destruct O as (Ev & _ & X12 & _ & Toll & _). change (rU k 0) with x in M4.
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 change (horizonY k<thirdLength x) in Yh.
 assert (Ce:forall m,lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) m) by (intro m;right;rewrite (lin3i49_final.third_base k K);exact Pr).
 set (A:=rowsRuns (lin3xw1_rows.kidVs k 2 (S z)) X0).
 assert (Row:forall b,rowsRuns (rowV k 1 b Paid::lin3xw1_rows.kidVs k 2 (S z)) X0=
   lin3e766_view.retryRow (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (if b then S (thirdLength x) else thirdLength x) A).
 { intro b. rewrite (lin3i48_shape.retry_row _ _ _ _ A (Ce _)),(lin3i49_final.third_base k K). destruct b;reflexivity. }
 rewrite (Row false) in Bt.
 assert (X3:(3<=4^Z.of_nat (dP d2))%Z) by (change 3%Z with (Z.pred (4^1))%Z;assert (4^1<=4^Z.of_nat (dP d2))%Z by (apply Z.pow_le_mono_r;[lia|unfold lin3e437_six.secondD;cbn;unfold Pnx;lia]);lia).
 destruct (lin3xi2_visit.two_arrival n C A mid K (lin3e671_law.root_date k K) (lin3xi2_spent.date40 _ M4 X12) ltac:(change (2*rowPrice d2 r2 x<=11*4^Z.of_nat (dP d2))%Z in C5;clear - C5 X3;lia) Tp Toll Yh Bt) as ((m1 & Run1 & Ar) & Re).
 assert (Ex:lin3xi2_visit.extraTwo k (S (finalK k)) A=rowsRuns ([rowV k 0 false Carry]++(rowV k 1 true Paid::lin3xw1_rows.kidVs k 2 (S z))) X0).
 { rewrite lin3f34_rows.rowsRuns_app,(Row true). unfold lin3xi2_visit.extraTwo. cbv zeta.
   rewrite (lin3f34_rows.extra_row _ _ _ _ _ _ (lin3xi2_spent.mod40 _ M4)). reflexivity. }
 rewrite Ex in Ar,Re.
 rewrite lin3f34_rows.rowsRuns_app in Ar,Re.
 assert (F4:Fact k 0 Carry) by (clear -G0 Cy;unfold Good in G0;rewrite Cy in G0;tauto).
 destruct (root_again _ _ m1 (lin3ya6_lean.carry_again n0 z Kz _ M3 F4) (conj Ar (conj Re Logic.I))) as (edge & Go & Site).
 destruct (Law _ edge Site) as (dst & Run & End). exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
Qed.
Theorem gen_carry_again hh cb (src:Q*tape) : k mod 4=0 ->
 lin3ya4_rear0.RearStop n hh cb -> Good k 0 -> kindOf k 0=Carry -> rU k 0+5<=rM k 0 -> lin3xw1_rows.Plain k 1 (2+z) -> kindOf k 1=Paid -> lin3xv6_cover.topDates k ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src.
Proof.
 intros K4 (Sz & TD & Law & Stop) G0 Cy Far G Pd Td Start Nx. pose proof k7a as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 pose proof (Stop _ _ sweep_here) as Read.
 destruct (G 1 ltac:(lia)) as (G1 & _).
 assert (Rs:raisedOK k 1) by (apply (carry_raises k 0 K ltac:(lia));assert (F:Fact k 0 (kindOf k 0)) by (clear -G0;unfold Good in G0;tauto);rewrite Cy in F;exact F).
 assert (Sl:lin3ya4_car2.slack k=4*Pnx P+11+rM k 1) by (unfold lin3ya4_car2.slack;change (dP (rD k 1)) with (Pnx (Pnx P));unfold Pnx;lia).
 assert (R1:rM k 1<=finalK k/2).
 { change (rM k 1) with (lin3e565_tail.thirdLength x). unfold lin3e565_tail.thirdLength. change (rM k 0) with (S (finalK k)) in Far. change (rU k 0) with x in Far. pose proof (Nat.Div0.mul_div_le (x-9) 4). apply Nat.div_le_lower_bound;lia. }
 pose proof (head_again _ _ _ (lin3ya4_car2.slack k) TD hh cb (proj1 Sz) Read Cq (read_carry G0 Cy Far) ltac:(rewrite Sl;change (rM k 0) with (S (finalK k)) in *;change (rU k 0) with x in *;replace (S (finalK k)-x) with (S (finalK k-x)) by lia;clear -R1;unfold Pnx;lia)) as Head.
 pose proof (lin3ya4_car2.rows_S none none n z hh cb 22 Kz Z1 ltac:(lia) (lin3v23_low.low_floorR none none n z hh cb Kz (proj2 (proj2 Sz))) G Pd Rs (lin3xw1_rows.kid_top k z _ Kz Z1 G Td)) as Rw.
 assert (Ps:Pass n0 z (rowV k 1 false Paid::lin3xw1_rows.kidVs k 2 (S z))).
 { pose proof (lin3ya8_z_xu8_entry.pass_plain n0 z Kz Z1 (rowsK k 2 (S z)) (Z.of_nat (rU k 1)) Paid (rowsK_len _ _ _) (lin3xw1_rows.none_of k (S z) 2 (fun i I=>proj2 (G i ltac:(clear -I;lia)))) ltac:(discriminate)) as Q.
   rewrite <-(lin3xw1_rows.vs_is k (S z) 2 (fun i I=>proj2 (G i ltac:(clear -I;lia)))). apply Q. pose proof (facts_K k (2+z) 1 (fun i I=>proj1 (G i I))) as F. change (2+z) with (S (S z)) in F. rewrite rowsK_S,Pd in F. exact F. }
 pose proof (carry_cross TD _ Law G0 Cy G1 Pd eq_refl) as Cr.
 destruct (lin3ya4_car0.slack_step _ _ _ n0 z _ hh _ cb _ _ _ _ _ _ src Kz K4 Z1 (proj2 (proj1 Sz)) (le_n _) (proj2 Sz) Cr Head Rw Ps Start Nx) as (d & R & Ou & Hd).
 exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact Ou|exact Hd].
Qed.
End Again.
