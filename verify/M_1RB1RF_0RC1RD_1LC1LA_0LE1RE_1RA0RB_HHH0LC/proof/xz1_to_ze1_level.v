(* 6 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e110_to_e766_turn e131_to_f79_base e134_to_i06_rear e221_to_e308_gate e235_to_x75_room
 e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e39_to_w48_pow e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e556_to_i44_tape e573_to_e601_four e595_to_e595_mass
 e623_to_w03_size e724_to_xv5_poly e764_to_ya6_gone e768_to_ya5_kstop e83_to_e105_model ex1_to_ya1_cond ex4_to_xp0_read ex6u_to_xz5_up exv_to_exv_dates f10_to_f10_stage
 f80_to_xv9_deep v06_to_x47_face v20_to_ya5_stops xe2_to_xy4_adic xv5_to_yb1_mroot xy2_to_xz1_pass xy6_size_to_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rM := lin3xu0_row.rM.

Module lin3xz1_grow.
(* At row two the initial credit is at most fifteen top widths. *)
Import List Arith Lia ZArith lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e671_law.rootDate lin3e584_row.profile.
Lemma first_credit n i : level n=i+6 ->
 let k:=level n in rM k 0*(dP (rD k 0)+4)<=15*dP (lin3e584_row.profile k i).
Proof.
 intros K k. pose proof (lin3e699_bound.root_margin10 k ltac:(unfold k;lia)) as M.
 assert (B:4*rM k 0<=lin3e699_guard.lastTurn k+2).
 { change (rM k 0) with (S (lin3e668_law.finalCall (rootDate k))). unfold lin3e668_law.finalCall.
   pose proof (Nat.Div0.mul_div_le (rootDate k-12) 4). lia. }
 refine (Nat.le_trans _ _ _ _ (lin3v06_dates.initial_credit k i _ K B)).
 change (dP (rD k 0)) with (Pnx (lin3e223_place.upperP k)). unfold Pnx. nia.
Qed.
End lin3xz1_grow.

Module lin3ze1_cover.
(* The inward walk returns the actual stored rows. The final-call
   clock starts at the date of the tenth visit and walks the stack. *)
Import lin3r_rules lin3e221_loop lin3e41_tow lin3e20_zone lin3e570_row
 lin3e786_clock lin3xu0_row lin3xz1_pass lin3xw3_top.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e671_law.rootDate lin3e668_law.finalCall.

Section Cover.
Variables (n0 i:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation T := (dP (lin3e584_row.profile k i)).
Local Notation P := (Pnx (lin3e223_place.upperP k)).
Hypothesis Ki : k=i+6.
Let K : 6<=k. Proof. lia. Qed.
(* The register tells us whether row two takes another turn. Pick
   the suffix for that request and read it with the same register. *)
Theorem to_site head mg src :
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3v05_end.entAt n i src ->
 exists R b B gr fo w Y site,
   lin3ya6_proot.reading k (lin3f80_f55_rows.head head) mg R b /\ gr<=9*T /\
   lin3xv4_link.stackRead P head b (2+i) gr (lin3xt2_prod.gF R) fo B /\
   lin3f47_edge.fullAt k i w /\ lin3f49_tail.contactTail k i Y /\
   src -[tm]->+ site /\ lin3xs4_stop.siteR n (lin3xt2_prod.rearG n0 R (B (runsZ T w Y))) site.
Proof.
 intros R0 R1 (ic & ice & u & gd & A).
 destruct (lin3ya6_proot.root_cases n0 K (lin3f80_f55_rows.head head) mg
   ltac:(destruct head;cbn [lin3f80_f55_rows.head];lia) R0 R1) as (R & b & Read & Raised & Law).
 assert (Allow:b=true -> lin3f27_link.feeBound (rD k 0) (rR k 0) (rM k 0) /\ lin3xt2_prod.gF R<>lin3f27_link.FV).
 { intro Ask. destruct (Raised Ask) as (Ef & Mr). rewrite Ef.
   split;[exact Mr|discriminate]. }
 pose proof (lin3e671_law.root_date k ltac:(lia)) as Date.
 destruct (through_root false n (S i) C head b ltac:(lia) Date (fun E=>proj1 (Allow E)))
   as (B & gr & Forward & More & Bound & Back).
 destruct (Back _ (fun E=>proj2 (Allow E))) as (fo & Wk).
 assert (Price:gr<=9*T).
 { pose proof (lin3xz1_grow.first_credit n i Ki) as Credit.
   change (gr+10*(T+4)<=rM k 0*(dP (rD k 0)+4)) in Bound. clear -Bound Credit. lia. }
 destruct (lin3f49_tail.history_v (ic:=ic) n ice u gd _ i src Ki A) as (s & Y & w & Run & Rows & Full & Tail).
 destruct (Forward Y w s Rows) as (root & Rise & Arr).
 destruct (Law _ _ root (More (runsZ T w Y)) Arr) as (site & Move & Site).
 exists R,b,(B b),gr. exists fo,w,Y,site.
 split;[exact Read|]. split;[exact Price|]. split;[exact Wk|]. split;[exact Full|]. split;[exact Tail|].
 exact (conj (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Rise Move)) Site).
Qed.
Theorem step_cover mm : lin3xs4_stop.stopAt n i mm ->
 forall src:Q*tape,lin3v05_end.entAt n i src ->
 exists dst,src -[tm]->+ dst /\ lin3v05_end.entW n i dst.
Proof.
 intros St src A. destruct lin3xv7_root.rok_nine as (G0 & G1).
 destruct (to_site true 9%Z src G0 G1 A) as (R & b & B & gr & fo & w & Y & site & Rd & G & Wk & Full & Tail & Run & Site).
 pose proof (lin3ya6_proot.ordinary n0 K R b Rd) as Walk.
 destruct (lin3xv4_prod.to_contact n0 i mm R B Ki St Walk
   (ex_intro _ gr (ex_intro _ fo (ex_intro _ b (conj G Wk)))) site _ Site)
   as (M0 & fl & q' & e & Move & Qb & Cap & End).
 destruct Tail as (s & p & Ns & Sf & Width).
 replace (12+Z.of_nat i)%Z with (10+Z.of_nat (S (S i)))%Z in End by (clear;lia).
 destruct (lin3v11_rear.finish n (S i) w s p Y M0 q' fl e ltac:(lia) Full Sf Ns Width
   ltac:(change (lin3zh0_arrive.parentP k (S i)) with T;clear - Qb;lia) Cap End)
   as (mid & Done & Rear).
 destruct (lin3v11_rear.enter _ _ _ Rear) as (dst & Go & N).
 exists dst. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run Move)
   (evstep_progress_trans _ _ _ _ Done Go)) N).
Qed.
End Cover.
End lin3ze1_cover.

Module lin3ya4_list1.
(* The child uses the whole stack starting at the first saved row.
   The common traversal already charged its extra visit. *)
Import lin3r_rules lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e584_row lin3e699_guard lin3f10_guard lin3f27_link lin3f49_tail
 lin3f59_rows lin3xz1_state.
Section Prod.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Theorem rows_C b fr B growth fo :
 growth<=9*dP (profile k (S z)) ->
 lin3xv4_link.stackRead (Pnx P) false b (2+S z) growth fr fo B ->
 lin3xy6_step.RowsB n z b fr B.
Proof.
 intros G Walk. set (D:=dP (profile k (S z))).
 destruct (lin3v05_band.top_facts k (S z) ltac:(lia)) as (_ & HT & Hz & FL & _).
 cbv zeta in HT,FL. fold D in HT.
 assert (EP:P=8*P0K k+16) by (unfold upperP,Pnx,PK;lia).
 pose proof (lin3v05_step.limit_top k (S z) ltac:(lia)) as LT.
 fold D in LT. change (Pnx (PK k)) with P in LT.
 pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as L2.
 pose proof (limit_mono P D ltac:(lia)) as LD.
 pose proof (limit_mono D (Pnx D) ltac:(unfold Pnx;lia)) as LC.
 fold D in G.
 unfold lin3xv4_link.stackRead in Walk. rewrite lin3i48_shape.lift_contact in Walk. fold D in Walk.
 intros q s Lo Hi At. fold D in Lo,Hi. unfold lin3v19_hbot.baseH in Lo.
 destruct (Walk 21%Z q s ltac:(lia)
   ltac:(clear -Lo HT Hz EP;destruct b;unfold Pnx in Lo;lia)
   ltac:(clear -Hi G LT L2 HT;lia) At) as (o & l & e & y & Run & Out & Y & Map).
 exists o,l,e,y,(21+Z.of_nat (2+S z))%Z,fo.
 split;[exact Run|]. split;[exact Out|]. split.
 { fold D. unfold lin3v19_hbot.baseH. change (q+(if b then Pnx P+2 else 0)<=y<=q+growth) in Y. clear -Lo Hi G Y. lia. }
 split;[exact Map|].
 intros w Ex. split;[exact Ex|].
 fold D. unfold rOK,lin3v19_hbot.baseH. clear -HT Hz FL LT LD LC EP.
 destruct fo;cbv zeta;unfold Pnx in LC|-*;lia.
Qed.

Definition Step : Prop := forall src:Q*tape,lin3v05_end.entW n0 z src ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
End Prod.
End lin3ya4_list1.

Module lin3zg_head.
(* Read the root. The child will then walk the entire stack. *)
Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e671_law lin3e699_guard lin3e714_train.
Local Opaque rootDate.
Section Head.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Theorem head_after_root u mr (b:bool) B f U src :
 lin3ya6_proot.reading k 0 19 (lin3xt2_prod.mkG u mr B f) b ->
 lin3ya4_rear0.RearStop n -> C+4<=lastTurn k ->
 lin3xs4_stop.siteR n (lin3ya4_rear0.rearOf k u mr (B U)) src ->
 exists dst,src -[lin3r_rules.tm]->+ dst /\ lin3w37_chain.childHeadX n z b f U dst.
Proof.
 intros (Hm & Ready & lo & gr & Ul & Wy & Bot) Stop Cq3 Site.
 cbn [lin3xt2_prod.gH lin3xt2_prod.gU lin3xt2_prod.gB lin3xt2_prod.gF] in Hm,Ready,Ul,Bot.
 pose proof (proj2 (lin3f18_sweep.root_before k ltac:(lia))) as Bound.
 assert (Sw:lin3ya4_rear0.RootSweep k u mr) by (split;[lia|split;[lia|split;[lia|exact Ready]]]).
 destruct (Stop u mr (B U) src Sw Site) as
   (dst & Move & g & R & At & e & y & obj & len & Run & Rw & Low & Up & I).
 exists dst. split;[exact Move|]. exists g,R. split;[exact At|].
 set (q:=lastTurn k) in *.
 fold q in Run,Rw,Low,Up,I. set (ut:=lin3e705_end.turnsLeft (S n) (18+4*q)) in *.
 assert (ES:S (q-C)*(P+3)=S (q-u)*(P+3)+lo) by (destruct Ul as [(-> & ->)|(-> & ->)];[lia|replace (S (q-C)) with (S (S (q-S C))) by (clear -Cq3;lia);ring]).
 assert (EP:P=4*PK k+8) by (unfold lin3e223_place.upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (E4:4*(P+3)<=S (q-u)*(P+3)) by (apply Nat.mul_le_mono_r;clear -Ul Cq3;lia).
 assert (Y4:Pnx P+37<=y) by (clear -Low E4;pose proof (lin3v08_fold.pk_low n);unfold Pnx;lia).
 set (D:=dP (lin3e584_row.profile k (S z))).
 pose proof (proj1 (lin3w11_size.regular n (S z) (18+4*q) ltac:(lia) ltac:(fold q;lia))) as Cap.
 cbv zeta in Cap. fold q ut D in Cap.
 destruct (lin3v05_band.top_facts k (S z) ltac:(lia)) as (_ & HT & _). cbv zeta in HT. fold D in HT.
 pose proof (lin3v05_step.limit_top k (S z) ltac:(lia)) as L. fold D in L.
 change (Pnx (PK k)) with P in L.
 assert (Yhi:y+8*P+40<=limit P) by (clear -Up ES EP EK Cap HT L;lia).
 destruct (Bot y e ltac:(lia) ltac:(lia) Rw) as (o2 & l2 & e2 & Path & Mg & I2).
 exists e2,(y+gr),(fun zz:side=>obj (o2 zz)),(len+l2).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|].
 split.
 { unfold lin3f27_link.frontAt.
   replace (lin3f27_link.fH f) with (lin3xu3_core.digit f 0) by (destruct f;reflexivity).
   exact (lin3i06_rear.margin_mono 20 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg). }
 split.
 - unfold lin3v19_hbot.baseH.
   assert (L0:lo<=P+3) by (clear -Ul;lia).
   destruct b;unfold Pnx;clear -Low ES Wy L0 Cap;lia.
 - split;[destruct b;clear -Wy Up ES EP EK Cap HT;lia|].
   rewrite I,(I2 U). reflexivity.
Qed.
End Head.
End lin3zg_head.

Module lin3ya4_cover14.
(* The child uses the common root walk. Its stop supplies the next return register. *)
Import lin3r_rules lin3e221_loop.
Section Kid.
Variables n0 z:nat.
Local Notation n := (S n0).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis K4 : k mod 4=0.
Theorem step_child : lin3ya4_list1.Step n0 z.
Proof.
 assert (Ki:k=1+z+6) by lia.
 pose proof (lin3e699_bound.root_margin10 k ltac:(lia)) as Cq.
 pose proof (lin3ya5_stops.rear_stop n z Kz K4) as Stop.
 intros src Enter.
 destruct (lin3ze1_cover.to_site n0 (1+z) Ki false 19%Z src
   ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Enter)
   as ([u m B f] & b & X & gr & fo & w & R & site & Read & G & Walk & Full & Tail & Run & Site).
 destruct (lin3zg_head.head_after_root n0 z Kz u m b B f _ site Read Stop ltac:(clear -Cq;lia) Site)
   as (dst & Move & End).
 destruct (lin3xy6_step.end_B n z b f X w R dst Kz K4
   (lin3ya4_list1.rows_C n0 z Kz b f X gr fo G Walk) Tail Full End)
   as (last & Go & Done).
 exists last. exact (conj (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Move Go)) Done).
Qed.
End Kid.
Theorem child_target : forall k,8<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k.
Proof.
 intros k K K4. assert (E:level (S (k-5))=k) by (unfold level;lia).
 apply (lin3ya1_cond.kid_stepAt k K K4).
 intros src _ En. exact (step_child (k-5) (k-7) ltac:(rewrite E;lia)
   ltac:(rewrite E;exact K4) src En).
Qed.
End lin3ya4_cover14.

Module lin3ze1_level.
(* Every pinch and fold level steps. The stop depends on the root.
   The rows use the same classification and descent as the child. *)
Import lin3r_rules lin3e221_loop lin3ze1_cover lin3ex1_levels.
Local Notation kk n0 := (level (S n0)).
Theorem level_wide n0 i : kk n0=i+6 -> kk n0 mod 4=2 \/ kk n0 mod 4=3 ->
 forall src:Q*tape,lin3v05_end.entAt (S n0) i src ->
 exists dst,src -[tm]->+ dst /\ lin3v05_end.entW (S n0) i dst.
Proof.
 intros Ki Rg.
 destruct (lin3ya5_stops.reg_stop n0 i Ki Rg) as (mm & St).
 exact (step_cover n0 i Ki mm St).
Qed.
Theorem reg_step k : 6<=k -> k mod 4=2 \/ k mod 4=3 -> stepAt k.
Proof.
 intros K M. assert (E:kk (k-5)=k) by (unfold level;lia).
 pose proof (level_wide (k-5) (k-6) ltac:(rewrite E;lia) ltac:(rewrite E;exact M)) as H.
 assert (E6:exists j,k=6+j) by (exists (k-6);lia). destruct E6 as (j & ->).
 unfold stepAt. destruct M as [M|M];rewrite M;intros c (Start & En);
 destruct (H c En) as (dst & R & N);exists dst;(split;[exact R|]);
 replace (6+j-6) with j in N by lia; exact (conj (progress_trans _ _ _ _ Start R) N).
Qed.
(* The six release statements include this restriction of reg_step. *)
Corollary reg_step10 k : 9<=k -> k mod 4=2 \/ k mod 4=3 -> stepAt k.
Proof. intros K. apply reg_step. lia. Qed.
End lin3ze1_level.
