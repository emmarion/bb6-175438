(* lin3ya0_z_xq3_reg: lin3xq3_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ex4_kid lin3ya0_z_ex4_kid lin3xq3_edge lin3ya0_z_xq3_edge lin3xq3_chain lin3xs6_z_xq3_chain lin3xq3_bottom lin3xs6_z_xq3_bottom lin3xq3_rows lin3xs6_z_xq3_rows lin3xi2_num lin3ya0_z_xi2_num lin3xi2_spent lin3xs6_z_xi2_spent lin3xi2_face lin3ya0_z_xi2_face lin3xi2_reg lin3ya0_z_xi2_reg lin3xh0_reg lin3ya0_z_xh0_reg lin3xo1_reg lin3ya0_z_xo1_reg lin3xm8_reg lin3ya0_z_xm8_reg lin3z07_cap lin3v23_size lin3x04_size lin3v22_cap lin3f49_tail lin3f34_rows lin3i30_top lin3xs6_z_i30_top lin3f34_entry lin3xp0_reg lin3ya0_z_xp0_reg lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3i49_final lin3e572_depth lin3e572_real lin3e565_tail lin3e774_inside.
From L3 Require lin3b2_rle lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e35_kap lin3e368_origin lin3e36_res lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e700_space lin3e728_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e787_visit lin3e83_law lin3e91_chain lin3e9_unit lin3ex4_head lin3xs6_z_ex4_head lin3f01_enter lin3f01_guard lin3f01_site lin3f01_sweep lin3f02_last lin3f02_site lin3f03_guard lin3f18_sweep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3k_phi lin3r_rules lin3v04_band lin3v05_end lin3v15_empty lin3xs6_z_v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_unpaid lin3xs6_z_v23_unpaid lin3w07_pair lin3xs6_z_w07_pair lin3w11_rows lin3w14_head lin3xs6_z_w14_head lin3w14_stop lin3xs6_z_w14_stop lin3w23_marker lin3w24_tight lin3xs6_z_w24_tight lin3w32_cstop lin3xs6_z_w32_cstop lin3w32_cthree lin3xs6_z_w32_cthree lin3w36_dec lin3xs6_z_w36_dec lin3w37_chain lin3xs6_z_w37_chain lin3w37_stop lin3xs6_z_w37_stop lin3w41_head lin3xs6_z_w41_head lin3w41_stop lin3xs6_z_w41_stop lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_dec lin3ya0_z_w48_c_w14_dec lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w17_step lin3ya0_z_w48_c_w17_step lin3w48_c_w24_two lin3ya0_z_w48_c_w24_two lin3w48_c_w36_level lin3ya0_z_w48_c_w36_level lin3w48_c_w36_test lin3ya0_z_w48_c_w36_test lin3w48_c_w37_level lin3ya0_z_w48_c_w37_level lin3w48_c_w39_tight lin3ya0_z_w48_c_w39_tight lin3w48_c_w41_level lin3ya0_z_w48_c_w41_level lin3w48_c_w44_tight lin3ya0_z_w48_c_w44_tight lin3w48_fast lin3ya0_z_w48_fast lin3w56_head lin3xs6_z_w56_head lin3x04_dec lin3xs6_z_x04_dec lin3x04_exits lin3xs6_z_x04_exits lin3x04_heads lin3xs6_z_x04_heads lin3x04_site lin3x04_step lin3xs6_z_x04_step lin3x04_stop lin3xs6_z_x04_stop lin3x05_case lin3x05_child lin3xs6_z_x05_child lin3x05_guard lin3xs6_z_x05_guard lin3x05_law lin3x05_merge lin3xs6_z_x05_merge lin3x05_site lin3x05_slot lin3x05_stopf lin3xs6_z_x05_stopf lin3x32_frame lin3xs6_z_x32_frame lin3x52_root lin3xs6_z_x52_root lin3y03_gap lin3ya0_z_y03_gap lin3y03_kid lin3ya0_z_y03_kid lin3y03_level lin3ya0_z_y03_level lin3y03_num lin3ya0_z_y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3e41_tow lin3xh0_reg lin3ya0_z_xh0_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xq3_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3xs6_z_v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Local Notation upperP := lin3e223_place.upperP.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation lastMark k u := (wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation entryPrices k z := (lin3e785_join.entryPrices k z lin3e756_wide.Inner).
Theorem zero_kid_step n0 z (src:Q*tape) (TD:tailRel) hh cb X U2 U3 U4 us : let n:=S n0 in let k:=level n in let C:=rootDate k in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 pK k=X -> Z.of_nat (horizonX k)=U2 -> lin3xi2_spent.zeroTwo k ->
 lin3e774_inside.trainPrice (secondD k) (lin3e570_row.rowPrice (secondD k) (initialUpper k) (horizonX k)) ->
 lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true -> childT k U4 us z=true -> lin3w48_c_w12_level.fronts U4 us z=F1 ->
 horizonX k+4<=finalK k -> lin3xq3_rows.thirdUp k ->
 rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q ->
 lin3xq3_bottom.siteLawB n TD -> lin3xs6_z_xq3_bottom.childStopB n TD hh cb ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry n z dst.
Proof.
 intros n k C q Kz K4 Z1 Zc C0 Hh EX E2 Sp Tp Rs Ct Fl T4 Tu First C12 M3 Cq3 Law Stop Start Nx.
 assert (K:7<=k) by (clear -Kz;lia).
 pose proof (lin3ya0_z_w48_c_w17_step.child_dec_rest n z X U2 U3 U4 us Kz K EX E2 Rs Ct FE Fl) as Dec.
 pose proof (proj1 Dec) as E. fold k in E.
 destruct (lin3ya0_z_xq3_edge.zero_arrive n0 z src X U2 U3 U4 us Kz Z1 EX E2 Sp Tp Rs First Nx) as (t & u & r & w & R & edge & W & Ex & Stb & Reach & Site).
 destruct (Law _ edge Site) as (mid & Run & End).
 pose proof (lin3v23_low.low_floorR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z hh cb Kz (proj2 Hh)) as LF.
 pose proof (lin3xs6_z_w37_chain.rows_paidW _ _ _ _ _ _ _ _ _ _ (lin3xs6_z_v23_rows.child_rows_dec4 lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z hh cb 22 FE Kz ltac:(clear;lia) LF Zc Dec)) as Rows.
 pose proof (lin3xs6_z_xq3_chain.front_kid n z TD hh cb Kz Zc C0 (proj2 Hh) Stop First C12 M3 Cq3 Sp T4 Tu Dec) as Front.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 destruct (lin3v23_size.child_floor_stepR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z hh (3*upperP k+7) cb Kz Ev (proj2 Hh)) as (Band & Lo).
 pose proof (lin3z07_cap.limit_room n z Kz E) as Lim.
 assert (E0:k-7-z=0) by (clear -Kz;lia).
 destruct (lin3xs6_z_xq3_chain.child_endB lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n TD hh (3*upperP k+7) cb 22 FE _ (lin3f34_entry.rearRows k z) t u r z (lin3v22_cap.yhiOf n z) (resOf n) w R _ mid
   K K4 Front Rows Lim Stb ltac:(fold k;rewrite E0;exact Ex) ltac:(fold k;rewrite E0,Nat.add_0_r;reflexivity)
   (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
   (fun kd hd y len H=>Lo t u r kd hd y len W H)) as (dst & Run2 & _ & Fin).
 exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
 exists lin3v23_unpaid.lowaU,lin3v23_unpaid.lowbU,hh,(3*upperP k+7),cb. split.
 - refine (lin3xs6_z_i30_top.end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2). exists t,u,r. exact (conj W (conj H1 H2)).
 - split;[exact Band|]. assert (Rc:3*upperP k+7<=3*upperP k+9) by (clear;lia). split.
   + exact (lin3x04_size.hand_factsR36 _ _ n z hh _ cb Kz Ev E Hh (proj2 C0) Rc).
   + intros kd hd y len H. exact (lin3x04_size.hand_winR36 _ _ n z hh _ cb kd hd y len Kz Ev E Hh (proj2 C0) Rc H).
Qed.
Theorem third_up_ok k z X U2 U3 U4 us : 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (horizonX k)=U2 -> lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 lin3ya0_z_w48_c_w11_tests.zeroT k 1 ((U2-9)/4)%Z X=true -> lin3xq3_rows.thirdUp k.
Proof.
 intros K Kz EX E2 T Zu.
 assert (Lo2:(9<=U2)%Z) by (eapply lin3ya0_z_w48_c_w17_rest.parts;eassumption).
 pose proof (lin3ya0_z_w48_c_w17_rest.third_facts k z X U2 U3 U4 us) as TF.
 repeat match type of TF with ?A -> _ => specialize (TF ltac:(assumption)) end. destruct TF as (V3 & J & N9 & Big & Pd & Ma & _).
 pose proof (lin3w48_c_w12_level.length_at _ _ E2 ltac:(clear -E2 Lo2;lia)) as EL.
 unfold lin3xq3_rows.thirdUp. cbv zeta. split;[clear -Big;lia|]. split;[exact J|]. split;[clear -Big;lia|]. split;[exact Pd|]. split;[exact Ma|].
 apply (lin3w11_rows.row_wide k 1 _ _ _ K (lin3w11_rows.row_third k K));[clear -J Big;lia|]. exact (lin3ya0_z_w48_c_w11_tests.zero_test k 1 _ _ X K EX EL Zu).
Qed.
Definition kidZ (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=callZ r in let U2:=row 0 r in let U3:=row 1 r in let U4:=row 2 r in let us:=above z r in
 Nat.eqb (k mod 4) 0 &&& (match gS r with Wide => true | _ => false end) &&& lin3xi2_reg.rootZ r &&& (match gW r with Low2 => true | _ => false end) &&& (gC r mod 4=?3)%Z &&& (U2+4<=?F)%Z
 &&& sizeT k z r &&& stopT k Wide (gQ r) &&& rootT k (gR r) (gC r) &&& gapT k (gC r)
 &&& frontT U4 us z &&& lin3ya0_z_xi2_num.zeroRowT k U2 (F+1)%Z X &&& lin3ya0_z_w48_c_w11_tests.zeroT k 1 ((U2-9)/4)%Z X &&& restF k z X U2 U3 U4 us &&& childT k U4 us z.
Theorem kid_zero n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> kidZ n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H. unfold kidZ in H. cbv zeta in H. set (n:=S n0) in *. set (k:=level n) in *.
 do 14 (apply both in H;let A:=fresh "R" in destruct H as (H & A)). apply Nat.eqb_eq in H. apply Z.eqb_eq in R9. apply Z.leb_le in R8.
 rename R7 into Sz. unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (root_ok k (gR r) (gC r) K R5) as (V & P & RP). destruct (stop_ok k Wide (gQ r) K R6) as (VQ & SP). cbn [stopP] in SP. cbv zeta in SP.
 assert (First:rootFirst k (rootDate k)) by (unfold lin3xi2_reg.rootZ in R11;unfold rootP in RP;cbv zeta in RP;destruct (gR r);try discriminate R11;exact RP).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (gC r) ltac:(clear - A3;lia) V) as EF.
 apply front_ok in R3. rewrite rest_eq in R0.
 destruct (lin3ya0_z_xi2_num.zero_facts k _ _ (row 0 r) K EX EF R2) as (E2 & Zt & _ & Ch).
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 pose proof (third_up_ok k z _ _ _ _ _ K Sz EX E2 R0 R1) as Tu.
 pose proof (lin3ya0_z_y03_gap.gap_ok k (gC r) K P V R4) as Sg.
 destruct (lin3w48_c_w37_level.wide_sides n z Sz P SP) as (Rm & U4 & Ln).
 pose proof (lin3ex4_kid.size_ok k Wide K) as Ho. cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf] in Ho. destruct Ho as (C0 & Hh).
 assert (M3:rootDate k mod 4=3).
 { apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. exact R9. }
 refine (zero_kid_step n0 z src (lin3xq3_bottom.wideTailB n) _ _ _ _ _ _ _ Sz H A5 _ C0 Hh EX E2 Zt Tp R0 R R3 _ Tu First _ M3 _
   (lin3xq3_bottom.wide_child_siteB n z Sz H SP Rm Ln First Sg) (lin3xs6_z_xq3_bottom.wide_child_stopB n z Sz H SP Rm U4 Ln First Sg) Start Nx).
 - clear - A4. lia.
 - fold n k. clear - R8 E2 EF. unfold callZ in R8. lia.
 - fold n k. clear - V A3. lia.
 - fold n k. clear - V VQ A2. lia.
Qed.
Definition zeroOver (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if kidZ n0 z r then true else old n0 z t | _ => old n0 z t end.
Lemma kidZ_route n0 z r : kidZ n0 z r=true -> level (S n0) mod 4=0.
Proof. intro H. unfold kidZ in H. cbv zeta in H. do 14 (apply both in H;destruct H as (H & _)). exact (proj1 (Nat.eqb_eq _ _) H). Qed.
Theorem zero_over_level old : lin3xm8_reg.regSound old -> lin3xm8_reg.regSound (zeroOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold zeroOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (kidZ n0 z r) eqn:E;[exfalso;exact (M (kidZ_route n0 z r E))|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem zero_over_line old : lin3ya0_z_xm8_reg.kidSound old -> lin3ya0_z_xm8_reg.kidSound (zeroOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold zeroOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (kidZ n0 z r) eqn:E;[exact (kid_zero n0 z r src Start Nx E)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem zero_over_keep old n0 z t : old n0 z t=true -> zeroOver old n0 z t=true.
Proof. intro H. unfold zeroOver. destruct t as [r|r|r];try exact H. destruct (kidZ n0 z r);[reflexivity|exact H]. Qed.
Theorem zero_over_new old n0 z r : kidZ n0 z r=true -> zeroOver old n0 z (Reg r)=true.
Proof. intro H. unfold zeroOver. rewrite H. reflexivity. Qed.
End WidthS.
