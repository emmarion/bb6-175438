(* 32 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 TM.
From L3 Require Import c1_to_e25_sim d0_to_e12_ret e101_to_e121_lev e105_to_e608_balance e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e196_to_e205_collision e200_to_i39_walk e202_to_e357_gate e206_to_e742_upper e208_to_e371_end e210_to_e221_start e212_to_e356_via e227_to_e335_child
 e227_to_e610_mature e232_to_e493_land e239_to_e506_start e23_to_e56_k5 e246_to_h81_walk e246_to_i25_sizes e250_to_e406_cover e250_to_xs8_lpass
 e259_to_i38_budget e267_to_e581_range e272_to_e317_one e274_to_e318_result e27_to_e38_up e290_to_e549_weight e291_to_e348_row e292_to_e349_suffix
 e305_to_e311_small e305_to_e568_ratio e306_to_e349_entry e307_to_xi2_seed e308_clock_to_five e309_factors_to_numbers e30_to_e40_chk
 e313_entry_to_entry e313_to_e593_input e315_to_e316_place e315_to_e406_one e318_to_e675_turn e321_quad_to_quad e322_to_e345_three e343_to_e695_law
 e354_to_e490_anchor e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge e472_to_e741_even e491_to_e706_join e51_to_e111_item e52_to_e53_q3
 e58_to_e112_i4 e619_to_zh0_arrive e72_to_e76_stop e74_to_e196_spill e76_to_e121_irr e79_to_e455_front e84_to_zq_form e87_to_e608_exact
 e91_to_e358_tail f02_to_zq_fold z04_to_z09_start z09_to_z09_at1330.
From L3 Require lin3e352_join lin3z08_l3 lin3z08_st lin3z09_run_first lin3z09_run_second.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e353_join.
Import String.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Lemma mod40 (a b:Z) : (a mod 4=(b-1) mod 4 -> b mod 4=0 -> a mod 4=3)%Z.
Proof. intros. lia. Qed.
End lin3e353_join.

Module lin3e356_join.
Import String.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Lemma plus_one (a b:Z) :
 (a mod 4=(b+1) mod 4 -> b mod 4=3 -> a mod 4=0)%Z.
Proof. intros. lia. Qed.
End lin3e356_join.

Module lin3z09_run.
(* Level 4's run, from its two parts. *)
Import lin3r_rules lin3b1_jump lin3s14_ltape lin3z04_num4 lin3z09_script4 lin3z09_start lin3zh_engine lin3z09_same lin3z09_half.
Definition x4s : lscfg := lin3z09_run_first.x4s.
Lemma x4s_eq : x4s = x4d. Proof. exact (x4Y_eq _ _ _ _ _ _ _ _ _ _). Qed.
Lemma x4s_x4e : sdenL x4s -[tm]->* sdenL lin3z09_run_second.x4e.
Proof.
  pose proof (runN_ok (firstn 2588 sc4) lin3z09_run_first.x4s) as H. rewrite (stateb_ok _ _ lin3z09_run_first.first_half) in H.
  exact (evstep_trans _ _ _ _ H (runN_ok (skipn 2588 sc4) half)).
Qed.
End lin3z09_run.

Module lin3z09_blank.
Import lin3r_round lin3r_rules lin3b1_jump lin3s14_ltape lin3e81_i4 lin3e81_inst lin3z04_link lin3zq_rear lin3zq_tail lin3zq_left lin3zq_rest
 lin3z09_run lin3z09_run_second.
Lemma x4_row : sdenL (x4 far4X far4Z) -[tm]->* sdenL lin3z09_run_second.x4e.
Proof. rewrite x4_num, <- x4s_eq. exact x4s_x4e. Time Qed.
(* From the blank tape to the row at chunk 440 of level 4, and from there by laws to the opening of level 5. *)
Theorem blank_opened : exists rear, rear_ok rear /\ opened 1 Fb4 (N.to_nat rear) (lin3e52_even.fzV (N.to_nat 1022327) 0inf) c0.
Proof.
  exact (state_rear _ _ _ 1022327 _ _ (evstep_trans _ _ _ _ lin3z08_st.blank_start3 (evstep_trans _ _ _ _ (progress_evstep _ _ _ lin3z08_l3.l3_sweep_end0)
    (evstep_trans _ _ _ _ (progress_evstep _ _ _ e2_x4) x4_row))) x4e_test (proj1 (N.leb_le 1000016 1022327) eq_refl) (proj1 (N.leb_le 1022327 1049000) eq_refl)).
Time Qed.
End lin3z09_blank.

Module lin3e356_blank_run.
(* the numbers of level 5's opening do not depend on the stop word of level 4 *)
Import Individual62 lin3r_rules lin3e35_kap lin3e96_ind lin3e112_i4 lin3e112_cls lin3e112_join lin3e91_irr lin3e17_val lin3e72_ind lin3e202_blank
 lin3e356_opening lin3e9_unit lin3e196_born lin3e354_birth lin3e328_opening lin3e356_blank lin3zq_rear lin3zq_tail lin3zq_left.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma opened_sum g rr src q F gd c :
 Fb0of 1 (aEBN 1 0%N)=F -> Fb0of 1 (aEBN 1 Fb4)=F -> S (qE 1)=q -> birth_cost (P0K 5) c -> Z.of_nat gd=gDeath 3 (seqL 2) (Fb0of 1 (aEBN 1 Fb4)) (dtsN (S (qE 1))) ->
 open_sum 1 g rr src (Lres 2 (Z.to_N (Fb1I 3 (seqL 2) (Fb0of 1 (aEBN 1 Fb4)) (dtsN (S (qE 1)))))) (opening_width 1 g (Z.of_nat gd) c) ->
 open_sum 1 g rr src (Lres 2 (Z.to_N (Fb1I 3 (seqL 2) F (dtsN q)))) (opening_width 1 g (gDeath 3 (seqL 2) (Fb0of 1 (aEBN 1 0%N)) (dtsN (S (qE 1)))) (cQ (S (P0K 5)))).
Proof.
 intros E0 E4 Q A D T. rewrite (birth_round (P0K 5) c (base_pos 5) A),D,E4,Q in T. rewrite E0,Q. exact T.
Qed.
Theorem blank_sum : exists rear, rear_ok rear /\
 open_sum 1 (N.to_nat rear) beyond c0 bottom5 (blank_width rear).
Proof.
 destruct lin3z09_blank.blank_opened as (rear & R & gd & c & A & D & T).
 exists rear. split;[exact R|].
 exact (opened_sum _ _ _ 3924 _ gd c (l4_Fb0 0%N) (l4_Fb0 Fb4) (f_equal S q1) A D T).
Qed.
End lin3e356_blank_run.

Module lin3e356_join_run.
Import String lin3e354_opening lin3e328_opening lin3e356_blank lin3e356_via.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice
 lin3e316_turn.changed lin3e316_place.place_guard lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA lin3e259_block.indexAt
 lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left lin3e334_record.emitted lin3e324_schedule.prefix5 lin3e96_ind.nnL
 lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS lin3e236_deposit.depositSize lin3e98_frz0.Nfz.
Theorem blank_residue : exists rear u x y b, lin3zq_rear.rear_ok rear /\
 At24 bottom5 c0 u x y b /\
 ((Z.of_nat y+Z.of_nat b) mod 4=(blank_width rear+1) mod 4)%Z.
Proof.
 destruct lin3e356_blank_run.blank_sum as (rear & R & S5).
 destruct (opening_residue rear bottom5 c0 (blank_width rear) R S5)
   as (u & x & y & b & A & B).
 exists rear,u,x,y,b. exact (conj R (conj B A)).
Qed.
End lin3e356_join_run.

Module lin3e350_blank.
Import String lin3e351_via lin3e352_early lin3e352_via lin3e353_via lin3e352_join lin3e354_via lin3e353_join lin3e328_opening lin3e356_join
 lin3e357_gate lin3e350_high.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice
 lin3e316_turn.changed lin3e316_place.place_guard lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA lin3e259_block.indexAt
 lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left lin3e334_record.emitted lin3e324_schedule.prefix5 lin3e96_ind.nnL
 lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS lin3e236_deposit.depositSize lin3e98_frz0.Nfz.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
(* the blank tape's walk through the visits 24 to 640 of the level-5 parent, with the gap's residue *)
Theorem blank_640 : exists R r v g xs a c,
 c0 -[L3]->+ c /\ lin3e349_prepare.Horizon R r v g xs a c /\ (Z.of_nat g mod 4=0)%Z.
Proof.
 destruct lin3e356_join_run.blank_residue as (rear & u & x & y & b & R0 & D & Sum).
 pose proof (plus_one _ _ Sum (sweep_gate rear R0)) as M.
 destruct (via40 bottom5 c0 u x y b D) as (Rt & src & H).
 destruct (via64 bottom5 c0 y b Rt src H) as (rs & a & g & R & dst & E & Cong).
 pose proof (mod40 _ _ Cong M) as A.
 destruct (via120 bottom5 c0 rs a g R dst E) as (b' & h & mid & E1 & Cong1).
 destruct (via128 bottom5 c0 rs a g b' h mid E1) as (r & y' & g' & R' & dst' & D1 & J).
 pose proof (sum_shift _ _ _ _ _ A Cong1 J) as B.
 destruct (via256 bottom5 c0 r y' g' R' dst' D1) as (R2 & a2 & dst2 & E2 & Cong2).
 destruct (via640 bottom5 c0 R2 r y' a2 dst2 E2) as (v & g2 & xs & b2 & dst3 & P & Len & Bound & Stack & Run & Cong3).
 do 7 eexists. split;[exact Run|]. split;[exact (conj P (conj Len (conj Bound Stack)))|].
 exact ltac:(clear - B Cong2 Cong3;lia).
Qed.
End lin3e350_blank.

Module lin3e319_join.
Import lin3e41_tow lin3e41_fin lin3e257_budget lin3e283_live lin3e257_measured lin3e283_request lin3e137_cnt lin3e312_dates lin3e284_shelf
 lin3e268_profile lin3e288_higher lin3e254_loop lin3e251_size lin3e306_link lin3e305_after lin3e307_lag String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque cntA DatedInv full4 scale256 higher lin3e296_ready.ready_at.
Theorem five_entry :
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) (higher 5 14 15 0) 1 in
 exists R R' start top c mid dst,
 c0 -[L3]->+ c /\ c -[L3]->+ mid /\
 DatedInv 1 (cntA 2 true) lin3e328_opening.bottom5 R ds 8 (delayed 8 1 1 1) 80 start mid /\
 mid -[L3]->+ dst /\ c0 -[L3]->+ dst /\
 DatedInv 1 (cntA 2 true) lin3e328_opening.bottom5 R' ds 8 (delayed 8 1 1 2) 144 top dst.
Proof.
 intro ds.
 set (L:=lin3e328_opening.bottom5).
 destruct lin3e350_blank.blank_640 as (Rt & r & v & g & xs & a & c & Run & H & _).
 destruct (lin3e349_prepare.prepare Rt r v g xs a c H) as [_ E].
 destruct (lin3e296_five.fits_seven 7 (le_n _)) as [K I0].
 assert (Look:long_enough 8 1 1 1 100) by (change (3260<=3503);exact (Nat.le_add_r 3260 243)).
 destruct (three_rows_five 2 (le_n _)) as [Reg Gates].
 destruct (train_horizon 7 1 1 1 true L Rt 3 12 13 3 14 15 0 8 1 64
   (brief (full4 5 v g)) c 100 15 scale256 K I0 E (le_n 1) Look Reg Gates)
   as (_ & _ & Budget & _ & _ & R & mid & h & _ & P & First & _ & _ & _ & _ & _ & _ & _ &
       dst & Path & Both & End).
 assert (D:TowD ds).
 { exact (shelf_ok 1 true 144 8 1 14 15 0 3 12 13 3 1 (entry_count 1 1 1) Budget). }
 pose proof (set_lag 1 (cntA 2 true) L _ 3 (d3K 5 12 13 3) (higher 5 14 15 0)
    1 8 1 144 _ dst 1 2 D End) as Last.
 exists R. do 3 eexists. exists c,mid,dst.
 exact (conj Run (conj P (conj First (conj Path (conj (progress_trans _ _ _ _ Run Both) Last))))).
Qed.
End lin3e319_join.

Module lin3e319_cut_run.
Import lin3e41_tow lin3e257_gate lin3e227_upper lin3e259_block lin3e283_scheme lin3e283_live lin3e137_cnt lin3e317_dated lin3e313_travel lin3e313_five
 lin3e288_profile String lin3e319_cut.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e319_join lin3e318_select lin3e318_path.
Local Opaque DatedInv cntA currentR lin3e313_peel.next_cash lin3e314_clock.reject_height lin3e289_level.output lin3e318_probe.choice decision
 at_choice returned.
Theorem blank_cutoff :
 decision row5 middle_cash 24 /\
 exists l Rt top mid row dst,
 let ss:=rows_at stack5 stamp5 195 (currentR 5 8 195) top in
 c0 -[L3]->+ mid /\ DatedInv 1 (cntA 2 true) l Rt stack5 8 stamp5 195 top mid /\
 mid -[L3]->+ row /\ at_target rejected_row stack5 ss 1 Rt row /\
 row -[L3]->* dst /\ c0 -[L3]->+ dst /\ at_choice row5 middle_cash 24 1 stack5 ss Rt dst /\
 ((tollL (dP row5)<=outR row5 middle_cash cut5)%Z ->
   returned 1 (cntA 2 true) l Rt 2 (standard 5 3 3 0) 8 stamp5 195 top mid 0 cut5).
Proof.
 set (l:=lin3e328_opening.bottom5). destruct five_entry as (R & Rt & start & top & c & m & entry & _ & _ & _ & _ & P & H).
 destruct (from_entry l Rt top entry H) as (D & mid & row & dst & Q & End & Path & At & Z0 & Cut & Return).
 pose proof (progress_trans _ _ _ _ P Q) as Run.
 split;[exact D|]. exists l,Rt,(out5 top),mid,row,dst. intro ss.
 refine (conj Run (conj End (conj Path (conj At (conj Z0 (conj _ (conj Cut Return))))))).
 eapply progress_evstep_trans;[exact (progress_trans _ _ _ _ Run Path)|exact Z0].
Qed.
End lin3e319_cut_run.

Module lin3e320_five_run.
Import lin3e27_geo lin3e223_place lin3e221_loop lin3e263_age lin3e283_age lin3e137_cnt lin3e312_block lin3e289_level lin3e284_shelf lin3e268_profile
 lin3e314_root lin3e288_higher lin3e312_cut lin3e302_pure lin3e309_factors String lin3e319_join lin3e319_cut lin3e320_input lin3e320_five.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque factor vL lamNext lin3e259_block.currentR lin3e313_peel.next_cash lin3e283_live.DatedInv cntA lam2 muL lin3e39_inst.lamT
 lin3e39_inst.kapT upperP root_value.
Theorem actual_weight :
 (lamNext lam2*lam2^102)*mid_value=
 factor (upperP 5) lam2*muL lam2^101*root_value 5 8 192.
Proof.
 set (l:=lin3e328_opening.bottom5). destruct five_entry as (R & Rt & start & top & c & m & entry & _ & _ & _ & _ & P & H).
 destruct (lin3e314_root.paid_prefix 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top entry 48
   (le_n 5) ltac:(clear;lia) ltac:(change (48<64)%nat;clear;lia)
   (fun i I0=>three_rows_five i (le_S _ _ I0)) (proj2 (five_cutoff 48) ltac:(clear;lia)) H)
   as (dst & _ & T).
 pose proof (shelf_ok 1 true 192 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia)
    (dated_budget _ _ _ _ _ _ _ _ _ _ T)) as L.
 unfold mid_value. rewrite same_middle.
 pose proof (root_product 1 (cntA 2 true) l Rt 3 12 13 3 (map (higher 5 14 15 0) (seq 0 1))
   8 stamp5 192 (output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 48) dst L T eq_refl) as X.
 cbv zeta in X. change (level 1) with 5%nat in X.
 change (countAt (source stamp5) 192) with 102%nat in X. exact X.
Qed.
End lin3e320_five_run.

Module lin3e321_band_run.
Import lin3e27_geo lin3e302_pure lin3e309_factors lin3e223_place lin3e320_five lin3e321_band.
Local Open Scope Z_scope.
Local Opaque lin3e321_quad.Kscale lin3e321_poly.magC lin3e321_rate.gainC lam2 lin3e308_narrow.meter factor lin3e321_poly.tok lin3e321_poly.mag.
Lemma five_link :
 (lamNext lam2*lam2^102)*mid_value=muL lam2^101*transfer 5 8 192.
Proof.
 rewrite lin3e320_five_run.actual_weight. unfold transfer. generalize (factor (upperP 5) lam2),(muL lam2^101),(root_value 5 8 192). intros. ring.
Qed.
End lin3e321_band_run.

Module lin3e321_compare_run.
Import lin3e27_geo lin3e321_quad lin3e320_five lin3e321_band lin3e321_compare.
Local Open Scope Z_scope.
Lemma up j b :
 num j*muL lam2^101*(1005*Cscale)<=Rscale*(lamNext lam2*lam2^102)*deno j b ->
 num j*mid_value<=deno j b*unit_size 5.
Proof.
 refine (compare_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 five_band) lin3e321_band_run.five_link).
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - unfold unit_size. apply Z.pow_nonneg;lia.
 - apply Z.pow_nonneg;unfold muL,lam2;lia.
 - unfold num. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.pow_nonneg;vm_compute;discriminate.
Qed.
Lemma down j b :
 Rscale*(lamNext lam2*lam2^102)*deno j b<=num j*muL lam2^101*(995*Cscale) ->
 deno j b*unit_size 5<=num j*mid_value.
Proof.
 refine (compare_down _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 five_band) lin3e321_band_run.five_link).
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - apply Z.ltb_lt;vm_compute;reflexivity.
 - unfold unit_size. apply Z.pow_nonneg;lia.
 - apply Z.pow_nonneg;unfold muL,lam2;lia.
 - unfold num. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.pow_nonneg;vm_compute;discriminate.
Qed.
End lin3e321_compare_run.

Module lin3e321_numbers.
Import lin3e320_five lin3e321_band lin3e321_compare.
Local Open Scope Z_scope.
Lemma marker11 : num 11*mid_value<=deno 11 249*unit_size 5.
Proof. apply lin3e321_compare_run.up. apply Z.leb_le. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma marker12 : deno 12 900*unit_size 5<=num 12*mid_value.
Proof. apply lin3e321_compare_run.down. apply Z.leb_le. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma marker13 : num 13*mid_value<=deno 13 4000*unit_size 5.
Proof. apply lin3e321_compare_run.up. apply Z.leb_le. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma marker14 : deno 14 15000*unit_size 5<=num 14*mid_value.
Proof. apply lin3e321_compare_run.down. apply Z.leb_le. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
End lin3e321_numbers.

Module lin3e322_guard_run.
Import lin3e320_five lin3e321_numbers lin3e319_cut lin3e316_place lin3e313_five lin3e257_gate lin3e322_half lin3e322_guard.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e27_geo.muL lin3e27_geo.vL lin3e321_band.unit_size lin3e9_unit.AP lin3e227_upper.tollL
 lin3e321_compare.num lin3e321_compare.deno.
Theorem middle_tests :
 roomR row5 middle_cash 11 /\ ~roomR row5 middle_cash 12 /\
 place_guard row5 middle_cash 14.
Proof.
 exact (marker_tests 5 12 13 3 middle_cash mid_value ltac:(lia) middle_half eq_refl
     marker11 marker12 marker13 marker14).
Qed.
End lin3e322_guard_run.

Module lin3e322_indices.
Import lin3e27_geo lin3e257_gate lin3e41_tow lin3e313_index lin3e34_tr.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma threshold_cut d r n i :
 (2<=dlam d)%Z -> (0<=vL (dlam d) (dkap d) r)%Z ->
 S i<=n -> roomR d r i -> ~roomR d r (S i) ->
 first_bad d r n=S i.
Proof.
 intros L V B A C.
 assert (N:~roomR d r n).
 { intro H. exact (C (capS_anti _ _ _ _ n (S i) L (conj V (Z.le_refl _)) B H)). }
 destruct (cut_at d r n L V N) as [J E].
 pose proof (proj2 (E i) A).
 assert (U:~S i<first_bad d r n) by exact (fun X=>C (proj1 (E (S i)) X)).
 lia.
Qed.
Local Open Scope Z_scope.
Lemma positive_for_cut l k M r i :
 2<=l -> 0<=k -> 0<=M -> 0<=i ->
 ~muL l^i*vL l k r<=l^i*vL l k M ->
 0<=vL l k r.
Proof.
 intros L K A I0 N. apply Z.nlt_ge. intro H. apply N.
 eapply Z.le_trans with 0.
 - apply Z.mul_nonneg_nonpos;[apply Z.pow_nonneg;unfold muL;lia|lia].
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|unfold vL;nia].
Qed.
Local Open Scope nat_scope.
Local Opaque first_bad vL outR.
End lin3e322_indices.

Module lin3e322_indices_run.
Import lin3e40_w4 lin3e318_three lin3e319_cut lin3e313_five lin3e313_index lin3e322_indices.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque first_bad lin3e316_place.place_guard lin3e318_probe.choice lin3e27_geo.vL lin3e257_gate.outR.
Theorem blank_indices :
 first_bad row5 middle_cash 24=12 /\ cut5=14.
Proof.
 destruct lin3e322_guard_run.middle_tests as (Low & High & G).
 split.
 - pose proof (middle_rapid 5 12 13 3 ltac:(lia)) as (_ & K & A & _).
   exact (threshold_cut row5 middle_cash 24 11 (lamT_ge 1)
     (positive_for_cut _ _ _ _ 12 (lamT_ge 1) K A ltac:(clear;lia) High)
     ltac:(clear;lia) Low High).
 - destruct (proj1 lin3e319_cut_run.blank_cutoff) as (_ & _ & _ & Only & _).
   exact (eq_sym (proj1 (proj1 (Only 14 ltac:(clear;lia)) G))).
Qed.
End lin3e322_indices_run.

Module lin3e322_return_run.
Import lin3e319_cut lin3e313_five lin3e313_index lin3e318_path lin3e317_nine lin3e319_join lin3e288_profile lin3e257_measured lin3e316_turn
 lin3e283_live lin3e137_cnt lin3e259_block lin3e38_up lin3e315_run lin3e283_scheme lin3e317_dated String lin3e322_return.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque DatedInv currentR cntA lin3e318_probe.choice first_bad lin3e257_gate.outR at_choice changed lin3e316_place.place_guard.
Theorem blank_paid :
 first_bad row5 middle_cash 24=12 /\ cut5=14 /\
 exists l Rt top mid contact,
 let ss:=rows_at stack5 stamp5 195 (currentR 5 8 195) top in
 c0 -[L3]->+ mid /\ DatedInv 1 (cntA 2 true) l Rt stack5 8 stamp5 195 top mid /\
 c0 -[L3]->+ contact /\ at_choice row5 middle_cash 24 1 stack5 ss Rt contact /\
 returned 1 (cntA 2 true) l Rt 2 (standard 5 3 3 0) 8 stamp5 195 top mid 0 14.
Proof.
 destruct lin3e322_indices_run.blank_indices as [I0 J].
 destruct (proj2 lin3e319_cut_run.blank_cutoff) as (l & Rt & top & mid & row & contact & P & T & _ & _ & _ & Q & At & R).
 rewrite J in R.
 split;[exact I0|]. split;[exact J|].
 exists l,Rt,top,mid,contact. intro ss.
 exact (conj P (conj T (conj Q (conj At (R (proj2 (proj2 (proj2 lin3e322_guard_run.middle_tests)))))))).
Qed.
Theorem blank_1696 :
 exists l Rt st es ts dst, List.length (rsOf (remaining st 14))=10 /\
 c0 -[L3]->+ dst /\
 DatedInv 1 (cntA 2 true) l (changed row5 middle_cash st 14 es ts Rt)
   [lowD 5 3] 8 stamp5 196 post196 dst.
Proof.
 set (l:=lin3e328_opening.bottom5). destruct five_entry as (R & Rt & start & top & c & m & entry & _ & _ & _ & _ & P & H).
 destruct (nine_reset l Rt top entry H (proj2 (proj2 lin3e322_guard_run.middle_tests)))
   as (st & es & ts & dst & M & Run & End).
 exists l,Rt. exists st. exists es. exists ts. exists dst.
 exact (conj M (conj (progress_trans _ _ _ _ P Run) End)).
Qed.
End lin3e322_return_run.

Module lin3e339_entry_run.
Import lin3e38_up lin3e11_inv lin3e223_place lin3e338_six lin3e322_return lin3e319_cut lin3e339_small lin3e336_rows lin3e339_entry.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e259_block.currentR lin3e316_cross.valid_writes lin3e41_tow.Firstd entry_row.
Theorem three_left : length first_three=3 /\ marks_ok (upperP 5) first_three.
Proof.
 destruct lin3e322_return_run.blank_1696 as (l & Rt & st & es & ts & dst & _ & _ & D).
 destruct (older_row 1 _ l _ 3 8 stamp5 196 post196 dst D) as (M & V & F).
 change (length (rsOf entry_row)=104) in M.
 pose proof (before196 (rsOf entry_row) V F ltac:(rewrite M;lia)) as H.
 unfold first_three,gapsOf. split;[rewrite length_map,skipn_length,M;reflexivity|].
 unfold marks_ok,gapsOf in *. rewrite <-skipn_map.
 change (marks_ok (upperP 5) (gapsOf (upperP 5) (rsOf entry_row))) in H.
 unfold marks_ok,gapsOf in H.
 match type of H with Forall _ ?xs => rewrite <- (firstn_skipn 101 xs) in H end.
 rewrite Forall_app in H. exact (proj2 H).
Qed.
End lin3e339_entry_run.

Module lin3e339_price.
Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e321_band lin3e321_compare lin3e305_room lin3e40_w4 lin3e227_upper lin3e318_ratio lin3e316_cross
 lin3e257_gate lin3e41_tow lin3e322_scale lin3e41_fin lin3e336_bounds.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Opaque lamT kapT muL vL lin3e9_unit.AP tollL num deno.
Lemma middle_bounds ka a b c r V :
 let d:=d3K ka a b c in
 (3<=ka)%nat -> 2*kapT ka 1<=lamT 1*unit_size ka ->
 V=vL (lamT 1) (kapT ka 1) r ->
 num 13*V<=deno 13 4000*unit_size ka ->
 deno 14 15200*unit_size ka<=num 14*V ->
 num 14*V<=deno 14 16000*unit_size ka ->
 fits_before d r 14 (5*unit_size ka) /\
 4*unit_size ka<=outR d r 14-tollL (dP d)<8*unit_size ka.
Proof.
 intros d K Half -> H J U.
 assert (Large:10000<=lamT 1) by (vm_compute;discriminate).
 pose proof (lamT_ge 1) as L.
 destruct (price_room (PL ka 2) (lamT 1) (kapT ka 1) (regPL ka 2 K) Large
    (kap_all ka 1 K) Half) as (W & T & V & Z0).
 split.
 - exact (cap_up _ _ _ _ _ _ _ L W H).
 - pose proof (over_bound d r 14 _ L (cap_down _ _ _ _ _ _ _ L T J)) as Lo.
   pose proof (under d r 14 _ L (cap_up _ _ _ _ _ _ _ L V U)) as Hi.
   fold (unit_size ka) in Lo,Hi,Z0. change (dP d) with (PL ka 2). clear -Lo Hi Z0. lia.
Qed.
End lin3e339_price.

Module lin3e339_price_run.
Import lin3e320_five lin3e321_band lin3e321_numbers lin3e227_upper lin3e319_cut lin3e316_cross lin3e313_five lin3e257_gate lin3e41_tow lin3e322_half
 lin3e339_price.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e27_geo.muL lin3e27_geo.vL lin3e9_unit.AP tollL lin3e321_compare.num lin3e321_compare.deno.
Theorem middle_price :
 fits_before row5 middle_cash 14 (5*unit_size 5) /\
 4*unit_size 5<=outR row5 middle_cash 14-tollL (dP row5)<8*unit_size 5.
Proof.
 refine (middle_bounds 5 12 13 3 middle_cash mid_value ltac:(lia) middle_half eq_refl marker13 _ _).
 - apply lin3e321_compare_run.down. apply Z.leb_le. vm_compute. reflexivity.
 - apply lin3e321_compare_run.up. apply Z.leb_le. vm_compute. reflexivity.
Qed.
End lin3e339_price_run.

Module lin3e339_witness.
Import lin3e41_tow lin3e38_up lin3e137_cnt lin3e312_block lin3e284_shelf lin3e313_five lin3e288_profile String lin3e315_witness lin3e319_cut.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e259_block.currentR lin3e283_live.DatedInv Firstd InvLd LvD.
Theorem actual_middle : LvD row5 /\ exists st,
 InvLd row5 st /\ Firstd row5 middle_cash (rsOf st) /\ List.length (rsOf st)=24.
Proof.
 destruct (proj2 (proj2 lin3e322_return_run.blank_paid)) as (l & Rt & top & mid & contact & _ & T & _).
 pose proof (dated_budget 1 (cntA 2 true) l Rt stack5 8 stamp5 195 top mid T) as J.
 pose proof (shelf_ok 1 true 195 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia) J) as L.
 destruct (dated_witness 2 (standard 5 3 3 0) 1 (cntA 2 true) l Rt 8 stamp5 195 top mid 1
   (ex_intro _ 3 eq_refl) L T ltac:(clear;lia)) as [D [st [_ E]]].
 exact (conj D (ex_intro _ st E)).
Qed.
End lin3e339_witness.

Module lin3e339_middle_run.
Import lin3e38_lvl lin3e319_cut lin3e313_five lin3e336_rows lin3e339_witness lin3e339_middle.
Local Open Scope nat_scope. Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR middle_cash lin3e41_tow.InvLd lin3e41_tow.Firstd lin3e339_middle.next_pay lin3e339_middle.next_marks.
Theorem middle_marks :
 marks_ok (PL 5 2) (next_marks row5 middle_cash 14) /\
 end_ok (PL 5 2) (next_pay row5 middle_cash 14).
Proof.
 destruct actual_middle as [D [st [A [F M]]]].
 exact (middle_scale 5 12 13 3 middle_cash st 14 ltac:(clear;lia) res_middle
   D A F ltac:(clear -M;rewrite M;lia)
   (proj2 (proj2 lin3e322_guard_run.middle_tests)) (proj1 lin3e339_price_run.middle_price) (proj2 lin3e339_price_run.middle_price)).
Qed.
End lin3e339_middle_run.

Module lin3e340_dated_run.
Import lin3e137_cnt lin3e312_block lin3e284_shelf lin3e268_profile lin3e313_five String lin3e319_cut lin3e340_class lin3e336_rows lin3e38_lvl
 lin3e340_dated.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque mark lin3e261_pay.payment lin3e259_origin.recover lin3e257_gate.outR lin3e283_live.DatedInv lin3e41_tow.InvLd lin3e41_tow.Firstd.
Local Transparent lin3e259_block.currentR.
Theorem actual_payment : mark (PL 5 2) paid195.
Proof.
 destruct (proj2 (proj2 lin3e322_return_run.blank_paid)) as (l & Rt & top & mid & contact & _ & T & _).
 pose proof (dated_budget 1 (cntA 2 true) l Rt stack5 8 stamp5 195 top mid T) as J.
 pose proof (shelf_ok 1 true 195 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia) J) as L.
 exact (tower_mark 1 (cntA 2 true) l Rt 3 8 stamp5 195 top mid row5 [higher 5 14 15 0 0]
    res5 L T (proj1 five_send) (proj1 (proj2 (proj2 five_send)))).
Qed.
End lin3e340_dated_run.

Module lin3e342_mix_run.
Import lin3e41_tow lin3e38_lvl lin3e319_cut lin3e313_five lin3e336_rows lin3e339_middle lin3e336_front lin3e340_pack lin3e340_dated lin3e338_six
 lin3e316_turn lin3e316_place lin3e340_item lin3e342_mix.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque next_marks next_pay lin3e339_entry.first_three paid195 lin3e340_class.mark marks_ok end_ok behind.
Theorem join_border st es ts Rt tail :
 rest_classes tail (behind row5 es st ts 14 Rt) ->
 rest_classes (border::tail) (below_six (changed row5 middle_cash st 14 es ts Rt)).
Proof.
 intro S0. unfold border. rewrite top_split,mid_split.
 destruct lin3e339_entry_run.three_left as [L T]. destruct lin3e339_middle_run.middle_marks as [M E].
 assert (H:marks_ok (PL 5 2) (paid195::next_marks row5 middle_cash 14))
   by (constructor;[exact lin3e340_dated_run.actual_payment|exact M]).
 assert (B:1<=PL 5 2) by (pose proof (proj1 (regPL 5 2 ltac:(clear;lia)));lia).
 pose proof (mixed_suffix _ _ _ _ _ _ _ B T H E S0) as K.
 rewrite L in K. cbn [length] in K. rewrite mid_len,one_mark in K.
 change (dP row5) with (PL 5 2). exact K.
Qed.
End lin3e342_mix_run.

Module lin3e343_gap_run.
Import lin3e221_loop lin3e312_block lin3e284_shelf String lin3e319_cut lin3e340_class lin3e42_fast lin3e38_lvl lin3e339_middle lin3e320_input
 lin3e328_opening lin3e221_start lin3e341_stored lin3e343_before lin3e343_gap.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque mark lin3e343_read.stored lin3e343_read.report lin3e313_peel.next_cash lin3e283_live.DatedInv lin3e283_test.canPay
 lin3e259_block.currentR lin3e257_gate.scaleR lin3e137_cnt.cntA.
Theorem paid191 : mark (PL 5 3) high_gap.
Proof.
 destruct lin3e319_join.five_entry as (R & Rt & start & top & c & m & entry & _ & _ & _ & _ & _ & H).
 destruct (before191 bottom5 Rt top entry H) as (Pay & dst & _ & T).
 pose proof (dated_budget 1 count5 bottom5 Rt stack5 8 stamp5 191 (top191 top) dst T) as J.
 unfold count5 in J. pose proof (shelf_ok 1 true 191 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia) J) as L.
 pose proof (carry_at 1 count5 bottom5 Rt 3 row5 high5 [] 8 stamp5 191 (top191 top) dst ask191
    (regA_PL 5 2 ltac:(clear;lia)) res_middle L T eq_refl eq_refl Pay) as A.
 cbv zeta in A. change (level 1) with 5 in A.
 rewrite <- (root_step 191) in A. unfold high_gap. rewrite same_middle. exact A.
Qed.
End lin3e343_gap_run.

Module lin3e343_return_run.
Import lin3e41_tow lin3e221_start lin3e259_block lin3e283_scheme lin3e283_live lin3e316_turn lin3e257_measured lin3e312_block lin3e284_shelf
 lin3e313_five lin3e317_nine String lin3e343_return.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e322_return lin3e319_cut lin3e341_stored lin3e343_view lin3e341_back lin3e341_return.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e340_class.mark lin3e343_read.stored lin3e257_budget.brief lin3e343_read.report lin3e313_peel.next_cash rows_at Back
 lin3e137_cnt.cntA changed lin3e316_place.place_guard DatedInv.
Theorem paid_return l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp5 144 top c ->
 exists st es ts dst, PaidBack st es ts (out5 top) /\ c -[L3]->+ dst /\
 DatedInv 1 count5 l (changed row5 middle_cash st 14 es ts Rt)
   [lowD 5 3] 8 stamp5 196 post196 dst.
Proof.
 intro T.
 pose proof (nine_return l Rt top c T (proj2 (proj2 lin3e322_guard_run.middle_tests))) as Y.
 destruct Y as (mid & P & X & Return).
 destruct Return as (es & low & st & ts & dst & E & Len & Rows & _ & Run & End).
 pose proof (dated_budget 1 count5 l Rt stack5 8 stamp5 195 (out5 top) mid X) as J.
 pose proof (shelf_ok 1 true 195 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia) J) as L.
 change ([row5;high5]=row5::es) in E.
 assert (EE:es=[high5]) by exact (eq_sym (f_equal (@tl ldat) E)).
 change (rows_at stack5 stamp5 195 (currentR 5 8 195) (out5 top)=List.app low (st::ts)) in Rows.
 destruct X as [S0 [I0 _]].
 change (scheduled stack5 (rows_at stack5 stamp5 195 (currentR 5 8 195) (out5 top)) stamp5 195 (out5 top)) in S0.
 change (TInv stack5 (rows_at stack5 stamp5 195 (currentR 5 8 195) (out5 top))) in I0.
 rewrite Rows in S0,I0.
 exists st,es,ts,dst. split.
 { split;[exact (back195 low st es ts (out5 top) EE Len L S0 I0)|].
   rewrite (second_payment (lowD 5 3) row5 high5 [] stamp5 195 (currentR 5 8 195) (out5 top)
     low st ts Len Rows).
   exact lin3e343_gap_run.paid191. }
 split;[exact (progress_trans _ _ _ _ P Run)|].
 rewrite one_cash,one_reset,std_low,std_mid in End.
 exact End.
Qed.
End lin3e343_return_run.

Module lin3e345_join_run.
Import String lin3e319_cut lin3e313_five lin3e221_loop lin3e316_turn lin3e283_live lin3e322_return lin3e325_five lin3e221_start lin3e324_schedule
 lin3e327_plan lin3e328_opening.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e329_single lin3e206_single lin3e330_five lin3e334_five lin3e337_keep lin3e337_depth lin3e338_stack lin3e338_six lin3e343_return.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Opaque DatedInv lin3e259_block.currentR lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice changed
 lin3e316_place.place_guard five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA lin3e259_block.indexAt lin3e259_block.waitingAt lin3e96_ind.Lres
 lin3e326_suffix.last_left lin3e334_record.emitted prefix5 lin3e96_ind.nnL lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG
 lin3e94_trunc.TrS tail5 all6 Keep leftover rest_row lin3e316_place.behind lin3e341_back.Back.
Theorem at_payment Rt top src : c0 -[L3]->+ src ->
 DatedInv 1 count5 bottom5 Rt stack5 8 stamp5 144 top src ->
 exists dst R st es ts,
 PaidBack st es ts (out5 top) /\
 all6 (below_six (changed row5 middle_cash st 14 es ts Rt)) R /\ c0 -[L3]->+ dst /\
 single 2 actualFb 3 g5 [] (runs5 placed5 R) dst.
Proof.
 intros Start H.
 destruct (lin3e343_return_run.paid_return bottom5 Rt top src H) as (st & es & ts & entry & M & Q & D).
 pose proof (progress_trans _ _ _ _ Start Q) as P.
 set (base:=below_six (changed row5 middle_cash st 14 es ts Rt)).
 pose proof (keep_root 1 count5 bottom5 _ 3 8 stamp5 196 post196 entry
    prefix5 (tail5 base) eq_refl (empty_stack base) D) as R.
 destruct (tracked_depth 6 ltac:(clear;lia)
    1 count5 bottom5 3 8 prefix5 (tail5 base) (all6 base) 196 entry 5 1953 1737 108 433 1739 five_plan
    ltac:(clear;lia) ltac:(clear;change (5<8);lia) (rows_ready base) split5 (final_row base) fit_last
    ltac:(clear;lia) eq_refl (proj1 plan_size) eq_refl tail_count eq_refl eq_refl
    tail_price plan_ok R) as (dst & Run & End).
 destruct End as (R0 & Near & End).
 rewrite (proj2 plan_size) in End.
 exists dst,R0,st,es,ts. split;[exact M|].
 split; [exact Near|]. split; [exact (progress_trans _ _ _ _ P Run)|].
 apply (retain_single 2 actualFb 3 g5 (runs5 placed5 R0) dst eq_refl ltac:(clear;lia)).
 rewrite last_index. unfold g5,runs5,h5,f5,placed5. change (level 1) with 5 in End.
 unfold bottom5 in End. unfold actualFb. exact End.
Qed.
Local Opaque single below_six lin3e336_front.rest_classes PaidBack.
End lin3e345_join_run.

Module lin3e406_tail_run.
Import String lin3e328_opening lin3e406_tail.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e329_single lin3e330_five lin3e334_five lin3e338_stack lin3e338_segment lin3e332_result lin3e342_mix lin3e344_last lin3e345_high
 lin3e345_join lin3e346_dated lin3e349_entry lin3e349_prepare lin3e358_cover lin3e358_tail lin3e395_tail lin3e406_cover lin3e406_band.
Local Open Scope list_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice
 lin3e316_turn.changed lin3e316_place.place_guard lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA lin3e259_block.indexAt
 lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left lin3e334_record.emitted lin3e324_schedule.prefix5 lin3e96_ind.nnL
 lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS lin3e206_single.single all6 lin3e316_place.behind
 lin3e338_six.below_six lin3e336_front.rest_classes lin3e343_return.PaidBack Charges.
Theorem tag640 R0 r v g xs a src :
 c0 -[L3]->+ src -> Horizon R0 r v g xs a src -> (Z.of_nat g mod 4=0)%Z ->
 tagged_sweep.
Proof.
 intros Start H0 M.
 destruct (good_entry R0 r v g xs a src Start H0 M) as (Rt & top & dst & Run & D & V & T).
 pose proof (frozen144 bottom5 Rt top dst D V) as H.
 pose proof (charge144 bottom5 Rt top dst D) as A.
 destruct (lin3e345_join_run.at_payment Rt top dst Run D) as (c & R & st & es & ts & B & Six & P & S1).
 pose proof (both_high _ _ A H) as C.
 pose proof (ends_paid st es ts _ _ B C T) as J.
 destruct (objects5 placed5 R) as (its & Obj & F).
 destruct (marked_sweep 3%Z level_price 2 actualFb 3 g5 [] (runs5 placed5 R) c _ eq_refl S1
  (aligned_mod actualFb _ _ _ Obj F
   (continue_with six_classes (border::final_three) R _ Six
     (lin3e342_mix_run.join_border st es ts Rt final_three J)))) as (k & total & Q & Sw & Price & Cap & Vol & Eq).
 exists k,total. split;[exact (progress_trans _ _ _ _ P Q)|]. split;[exact Sw|].
 split;[exact (conj (binary_price _ _ Price) (cap_sweep (N.to_nat 16411559) actualFb _ ltac:(rewrite N_nat_Z;discriminate) Cap))|].
 split;[exact Vol|exact Eq].
Qed.
End lin3e406_tail_run.

Module lin3e406_via.
Import String lin3e351_via lin3e352_early lin3e352_via lin3e353_via lin3e352_join lin3e354_via lin3e353_join lin3e328_opening lin3e356_join
 lin3e357_gate lin3e350_high lin3e406_tail.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice
 lin3e316_turn.changed lin3e316_place.place_guard lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA lin3e259_block.indexAt
 lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left lin3e334_record.emitted lin3e324_schedule.prefix5 lin3e96_ind.nnL
 lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS lin3e236_deposit.depositSize lin3e98_frz0.Nfz.
Theorem blank_tagged : tagged_sweep.
Proof.
 destruct lin3e350_blank.blank_640 as (R & r & v & g & xs & a & c & Run & H & M).
 exact (lin3e406_tail_run.tag640 R r v g xs a c Run H M).
Qed.
End lin3e406_via.

Module lin3e406_entry_run.
Import Individual62 lin3r_rules lin3e35_kap lin3e358_buffer lin3e358_entry lin3e395_entry lin3e329_single lin3e406_via lin3e406_entry.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e93_sweep.p4 lin3e197_guard.minGap lin3e91_chain.thrD room_after six_entry.
Theorem tagged_entry :
 exists gd, c0 -[tm]->+ six_entry gd /\ room_after 2 gd (3*reserve6) /\
 Z.of_nat gd<=ceiling6 /\ Z.of_nat gd mod 4=offset6.
Proof.
 destruct blank_tagged as (c & total & Run & Form & [Cost Cap] & Input & Value).
 destruct (enter_regular 2 (N.to_nat 16411559) c (3*reserve6)
    (nonnegative_scale (N.to_nat 16411559-16)) Form (Z.le_trans _ _ _ price_credit Cost)) as (gd & A & Eq & R).
 exists gd. split;[exact (progress_trans _ _ _ _ Run A)|]. split;[exact R|].
 split.
 2: { rewrite Eq,Value. exact (offset_mod 2 actualFb (N.to_nat 16411559) total Input). }
 refine (bounded_death 2 _ c gd _ _ Eq Cap).
 - clear. lia.
 - clear. assert (W:Z.of_nat (P0K (S (S 2)+2))=31399) by (vm_compute;reflexivity).
   apply Nat2Z.inj_le. rewrite W. lia.
Qed.
End lin3e406_entry_run.

Module lin3e406_one_run.
Import Individual62 lin3r_rules lin3e358_buffer lin3e358_entry lin3e395_entry lin3e406_one.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem entry_one :
 exists gd, c0 -[tm]->+ six_entry gd /\ room_after 2 gd (3*reserve6) /\
 Z.of_nat gd<=ceiling6 /\ Z.of_nat gd mod 4=1.
Proof. pose proof lin3e406_entry_run.tagged_entry as A. rewrite offset_one in A. exact A. Qed.
End lin3e406_one_run.

Module lin3zh1_entry.
(* The real entry of level 6 satisfies Inv6 and fits6: from lin3e406_one_run.entry_one, train q=16411559, digit 1. *)
Import Individual62.
Local Open Scope nat_scope.
Definition q6 := N.to_nat 16411559.
Local Opaque N.to_nat lin3e93_sweep.p4 Nat.sub.
Lemma pk6 : Z.of_nat (lin3e35_kap.P0K 6)=31399%Z. Proof. vm_compute. reflexivity. Qed.
Local Opaque lin3e35_kap.P0K lin3e358_entry.room_after.
Lemma sizes6 : Z.of_nat (lin3zh0_arrive.p6 6)=15983280%Z /\ Z.of_nat (lin3zh0_arrive.e6 6)=32060764%Z /\ Z.of_nat (lin3e476_step.jump_at 6)=1915482%Z.
Proof.
 pose proof pk6 as P. destruct (lin3zh0_arrive.prices6 6) as [A B]. pose proof (lin3zh0_arrive.size6 6) as C.
 pose proof (proj1 (lin3e596_reserve.reserve_prices 6)) as D. pose proof (lin3e514_deficit.exponent_distance 6) as E.
 assert (U:lin3e514_deficit.upstairs 6=32*lin3e35_kap.P0K 6+72) by (unfold lin3e514_deficit.upstairs,lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK;lia).
 unfold lin3e20_zone.PEof in E. lia.
Qed.
Lemma digit1 g : (Z.of_nat g mod 4=1)%Z -> g mod 4=1.
Proof. intro D. pose proof (Nat2Z.inj_mod g 4) as E. change (Z.of_nat 4) with 4%Z in E. lia. Qed.
Lemma width6 : Z.of_nat q6=16411559%Z. Proof. unfold q6. rewrite N_nat_Z. reflexivity. Qed.
Lemma reserve_big q : Z.of_nat q=16411559%Z -> lin3e502_close.reserve_fits 2 false q /\ lin3zh0_arrive.p6 (lin3e221_loop.level 2)+3<=lin3e476_step.reserve_at false q.
Proof.
 intro Q. destruct sizes6 as (S1 & S2 & S3). unfold lin3e502_close.reserve_fits. change (lin3e221_loop.level 2) with 6. unfold lin3e476_step.reserve_at.
 pose proof (lin3e371_tower.tower_formula 6) as T. pose proof lin3e359_scale.scale_six as N. lia.
Qed.
Lemma fits_big q gd : Z.of_nat q=16411559%Z -> (Z.of_nat gd<=lin3e93_sweep.p4 (q+9+2))%Z -> lin3zh0_arrive.fits6 6 false q gd.
Proof.
 intros Q C. destruct sizes6 as (S1 & S2 & S3). unfold lin3zh0_arrive.fits6,lin3e476_step.reserve_at,lin3e618_range.sizeLimit. split;[lia|]. split;[lia|].
 eapply Z.le_trans;[exact C|]. apply lin3e216_room.compare_p4. lia.
Qed.
Theorem entry6 : exists gd (src:Q*tape),c0 -[lin3r_rules.tm]->+ src /\ gd mod 4=1 /\ lin3zh0_arrive.Inv6 2 false q6 gd 1 src /\ lin3zh0_arrive.fits6 6 false q6 gd.
Proof.
 destruct lin3e406_one_run.entry_one as (gd & Run & Room & Cap & Dig). pose proof (digit1 gd Dig) as D. destruct (reserve_big q6 width6) as (F & P).
 exists gd,(lin3e358_entry.six_entry gd). split;[exact Run|]. split;[exact D|]. split;[|exact (fits_big q6 gd width6 Cap)].
 exact (conj (le_n _) (conj Run (conj F (conj Room (conj eq_refl (conj P (eq_sym D))))))).
Qed.
End lin3zh1_entry.
