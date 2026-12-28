(* 5 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk c5_root_to_root c5_to_c5_start c5_to_f84_kind c5_to_i31_laws c5_to_xv5_slot d0_to_e18_cycle e109_to_e112_i4
 e110_to_e766_turn e112_to_e216_room e121_to_e202_path e122_to_i44_rear e197_to_e356_size e206_to_e618_low e210_to_e690_price e221_to_e308_gate
 e225_to_e226_exit e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up e311_to_e525_entry e318_to_i23_rows e38_to_e239_charge e39_to_w48_pow
 e415_to_e415_join e445_to_i49_final e478_to_e478_gen e494_to_h10_route e495_to_e498_short e508_to_e510_size e50_to_e87_run e53_to_e231_rear e556_to_i44_tape
 e573_to_e601_four e595_to_e595_mass e623_to_w03_size e687_to_i18_cap e724_to_xv5_poly e726_to_xu2_inst e764_to_ya6_gone e84_to_e734_frozen e9_to_e16_pi
 ex6u_to_xz5_up exv_to_exv_dates f57_to_xw7_clock f80_to_xv9_deep f80_to_zh8_top h17_to_x17_mark h42_to_xg2_three h95_to_xx3_read v06_to_x47_face
 x32_to_yb1_grow5 xe2_to_xy4_adic zl4_end_to_end.
From L3 Require lin3z10_open4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3c5_date28.
(* Level 5 from the opening of level 4 to root date 28. Only bounds on the deposited amount are needed. *)
Import List lin3r_rules lin3e221_loop lin3e223_place lin3e93_sweep lin3e20_zone lin3e226_space lin3e230_fire lin3e242_limit lin3h16_e512_turn lin3h16_stop
 lin3h21_fail lin3i28_link lin3c5_size lin3c5_start lin3e218_return lin3e216_room.
Local Open Scope nat_scope.
Local Notation e := (exitSize 1).
Local Notation E := (exitSize 1+third (level 1)+3).
Local Notation E2 := (finalSize (lin3e20_zone.PEof (Pnx (upperP (level 1)))) (exitSize 1+third (level 1)+3-1)).
Local Notation z27 := (lin3e233_train.z3 (S (Pnx (Pnx (upperP (level 1))))) (finalSize (lin3e20_zone.PEof (Pnx (upperP (level 1)))) (exitSize 1+third (level 1)+3-1)-2)).
Local Opaque lin3e93_sweep.p4.
Lemma sizes28 : E+3<=E2 /\ 3+E2<=lin3e53_e3.e3_P-21 /\ N.of_nat z27=1966258%N.
Proof.
 assert (D:Z.of_nat (lin3e218_return.depth 1)=82417%Z).
 { rewrite (lin3e217_five.both_size : lin3e218_return.depth 1=82417). vm_compute. reflexivity. }
 change (level 1) with 5. unfold lin3e53_e3.e3_P,lin3e233_train.z3,finalSize,PEof,third,exitSize,lin3e226_train.trainExit,lin3e225_path.childP,lin3e224_cross.qHigh,upperP,Pnx,lin3e35_kap.PK.
 change (level 1) with 5. pose proof p0_5. lia.
Qed.
Theorem level5_start res : exitSize 1<=res<=lin3e53_e3.e3_P-21 -> exists y b dst,
 (lin3e93_sweep.p4 (lin3e226_space.exitSize 1)<=Z.of_nat y<=16*lin3e93_sweep.p4 (lin3e226_space.exitSize 1))%Z /\
 ( lin3e532_budget.creditAt res (exitSize 1) b /\
 (Z.of_nat b<=p4 (lin3e53_e3.e3_P+12))%Z) /\ lin3zl4_end.opening4 -[tm]->+ dst /\
 lin3h09_side.irrFar 1 Fb5 true (lin3e226_space.exitSize 1) b lin3e202_blank.beyond 0 (lin3e227_start.zStart 5 y) dst.
Proof.
 intros (Le & Us).
 destruct (lin3zl4_end.level4_crossed res Us) as (dst0 & Run0 & End).
 destruct (lin3x06_line.start_line 1 _ res dst0 eq_refl (or_introl eq_refl) Le End)
   as (k & h & y0 & st & r & X & b0 & dst & y1 & b & (-> & -> & ->) & Mg & Hb & Run & Y3 & Cr & Far).
 exists y1,b,dst. split;[exact Y3|]. split;[split;[exact Cr|]|].
 2: { split;[exact (progress_trans _ _ _ _ Run0 Run)|]. unfold lin3x06_line.lineFb in Far.
      rewrite lin3e112_i4.l4_Fb0,lin3e112_i4.q1 in Far.
      destruct st as [[[k Hd] q] f]. destruct Mg as ((-> & L & -> & _) & _).
      apply length_zero_iff_nil in L. subst Hd. exact Far. }
 exact (Z.lt_le_incl _ _ Hb).
Qed.
Theorem level5_date28 : exists (a:N) (dst:Q*tape), (2<=a)%N /\ bandV rearW a /\ lin3zl4_end.opening4 -[tm]->+ dst /\
  lin3h61_kind.farK 1 Fb5 lin3e626_kind.PlainB rearW 28
   (@lin3h15_e505_step.line true 5 28 (startRow 14 (@lin3h17_e512_turn.refund true 5 12))
     [lin3e34_tr.lvOf (Pnx (upperP 5)) (lin3h30_restart.rowTwoAfter 5 a)]) dst.
Proof.
 destruct (lin3i31_laws.carry_law 1 (le_n 5)) as [j Ca]. destruct sizes28 as (LE & U & Z27).
 destruct (level5_start (3+E2) ltac:(clear -LE U;lia)) as (y & b & c1 & Y & (Cr & Cap) & Run0 & Far0).
 assert (K:5<=level 1) by (change (level 1) with 5;clear;lia).
 destruct (link_eleven 1 K Fb5 lin3e202_blank.beyond y b (3+E2) c1 Y Cr ltac:(clear - LE;lia) Far0)
   as (c2 & Run1 & SP & Far1 & G1 & G2).
 set (tok0:=lin3h17_eleven.exitTok (level 1) y (rootW (level 1)) e) in *. set (g11:=lin3h16_exact.exitGap (level 1) y (rootW (level 1)) e b) in *.
 destruct (link_twelve 1 K Fb5 lin3e202_blank.beyond b (3+E2) tok0 g11 c2 Cr SP Far1 G1 G2 ltac:(clear;lia))
   as (c3 & Run2 & Pr & Far2 & G3 & G4).
 assert (Tl:lin3e202_blank.beyond=lin3e52_even.fzV (S lin3e249_size.lastV) 0inf) by (unfold lin3e202_blank.beyond;rewrite lin3e249_size.lastV_eq;reflexivity).
 rewrite Tl in Far2.
 assert (S5:lin3e249_guard.scales5 (3+z27) lin3e249_size.lastV).
 { apply lin3e249_size.last_separation;unfold lin3e249_size.lastV;[clear;lia|]. revert Z27. generalize z27. clear. intros z H. lia. }
 destruct (link_close 1 j j 0 K Fb5 (gap12 1 tok0 g11) (tok12 1 tok0) lin3e249_size.lastV c3 Ca Pr S5) as (dst & A2 & Bd & Run3 & End).
 - split.
   + pose proof (lin3h12_join.credit_reserve (3+E2) e (S E2) b ltac:(clear - LE;lia) ltac:(lia) Cr) as Lo.
     pose proof (lin3e508_dist.quad_le E E2 ltac:(clear - LE;lia)) as P12. pose proof (lin3e508_dist.quad_pos E2) as P2.
     rewrite lin3e213_train.fourS in Lo. revert G3 Lo P2 P12. generalize (p4 E) (p4 E2) (Z.of_nat b) (Z.of_nat (gap12 1 tok0 g11)). clear. intros. lia.
   + refine (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) G4) (Z.le_trans _ _ _ Cap _)).
     apply lin3e216_room.compare_p4. unfold lin3e53_e3.e3_P. clear - Z27. lia.
 - exact Far2.
 - assert (Rw:lin3e249_size.lastV+(3+z27)=rearW).
   { unfold lin3e249_size.lastV,rearW. revert Z27. generalize z27. clear. intros z H. lia. }
   rewrite Rw in Bd,End.
   eexists. exists dst. split;[exact A2|]. split;[exact Bd|]. split;[|exact End].
   exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Run0 (evstep_trans _ _ _ _ Run1 Run2)) Run3).
Qed.
End lin3c5_date28.

Module lin3c5_armed.
(* At level five two finite price tests supply both row bounds. *)
Section Rows.
Import lin3r_rules.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation safeN := lin3w11_rows.safeN.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation am k u := (@lin3h22_values.amountAt true k u).
Lemma price_line k i h W : 5<=k -> (16336*W=lin3w11_mass.massR k i)%Z -> safeN k i h ->
 (gainAt (lin3e39_inst.lamT (S i)) h (h/2)*W<lin3e304_many.threshold k (S i))%Z.
Proof.
 intros K E H. apply (lin3xy1_rect.price_test k i h (h/2) W E).
 pose proof (lin3w11_rows.safe_core k i h K H) as S0.
 pose proof (Z.mul_nonneg_nonneg _ _ (lin3w11_rows.gain_nn _ h (h/2) (lin3e40_w4.lamT_ge (S i))) (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k i ltac:(lia)))) as P.
 unfold lin3yb1_date.lG. lia.
Qed.
Definition safeB (j h:nat) : bool := (4097*(gainAt (lin3e39_inst.lamT (S j)) h (h/2)*lin3w11_mass.KU 5 j)<=?1024*lin3w11_rows.topN 5 j)%Z.
Lemma safeB_second : safeB 0 48=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma safeB_contact : safeB 1 9=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma safeB_f j h : safeB j h=true -> safeN 5 j h.
Proof. unfold safeB,lin3w11_rows.safeN. intro T. apply Z.leb_le in T. exact T. Qed.
Lemma calls u : u<=48 -> @lin3h17_e546_gate.rootLimit true 5 (lin3e549_bounds.callDate u).
Proof. intro H. apply (proj1 lin3c5_root.root5). unfold lin3e549_bounds.callDate. lia. Qed.
Theorem rect_second a b w : rowRect (lin3e41_fin.d3K 5 a b w) (lin3h32_rows.W2 5) (fun u=>am 5 u) 48 24.
Proof.
 apply (lin3i40_inst.rect_kc 5 17 17 0 a b w).
 exact (lin3x12_v_i40_rows.two_rectU 5 48 24 ltac:(lia) calls ltac:(lia)
   (price_line 5 0 48 _ (le_n 5) (eq_sym (lin3h68_price.base_scale true 5 ltac:(lia))) (safeB_f 0 48 safeB_second))).
Qed.
Theorem rect_contact w : rowRect (lin3h36_four.e4 5 w) (lin3h36_four.W4 5 (lin3h30_ladder.coefAt 4 1)) (childClock (lin3e437_six.secondD 5) (am 5 0)) 9 4.
Proof.
 exact (lin3xg2_three.three_clock12 5 w 48 24 9 4 (le_n 5) (rect_second 17 17 0) ltac:(lia) ltac:(lia) ltac:(lia)
   (price_line 5 1 9 _ (le_n 5) (eq_sym (lin3h70_third.third_scaleL true 5 ltac:(lia))) (safeB_f 1 9 safeB_contact))).
Qed.
End Rows.
End lin3c5_armed.

Module lin3c5_walk.
(* The level-five second row uses the ordinary returned-slot reader at 49. *)
Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e39_inst lin3e41_tow lin3e223_place lin3c5_size.
Local Open Scope nat_scope.
Section Five.
Local Notation am := (@lin3h22_values.amountAt true 5).
Local Notation d := (lin3xu0_row.rD 5 0).
Local Notation r := (am 0).
Local Notation l := (lamT 1).
Local Notation kp := (kapT 5 1).
Local Notation P := (PL 5 2).
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation FE := lin3f27_link.FE.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Opaque lin3h22_values.amountAt lamT kapT PL.
Lemma rect48 : lin3x17_row.rowRect d (lin3h32_rows.W2 5) am 48 24.
Proof. exact (lin3c5_armed.rect_second (5+7) (5+8) 3). Qed.
Lemma viable_line : lin3e664_prefix.viable d r.
Proof. exact (lin3i37_row.rect_viable d _ am 48 24 rect48). Qed.
Lemma plain_line : lin3e725_tag.plainRow d r.
Proof.
 split;[exact viable_line|]. split;[|exact (lin3e735_plain.tier_residue 5 1 ltac:(lia))].
 change (Pnx (upperP 5) mod 4=0). apply Nat.mod_divide;[lia|]. exists (upperP 5+2). rewrite Nat.mul_comm,Nat.mul_add_distr_l. reflexivity.
Qed.
Lemma rapid_line : lin3e318_three.rapid d. Proof. exact (lin3e318_three.middle_rapid 5 _ _ _ ltac:(lia)). Qed.
Lemma lined5 : lin3e695_drop.linedUp d. Proof. exact (lin3e695_line.second_lined 5 ltac:(lia)). Qed.
Lemma basic_line : lin3f59_rows.basicRow d r 49.
Proof.
 split;[exact (proj1 (proj2 rect48))|]. split;[exact plain_line|].
 intros i I. exact (lin3ex6u_c_h50_bridge.rect_fund d _ am 48 24 rect48 i ltac:(lia) (Nat.Div0.div_le_mono i 48 2 ltac:(lia))).
Qed.
Lemma marked_line : lin3e695_turn.markedFrom d r 49.
Proof.
 exact (lin3i37_row.marked_age d r 49 1 (proj1 viable_line) (lin3xg2_orbit.compatible_d3 5 _ _ _ ltac:(lia)) eq_refl ltac:(apply Nat.leb_le;reflexivity)).
Qed.
Lemma mass_line i : i<=49 -> (16336*vL l kp (valueAt d r 49 i)=gainAt l 49 i*lin3w11_mass.massR 5 0)%Z.
Proof.
 exact (lin3yb1_rect.scaled_value 5 0 d r 49 i _ (proj1 viable_line) eq_refl eq_refl
   (eq_trans (lin3i43_cut.rect_base d _ am 48 24 rect48) (lin3h87_two.unit_two 5)) (eq_sym (lin3h68_price.base_scale true 5 ltac:(lia)))).
Qed.
Lemma toll_line : (lin3e227_upper.tollL (dP d)<=lin3e570_row.rowPrice d r 49)%Z.
Proof.
 change (lin3e227_upper.tollL P<=valueAt d r 49 24)%Z.
 apply (lin3i43_cut.vl_mono l kp _ _ ltac:(pose proof (lin3e40_w4.lamT_ge 1);lia)).
 refine (Z.le_trans _ _ _ (lin3e698_toll.toll_bound P l kp (regPL 5 2 ltac:(lia)) (lin3e40_w4.lamT_ge 1) (lin3i23_rows.all_constant 5 1 ltac:(lia))) _).
 apply (Z.mul_le_mono_pos_l _ _ 16336 ltac:(lia)). rewrite mass_line by lia.
 rewrite Z.mul_assoc,(Z.mul_comm 16336 16). exact (lin3w11_rows.mass_low 5 0 49 24 (16*16336) (le_n 5) (lin3xw9_base.high_last_light 0)).
Qed.
(* The last root date below its ceiling is 207 = 4*49+11. *)
Lemma zero_line : (valueAt d r 49 0<=lin3e9_unit.AP P)%Z.
Proof.
 exact (lin3yb1_zero.cap_root 5 49 _ (le_n 5) (proj1 lin3c5_root.root5 207 (le_n 208)) (mass_line 0 (Nat.le_0_l _))).
Qed.
Lemma single d0 r0 u v f f1 fr : 128<=dP d0 ->
 lin3xy0_link.rowRead d0 r0 u u u true true
   (lin3e729_slots.slotRuns (dP d0) v) f f1 fr ->
 lin3xv4_link.stackRead (dP d0) true true 1 (rowGrow d0 r0 u (S u)) fr f
   (lin3f27_link.rowRuns d0 r0 u (S u) v).
Proof.
 intros Big Read. unfold lin3xy0_link.rowRead in Read. rewrite Nat.eqb_refl in Read.
 rewrite <-(Nat.add_0_r (rowGrow d0 r0 u (S u))).
 exact (lin3xv4_state.stack_cons _ true true false 0 _ 0 _ fr _ _ _ _ Big Read
   (lin3xv4_state.stack_empty _ _ _ _)).
Qed.
Theorem walk5 fr : lin3xv4_link.stackRead (Pnx (upperP 5)) true true 1
 (rowGrow d r 49 50) fr FE row2.
Proof.
 assert (Big:128<=dP d) by (pose proof (proj1 (regPL 5 2 ltac:(lia)));change (128<=P);lia).
 unfold row2,lin3c5_visit.lastSecond.
 apply (single d r 49 slot2 FE lin3f27_link.F1 fr Big).
 apply (lin3xt0_krow.read_returned d r 1 49 49 true true fr basic_line ltac:(lia) (le_n _)).
 intros _. split;[exact (lin3e729_row.ready_marked _ _ _ _ _ viable_line eq_refl rapid_line lined5 marked_line)|].
 split;[exact (lin3xw7_clock.clear_after d r 5 1 49 49 (le_n 5) ltac:(lia) eq_refl eq_refl eq_refl
   plain_line (le_n 52) (le_n 49))|].
 split;[exact toll_line|]. left. exact (lin3f68_mark.marker_pos d r 49 ltac:(change (0<24);lia) zero_line).
Qed.
End Five.
End lin3c5_walk.

Module lin3c5_call.
(* Level 5 has no intervening rows. Its contact row goes through
   the ordinary ten visits, then the root resumes at date 207. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e42_fast lin3e93_sweep lin3e626_kind.
Section First.
Import lin3c5_size lin3c5_root lin3c5_visit lin3c5_walk.
Local Open Scope nat_scope.
Local Notation d2 := (lin3xu0_row.rD 5 0).
Local Notation f := (lin3h36_four.e4 5 0).
Local Notation dsc := (fun _:nat=>f).
Local Notation W := (lin3h32_rows.W2 5).
Local Notation Wf := (lin3h36_four.W4 5 (lin3h30_ladder.coefAt 4 1)).
Lemma limit207 : @lin3h17_e546_gate.rootLimit true 5 207.
Proof. apply (proj1 root5). lia. Qed.
Lemma first_room : lin3i27_life.lineRoom 0 1 d2 W 48 24 0 10.
Proof.
 split;[exact (le_n 5)|]. split;[intros Q H;apply room5;change (Q<=208) in H;lia|].
 split;[exact limit207|]. split;[reflexivity|]. split;[exact rect48|]. lia.
Qed.
Lemma first_tower : lin3i33_ten.towerTen 1 d2 dsc 0.
Proof.
 split;[|exact (lin3e735_plain.tier_residue 5 2 ltac:(lia))].
 split;[reflexivity|]. split;[exact I|]. split;[reflexivity|]. split.
 - intro i. exact (lin3ex6u_c_h50_bridge.clock_link d2 f _ i
     (lin3e41_fin.ch34_K 5 12 13 3 14 15 0 ltac:(lia))).
 - exists Wf,9,4. exact (conj (lin3c5_armed.rect_contact 0) (conj (le_n _) (le_n _))).
Qed.

Lemma first_ten : exists c,lin3zl4_end.opening4 -[tm]->+ c /\
 lin3i41_tenf.irrTenF 1 d2 dsc Fb5 0 KV (rearW+2) c.
Proof.
 destruct lin3c5_date28.level5_date28 as (a & c & A & [B1 B2] & Run & F).
 destruct rear_bounds as [Lo Hi].
 assert (KC:lin3h62_rows.kindCase KV PlainB rearW rearW (rearW+2)) by (left;repeat split;lia).
 destruct (lin3c5_born.born 1 12 13 3 48 24 (le_n 5) rect48 ltac:(lia) ltac:(lia)
   ltac:(intros;apply room5;lia) dsc Fb5 KV PlainB rearW rearW (rearW+2) a c
   (proj1 (regA_PL 5 3 ltac:(lia))) Lo KC A B1 B2 F) as (dst & Run1 & Born).
 destruct (lin3i41_tenf.born_ten 1 d2 W 48 24 dsc Fb5 0 KV (rearW+2) dst
   first_room first_tower (regA_PL 5 4 ltac:(lia))
   ltac:(change (2*T5+9<=rearW+2);clear -Lo;lia)
   ltac:(change (rearW+2+5<=Pnx T5);clear -Hi;lia) Born) as (dst' & Run2 & Ten).
 exists dst'. split;[|exact Ten].
 exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Run Run1) Run2).
Qed.
Theorem level5_call : exists w (R:list run) dst,lin3zl4_end.opening4 -[tm]->+ dst /\ (suffix DeathTrain trainR=den R 0inf \/ suffix FrozenV (trainR+2)=den R 0inf) /\ lin3i13_top.holdAt T5 w /\
 lin3w09_root.callEnd 1 49 Fb5 (lin3c5_size.row2 (runsZ T5 w R)) dst.
Proof.
 destruct first_ten as (c & Run & sk & pk & t & rho & z & y & w & KC & F & O & St & Hold & Rd).
 destruct KC as [(_ & -> & E & _)|[[E _]|[E _]]];[|discriminate|discriminate].
 apply Nat.add_cancel_r in E. subst pk. change (y=w) in St. subst y.
 destruct (root_call 1 (le_n 5) (fun Q H=>room5 Q ltac:(clear -H;lia)) limit207 12 13 3 W
   rect48 marked_line lined5 toll_line Fb5 _ _ z w c O Rd F) as (R & dst & Run2 & Suf & CE).
 exists w,R,dst. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split.
 - change (suffix (nextKind PlainB rho) (nextSize PlainB rearW (S (Pnx T5)) rho)=den R 0inf) in Suf.
   destruct (size_after rho) as [(E1 & E2)|(E1 & E2)];rewrite E1,E2 in Suf;[left|right];exact Suf.
 - exact (conj Hold CE).
Qed.
End First.
End lin3c5_call.

Module lin3c5_end.
(* Level 5 hands a train or a frozen register to level 6. *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3c5_root lin3c5_call lin3c5_size lin3e626_kind lin3e584_plan
 lin3v11_rear.
Local Open Scope nat_scope.
Local Notation up := (upperP (level 1)).
Local Notation d0 := (lin3e257_measured.lowD (level 1) 3).
Local Notation r0 := (@lin3h15_e504_hist.due true (level 1) 0).
Local Notation limit := lin3e714_train.limit.
Local Notation FE := lin3f27_link.FE.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation Gr := (rowGrow d0 r0 208 214).
Local Notation Gw := (rowGrow (lin3xu0_row.rD 5 0) (@lin3h22_values.amountAt true 5 0) 49 50).
Local Opaque lin3e714_train.limit trainR.
Lemma nums5 : exists p,Z.of_nat p=7847%Z /\ up=8*p+16 /\ Pnx up=32*p+72 /\ T5=128*p+296 /\ lin3x07_short.qeShort 1=3*(2*p+2)+10+108*(2*p+5)+432 /\ Gr<=6*(8*p+19)+422+3*(8*p+16)+10 /\ Gw<=(32*p+75)+99+3*(32*p+72)+10 /\ 1000*(8*p+16)<=limit up.
Proof.
 destruct sizes5 as (p & E & V & S1 & S2 & _ & S3). destruct limit5 as (p' & E' & _ & L). assert (p'=p) by congruence. subst p'.
 exists p. change (level 1) with 5 in *. split;[exact V|]. split;[exact S2|]. split;[unfold Pnx;rewrite S2;lia|]. split;[exact S3|]. split;[rewrite short5,S1;lia|].
 pose proof (lin3v06_grow.row_cap (lin3e257_measured.lowD 5 3) (@lin3h15_e504_hist.due true 5 0) 208 214 ltac:(lia)) as A. pose proof (lin3v06_grow.row_cap (lin3xu0_row.rD 5 0) (@lin3h22_values.amountAt true 5 0) 49 50 ltac:(lia)) as B.
 change (dP (lin3e257_measured.lowD 5 3)) with (upperP 5) in A. change (dP (lin3xu0_row.rD 5 0)) with (Pnx (upperP 5)) in B. unfold Pnx in B. rewrite S2 in A,B.
 change (214/2) with 107 in A. change (208/2) with 104 in A. change (50/2) with 25 in B. change (49/2) with 24 in B.
 split;[clear - A;lia|]. split;[clear - B;lia|rewrite ?E in L;exact L].
Qed.
Theorem sweep5 X c : lin3w09_root.callEnd 1 49 Fb5 (row2 X) c -> exists dst q',c -[tm]->+ dst /\ (2119000<=Z.of_nat q'<=3400000)%Z /\
 lin3i44_tape.atGM (lin3e395_band.initial_width 2 Fb5) 2 11 T5 (FE,3) q' X dst.
Proof.
 intro CE. destruct root_cover5 as (h & Br & f & RR & Hh & Tags & Way & Foot).
 destruct (Way Fb5 (row2 X) c CE) as (c1 & Run0 & Ref). destruct pass5 as (fr & qe & Nf & Qe & Last & Ex). pose proof (lin3c5_walk.walk5 f) as Wk. change (upperP 5) with up in Wk.
 destruct nums5 as (p & V & N1 & N2 & N3 & N4 & N5 & N6 & N7).
 destruct (lin3ya7_step.guard_any 1 208 h 213 (le_n 5) RR Tags ltac:(lia) Last ltac:(change (level 1) with 5;lia)) as (Ok & Gd & Pf).
 assert (Sg:lin3ya7_exit.savedAt 1 208 h 214+1<=Gr).
 { unfold lin3ya7_exit.savedAt,lin3f27_link.rowGrow. replace (214-208) with (S 5) by reflexivity. cbn [lin3e716_iter.savedCount]. change (dP d0) with up. generalize (S 5*(up+3)). intro. clear. lia. }
 destruct (Ex 208 h _ RR ltac:(change (level 1) with 5;clear;lia) Pf ltac:(clear - Qe N4;lia) ltac:(clear - Qe N4 N5 N7 Sg;
 lia) Fb5 c1 Ref) as (mid & Run1 & At).
 unfold lin3ya7_exit.rearAt in At.
 destruct (lin3xv4_link.sweep qe ((214-208)*(up+3)) (Gr+(up+3)) X Wk At
   ltac:(change (T5+38<=qe);clear - Qe N3 N4;lia)
   ltac:(rewrite N2;pose proof (lin3v05_end.limit_lin (32*p+72) 1000 ltac:(clear - V;lia));lia)
   (fun s=>Foot 214 fr qe s ltac:(clear;lia) Nf Ok Gd ltac:(rewrite N2;lia) ltac:(unfold lin3ya7_step.rootSlack;lia))) as (dst & q2 & Run2 & Hi & Lo & End).
 exists dst,q2. split;[exact (evstep_progress_trans _ _ _ _ Run0 (progress_evstep_trans _ _ _ _ Run1 Run2))|].
 split;[replace (214-208) with 6 in Lo by reflexivity;clear - Qe V N1 N4 N5 N6 Hi Lo;lia|exact End].
Qed.
Local Opaque T5 altitude.
Lemma show_tail R :
 (suffix DeathTrain trainR=den R 0inf \/ suffix FrozenV (trainR+2)=den R 0inf) ->
 exists s p,suffix s p=den R 0inf /\ (forall one,s<>Swept one) /\ trainR<=p<=trainR+2.
Proof.
 intros [H|H].
 - exists DeathTrain,trainR. split;[exact H|]. split;[discriminate|lia].
 - exists FrozenV,(trainR+2). split;[exact H|]. split;[discriminate|lia].
Qed.

Theorem first_rear : exists dst,lin3zl4_end.opening4 -[tm]->+ dst /\ rear 2 0 dst.
Proof.
 destruct level5_call as (w & R & c3 & S3 & Tail & Hold & CE).
 destruct (sweep5 _ _ CE) as (c4 & q' & Run4 & Qb & At).
 destruct nums5 as (a & V & _ & _ & T & _).
 destruct (lin3zh8_top.rear_word 11 _ 1 T5 w R q' 3 FE c4 ltac:(rewrite T;lia)
   Hold (or_intror eq_refl) ltac:(rewrite T;lia) At) as (c5 & bb & q1 & Q1 & Q1' & Run5 & Rear).
 exists c5. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ S3 Run4) Run5)|].
 destruct (show_tail R Tail) as (s & p & Sf & Ns & Hp).
 exists 14%Z,s,p,R. exists (PEof (Pnx T5)),(q1+5+3*T5+9+Pnx T5+3),bb,(lin3e395_band.initial_width 2 Fb5).
 split;[lia|]. split;[reflexivity|]. split;[exact Sf|]. split;[exact Ns|].
 split;[|exact (conj (lin3i18_cap.width_cap_level 2 Fb5 0 eq_refl) Rear)].
 unfold bounds,lin3e740_train.trainRoom,PEof,Pnx.
 change (level 2) with 6. change (altitude 6 0) with (lin3zh0_arrive.e6 6).
 change (lin3zh0_arrive.lower 6 0) with (lin3zh0_arrive.p6 6).
 pose proof trainZ. pose proof lin3zh1_entry.pk6. destruct lin3zh1_entry.sizes6 as (L & U & _).
 pose proof (lin3v05_end.limit_lin p 1 ltac:(lia)).
 repeat split;lia.
Qed.

Theorem from_blank : exists c,c0 -[tm]->+ c /\ rear 2 0 c.
Proof.
 destruct first_rear as (c & R & At). exists c.
 exact (conj (evstep_progress_trans _ _ _ _ lin3z10_open4.blank_open4 R) At).
Qed.
End lin3c5_end.
