(* 3 former files, each a module of its old name. *)
From Coq Require Arith Bool Lia List NArith ZArith.
From BusyCoq Require BB62 ES_v3 Individual62 TM.
From L3 Require Import b2_to_s3_walk c5_to_c5_mod d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e112_to_e216_room e126_to_e402_gate e12_to_e12_place
 e136_to_e608_balance e197_to_e356_size e206_to_e482_bill e206_to_e618_low e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit
 e227_to_e373_lift e22_to_e57_ev e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue e311_to_e525_entry
 e318_to_i23_rows e33_to_e509_amount e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e407_to_e490_ten e424_to_e580_sound e445_to_i49_final
 e488_to_e607_rise e494_to_h10_route e495_to_e498_short e508_to_e510_size e522_to_e596_marker e52_to_e52_e2 e53_to_e231_rear e540_to_e559_prefix
 e556_to_i44_tape e572_to_e595_depth e573_to_e601_four e595_to_e595_mass e595_to_e595_range e59_to_f07_parent e602_to_zl4_start e619_band_to_band
 e724_to_xv5_poly e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e93_to_e191_boundary r_to_t_count.
Import List.ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3zl4_one.
(* Level 4, contact 1 (date 3): the amount paid there has a known class mod 4; then the clock to its first call (date 11). *)
(* The first row after contact 1, at every level. *)
Section S4_c1.
(* the row after the exit is the row of date 4 with the paid token, whatever its size *)
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch
 lin3e41_tow lin3e366_train lin3e91_chain lin3e401_scale lin3e233_train lin3e526_stop lin3e525_bridge lin3e20_zone lin3e279_rows lin3b2_rle lin3e93_sweep
 lin3e610_shift lin3e13_turn lin3r_round lin3e612_all lin3e615_edit lin3e529_join lin3e621_exit lin3e42_fast lin3e540_entry lin3e602_seed lin3e595_return
 lin3e582_flow lin3e514_link lin3e540_start lin3h15_e505_step lin3e505_step lin3e512_turn lin3e526_test lin3e558_chain.
Local Open Scope nat_scope.
Local Opaque p4 upperP Pnx exitRear lin3e529_join.newRows paidRows.
Lemma row_four n j v : let k:=level n in lin3e506_start.reserve k j ->
 paidRows v (firstReturn k j)=line k 4 (refreshed 2 (v+2)) [].
Proof.
 intros k B. assert (K:4<=k) by (unfold k,level;lia). pose proof (regular_opening n j K B) as O.
 rewrite (lin3e559_return.after_short _ j K O). unfold line,refreshed,lin3e512_turn.startRow,frame.
 rewrite paid_leaf. replace (v+2-2) with v by lia. reflexivity.
Qed.
End S4_c1.
(* From date 4 to call 0 (date 11), at every level and for any loaded token. *)
Section S4_c2.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3e549_bounds lin3r_rules lin3e221_loop lin3e223_place lin3e525_bridge lin3e476_step
 lin3e540_entry lin3e540_touch lin3e540_start lin3h15_e505_step lin3e505_step lin3e514_link lin3e514_place lin3e512_turn lin3e526_test lin3e558_chain
 lin3e595_return lin3e595_handoff lin3e551_gap lin3e578_head lin3e544_head lin3e542_clock lin3e540_blocks.
Local Open Scope nat_scope.
Local Opaque upperP.
Lemma phase_run k Q q : forall a p z b e w d,
 schedule k Q q a p z b e w -> phaseAt k Q a p z d -> exists f, phaseAt k (Q+q) b e w f.
Proof.
 revert Q. induction q as [|q IH];intros Q a p z b e w d T P.
 - destruct T as (-> & -> & ->). rewrite Nat.add_0_r. exists d. exact P.
 - destruct T as (u & g & v & V & Y). rewrite Nat.add_succ_r.
   exact (IH (S Q) _ _ _ _ _ _ _ Y (proj1 (lin3e542_step.phase_step _ _ _ _ _ _ _ _ _ V P))).
Qed.
Lemma row_facts n j v : let k:=level n in lin3e506_start.reserve k j ->
 rootShape k 4 (line k 4 (refreshed 2 v) []) /\
 exists d, phaseAt k 4 false (jump_at k) (line k 4 (refreshed 2 v) []) d.
Proof.
 intros k B. assert (K:4<=k) by (unfold k,level;lia).
 pose proof (regular_opening n j K B) as O. fold k in O.
 pose proof (lin3e544_align.preserve_root _ _ _ _ _ _ _ _ _ K (lin3e544_align.root_seed k j) O) as R.
 destruct (lin3e545_date.layout_at _ _ _ _ _ _ O) as (d & [D _]).
 change (0+4) with 4 in R,D.
 rewrite (lin3e559_return.after_short k j K O) in R,D. split.
 - destruct R as (rs & G & a & b & t & E & S0 & W & _).
   unfold line,refreshed,startRow,frame in E |- *.
   exists (lin3e504_class.writes k 4 2),(N.of_nat (v-2)),(@None N),(@None N),(@nil lin3e20_zone.lev).
   split;[reflexivity|]. split;[|split;[reflexivity|split;reflexivity]].
   change (lin3e259_index.markerAt 2 4) with 2 in W. rewrite <-W. exact S0.
 - exists d. exact D.
Qed.
Theorem to_first_call n Fb R j v c : let k:=level n in lin3e506_start.reserve k j -> loaded k v ->
 freeAt n Fb R 4 (line k 4 (refreshed 2 v) []) c ->
 exists z dst, c -[tm]->+ dst /\ freeAt n Fb R (callDate 0) z dst /\ rootCall k 0 z /\ tl z=[placed k 2 v].
Proof.
 intros k B L F. assert (K:4<=k) by (unfold k,level;lia).
 destruct (row_facts n j v B) as (Rs & d & D). fold k in Rs,D.
 set (t:=lastRow k 4 (refund k 2)).
 pose proof (regular_seven k v K L) as T. set (z:=line k 11 t [placed k 2 v]) in *.
 pose proof (lin3e559_prefix.regular_schedule _ _ _ _ _ T false (jump_at k)) as S0.
 destruct (lin3e614_run.run_flat n Fb R 4 6 false (jump_at k) _ false z c
   (lin3e548_count.early_room n (4+7) ltac:(lia)) (lin3e602_plan.prefix_actions _ _ _ _ _ _ _ _ _ S0) F) as (dst & Run & Free).
 exists z,dst. split;[exact Run|]. split;[exact Free|]. split;[|reflexivity].
 split;[exact (lin3e544_align.preserve_root _ _ _ _ _ _ _ _ _ K Rs S0)|].
 change 7 with (4+3) in S0. destruct (split_schedule _ _ _ _ _ _ _ _ _ _ S0) as (a & p & y & S1 & S2).
 exists y. split.
 - exact (gap_restored k 0 _ _ _ _ _ _ d K S1 Rs D).
 - destruct (phase_run k 4 4 _ _ _ _ _ _ d S1 D) as (f & P).
   exact (lin3e551_path.sight_path k (launch 0) 3 _ _ _ _ _ _ f K ltac:(unfold launch;lia) S2
     (lin3e544_align.preserve_root _ _ _ _ _ _ _ _ _ K Rs S1) P).
Qed.
End S4_c2.
(* The numbers of level 4 that contact 1 needs: the gap behind the opening (gap4), the heights, and the rear after the contact (rear1). *)
Section S4_c3.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e52_e2 lin3e197_guard lin3e91_chain lin3e35_kap lin3e221_loop
 lin3e476_step lin3e93_sweep lin3e607_class lin3zl4_start.
Local Open Scope Z_scope.
Definition gapN := (10*Z.of_N (lin3b1_jump.LpN (P0K 4))-4-lin3d25_window.UoN (P0K 4)-lin3s6_kd.KdC (P0K 4)).
Lemma gapN_eq : minGap 0=gapN.
Proof.
 unfold gapN. rewrite lin3s6_kd.KdC_eq,lin3m2_rcfg.KdF_eq,lin3d25_window.UoN_eq,lin3b1_jump.LpN_eq,nat_N_Z. reflexivity.
Qed.
Definition gap4 := gapN+(Z.of_N (4+3*e2_s+e2_n)%N-thrD 0).
Lemma gap4_mod : gap4 mod 4=3. Proof. vm_cast_no_check (eq_refl 3). Qed.
Lemma gap4_low : gap4<=p4 (N.to_nat 119000). Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Lemma first4 : lin3e540_entry.firstHeight 4=N.to_nat 56878. Proof. vm_cast_no_check (eq_refl (N.to_nat 56878)). Qed.
Lemma jump4 : jump_at 4=N.to_nat 119642. Proof. vm_cast_no_check (eq_refl (N.to_nat 119642)). Qed.
Lemma third4 : lin3e230_fire.third 4=N.to_nat 62761. Proof. vm_cast_no_check (eq_refl (N.to_nat 62761)). Qed.
Definition q4 := N.to_nat 63084.
Local Open Scope nat_scope.
Local Opaque p4 jump_at lin3e540_entry.firstHeight lin3e230_fire.third.
Lemma rear1 : lin3e626_kind.suffix (lin3e626_kind.nextKind (lin3e626_kind.Swept false) 3) (lin3e626_kind.nextSize (lin3e626_kind.Swept false) q4 (N.to_nat 119642) 3)
 =lin3e626_kind.suffix lin3e626_kind.PlainB (N.to_nat 182725).
Proof.
 assert (E:lin3e626_kind.nextSize (lin3e626_kind.Swept false) q4 (N.to_nat 119642) 3=N.to_nat 182725).
 { unfold lin3e626_kind.nextSize. change (if far_plain then false else false) with false. cbv iota. change (Nat.eqb 3 1) with false. cbv iota. unfold lin3e605_split.farSize,q4. clear. lia. }
 rewrite E. unfold lin3e626_kind.nextKind. change (if far_plain then false else false) with false. reflexivity.
Qed.
End S4_c3.
(* Classes mod 4 of the dated rows, at every level k>=4: every row value is 3 (regular and irregular start), the token of date 3 is 1, and the saved gap of the row for start number j is j+2. *)
Section C4_d1.
Import Individual62 ES_v3 List Arith Lia NArith ZArith Bool ListNotations lin3e27_geo lin3e38_sz lin3e42_fast lin3e20_zone lin3e223_place lin3e35_kap
 lin3e227_relay lin3e213_train lin3e93_sweep lin3e36_res lin3e134_tok lin3e38_k2 lin3e38_fin lin3e550_scale lin3e557_band lin3e607_class lin3zl4_start.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : lin3h15_base.Line}.
Lemma due_class k Q : (4<=k)%nat -> lin3h15_e504_hist.due k Q mod 4=3.
Proof.
 intro K. unfold lin3h15_e504_hist.due,lin3e374_dates.remB,balanceAt. apply high_four;[lia|].
 destruct (lin3h15_base.dated_indices Q) as (E & F). pose proof lin3h15_base.origin_range as [O _].
 unfold expZ. lia.
Qed.
Lemma aged_class k j x : x mod 4=3 -> lin3e504_age.aged k j x mod 4=3.
Proof.
 intro X. induction j as [|j IH];[exact X|].
 change (lin3e504_age.aged k (S j) x) with (muL lam2*lin3e504_age.aged k j x+4*kap2K k).
 revert IH. generalize (lin3e504_age.aged k j x). intros y Y. unfold muL. assert (F:exists u,lam2=4*u) by (exists (lam2/4);vm_compute;reflexivity).
 destruct F as [u ->]. replace ((4*(4*u)-3)*y+4*kap2K k) with (y+4*(4*u*y-y+kap2K k)) by ring. lia.
Qed.
Theorem exit_class k Q m : (4<=k)%nat -> (m<=Q)%nat -> lin3h15_e505_pay.exitPay k Q m mod 4=3.
Proof. intros K M. rewrite lin3h15_e505_survive.written_exit by assumption. apply aged_class,due_class,K. Qed.
End Line.
Local Notation pay := (@lin3h15_e505_pay.exitPay false).
Theorem fee_token k : (4<=k)%nat -> lin3e257_div.token (upperP k) (@lin3h16_e512_range.payout false k 0) (@lin3h16_e507_seq.fee false k 0) mod 4=1.
Proof.
 intro K. set (P:=upperP k). assert (R:RegA P) by exact (regA_PL k 1 ltac:(lia)).
 pose proof (safe_early k 3 K ltac:(lia)) as S0.
 destruct (actual_range k 1 1 3 K ltac:(lia) S0 eq_refl) as [B0 _].
 destruct (actual_range k 2 1 3 K ltac:(lia) S0 eq_refl) as [C0 _].
 pose proof (lin3e229_test.priced_gap k _ _ ltac:(lia) B0 C0) as U.
 change (Z.of_N (@lin3h16_e507_seq.fee false k 0)=lin3e229_hit.hitCost P (pay k 1 1) (pay k 2 1)) in U.
 pose proof (lin3e340_fee.fee_form P _ _ (@lin3h16_e512_range.payout false k 0) _ (proj1 R) U) as F.
 assert (A:Z.of_nat P mod 4=0) by (pose proof (width_four k ltac:(lia));unfold P,upperP,Pnx;lia).
 pose proof (lin3e340_fee.fee_mod _ _ _ _ _ _ _ _ A (lin3e340_fee.charge_mod P R) (@exit_class false k 1 1 K (le_n _))
   (@exit_class false k 3 2 K ltac:(lia)) F). lia.
Qed.
(* The root row freezes the same saved gap as any other row. *)
Theorem saved_class k d j : (4<=k)%nat -> lin3e546_gate.rootLimit k (2*d+3) ->
 2*(2+3072*(p4 (upperP k)*p4 (upperP k)))<=Z.of_nat j ->
 lin3e513_gap.saved k d j mod 4=(Z.of_nat j+2) mod 4.
Proof.
 intros K H J. set (P:=upperP k) in *.
 assert (R:RegA P) by exact (regA_PL k 1 ltac:(lia)).
 assert (A:Z.of_nat P mod 4=0) by (pose proof (width_four k ltac:(lia));unfold P,upperP,Pnx;lia).
 pose proof (lin3e557_band.at_four k d K H) as (X & [Y _] & B & _).
 pose proof (lin3e288_class.max_width _ (lin3e255_tick.root_ok k 0 0 0 ltac:(lia))) as M.
 change (4*lin3e38_fin.M2K k<=4^Z.of_nat P) in M.
 pose proof (Z.mul_pos_pos _ _ (lin3e213_train.four_pos P) (lin3e213_train.four_pos P)) as Sq.
 pose proof (lin3e348_residue.save_mod P (N.of_nat (j-2)) (pay k (2*d) d) (pay k (2*d+1) (S d))
   R A ltac:(unfold lin3e288_reserve.rich;lia) X Y ltac:(lia)) as C.
 unfold lin3e513_gap.saved. rewrite lin3e513_gap.lock_value.
 etransitivity;[exact C|]. clear - J Sq. lia.
Qed.
End C4_d1.
Section C4_w1.
(* the amount loaded: the gap plus one *)
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch
 lin3e41_tow lin3e366_train lin3e91_chain lin3e401_scale lin3e233_train lin3e526_stop lin3e525_bridge lin3e20_zone lin3e279_rows lin3b2_rle lin3e93_sweep
 lin3e610_shift lin3e13_turn lin3r_round lin3e612_all lin3e615_edit lin3e529_join lin3e621_exit lin3e42_fast lin3e540_entry lin3e9_ret lin3e292_price
 lin3e422_light lin3t_round lin3b1_jump lin3e595_return lin3e213_train lin3e607_class lin3zl4_start.
Local Open Scope nat_scope.
Lemma mass_class P x g G q I l r c :
 lin3e213_contact.holding (lin3e233_word.firstOdd q I) (weight P x g G) l r c ->
 (lin3e257_div.token P x g mod 4=1)%Z ->
 (Z.of_nat (weight P x g G) mod 4=(Z.of_N G+1) mod 4)%Z.
Proof.
 intros (W & N & n & _ & M & _) T.
 cbn [lin3e107_cfold.clS lin3e233_word.firstOdd] in M.
 rewrite lin3e136_gap.cl_P in M by (discriminate || reflexivity).
 pose proof (proj2 (lin3e348_mod.price_four P x g)). unfold weight in *. lia.
Qed.
End C4_w1.
(* Contact 1 (date 3) for the rear Swept false and a train digit f with f mod 4 <> 1, at every level: the amount paid is v = j+2+f mod 4, where j is the start number. *)
Section C4_w2.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch
 lin3e41_tow lin3e366_train lin3e91_chain lin3e401_scale lin3e233_train lin3e526_stop lin3e525_bridge lin3e20_zone lin3e279_rows lin3b2_rle lin3e93_sweep
 lin3e610_shift lin3e13_turn lin3r_round lin3e612_all lin3e615_edit lin3e529_join lin3e621_exit lin3e42_fast lin3e540_entry lin3e9_ret lin3e292_price
 lin3e422_light lin3t_round lin3b1_jump lin3e602_seed lin3e582_flow lin3e514_link lin3e540_start lin3h15_e505_step lin3e505_step lin3e512_turn lin3e526_test
 lin3e558_chain lin3e595_return lin3e213_train lin3e607_class lin3zl4_start.
Local Open Scope nat_scope.
Lemma start_large n j : let k:=level n in 4<=k -> lin3e506_start.reserve k j -> (2*(2+3072*(p4 (upperP k)*p4 (upperP k)))<=Z.of_nat j)%Z.
Proof.
 intros k K [Y _]. pose proof (lin3e370_initial.wideD k) as [W _].
 assert (D:(upperP k+upperP k+7<=lin3e371_drain.throughD k (lin3e366_join.depthD k))%nat)
   by (unfold lin3e371_drain.throughD,lin3e371_end.endHeight,lin3e224_cross.qHigh;lia).
 pose proof (lin3e508_dist.quad_le _ _ D) as X. rewrite !lin3e508_dist.quad_plus in X. change (p4 7) with 16384%Z in X.
 pose proof (Z.mul_pos_pos _ _ (four_pos (upperP k)) (four_pos (upperP k))) as Q. rewrite fourS in Y. lia.
Qed.
Local Opaque p4 upperP Pnx exitRear paidRows.
Theorem contact_one4 n q f j c :
 let k:=level n in let p:=firstHeight k in let e:=jump_at k in
 p+3<=reserve_at false q -> 64<=q-2 -> far_scale e (farSize false q) ->
 (Z.of_nat f<=p4 (z3 (lin3e230_fire.third k) (p-2)))%Z -> f mod 4<>1 ->
 measuredSeed n false q f j c ->
 exists R v dst, snd (exitRear false q e (f mod 4))=den R 0inf /\ exitBand q e v /\ c -[tm]->+ dst /\
 freeAt n (Fb1R (S n)) R 4 (line k 4 (refreshed 2 (v+2)) []) dst /\
 (Z.of_nat v mod 4=(Z.of_nat j+2+Z.of_nat f) mod 4)%Z.
Proof.
 intros k p e Fit Min Size Top NotOne (B & M). assert (K:4<=k) by (unfold k,level;lia).
 destruct (regular_inputs n j K B) as [Pay Stop].
 pose proof (lin3e602_plan.prefix_actions _ _ _ _ _ _ _ _ _ (lin3e559_prefix.regular_schedule _ _ _ _ _ Pay true p)) as T.
 destruct (lin3e606_run.marked_run n (Fb1R (S n)) false q f 0 3 true p _ true p _ c
   (fun _=>lin3e548_count.early_room n (0+3-1) ltac:(lia)) Fit T M) as (b & s & Le & Digit & Run & (Money & R0 & Eq & F)).
 change (0+3) with 3 in F.
 set (d:=lin3e595_stop.firstD k) in *. set (r:=atDate k 3).
 pose proof (previous_short _ _ _ _ _ Stop) as Short. change (shortPath d [] (requestRow k j) [] r) in Short.
 pose proof (lin3e582_cap.mass_short k 1 d [] (requestRow k j) [] r ltac:(lia) eq_refl Short) as Light.
 destruct (lin3e582_step.path_stop n (Fb1R (S n)) R0 3 d [] (requestRow k j) [] s eq_refl Short F)
   as (s1 & Path & u & x & C & St).
 pose proof (lin3e599_cross.cross_budget _ _ _ Fit Money) as Paid.
 pose proof (fun v w=>change_token d [] (requestRow k j) [] r v w) as Token.
 assert (Rowe:requestRow k j=(@lin3h15_e504_class.writes false k 3 2,(6*lin3e0_fastphi.LpF (upperP k))%N,Some (@lin3h16_e507_seq.fee false k 0),Some (@lin3h16_e513_gap.lock false k 0 j))).
 { change (requestRow k j) with (@lin3h15_e505_step.frame false k 3 (@lin3h16_e513_seed.firstRow false k j)). rewrite lin3h16_e513_seed.first_shape. reflexivity. }
 rewrite Rowe in Short,Light,St. set (rs:=@lin3h15_e504_class.writes false k 3 2) in *.
 set (gf:=@lin3h16_e513_gap.lock false k 0 j) in *.
 change (lin3e227_relay.balanceAt (level n) (lin3h05_origin.indexO false 3) (lin3h05_origin.countO false 3)) with r in St.
 destruct St as (Bs & Ge & (Mid & Hold) & Back).
 assert (Ln:length rs=2) by (unfold rs,lin3h15_e504_class.writes;rewrite length_map,length_seq;reflexivity).
 unfold light_rows in Light. unfold lin3e626_leaf.leafMass,lin3e626_leaf.leafData in Light,Hold.
 cbn [lin3e281_last.lastRow lin3e279_rows.child_size snd] in Light,Hold.
 unfold lin3e529_amount.stopMass in Light,Hold. rewrite Ln in Light,Hold.
 change (lin3e257_gate.outR d r 2) with (@lin3h16_e512_range.payout false k 0) in Light,Hold.
 change (dP d) with (upperP k) in Light,Hold. rewrite <-Eq in Hold.
 pose proof (mass_class _ _ _ _ _ _ _ _ _ Hold (fee_token k K)) as Cm.
 destruct (lin3e394_odd.odd_cross _ _ _ _ _ _ _ _ (lin3e373_cost.scales_jump k) Paid Mid Hold)
    as (s2 & Cross & Drop).
 set (q0:=S (Pnx (upperP k))) in *.
 destruct (lin3e620_marker.marker_class q q0 p b s2 _ _ _ (lin3e373_cost.scales_jump k) ltac:(lia) Size
   ltac:(change q0 with (lin3e230_fire.third k);lia) ltac:(rewrite Digit;exact NotOne)
   Light Mid Drop) as (v & Out & Low & Band & Cv).
 assert (Fr:lin3e25_body.Fin (snd (exitRear false q e (f mod 4)))).
 { Local Transparent exitRear. unfold exitRear. rewrite (proj2 (Nat.eqb_neq _ _) NotOne). apply lin3e59_chain.Fin_fzB. exists (@nil run). reflexivity. }
 destruct Fr as (R & Er).
 assert (Gap:gapsR Bs ([S0]^^v *> den R 0inf)=[S0]^^(N.to_nat (bigToken u x-2)) *>
   denZ (upperP k) (paidRows v (newRows [d] [requestRow k j] r p)) R).
 { unfold newRows. rewrite Token by (rewrite Rowe;exact Short). rewrite Rowe. exact (Back v R (upperP k)). }
 rewrite <-(lin3e13_turn.rs_tl0_rep v _) in Gap.
 destruct (shift_roomO false n (Fb1R (S n)) 3 u x Bs (repeat Tp (S v)) _ R _
    (lin3e548_count.early_room n 3 ltac:(lia)) C Ge eq_refl Gap) as (last & Move & At).
 exists R,v,last. split;[exact Er|]. split.
 { apply (band_limit _ _ _ (farSize false q+S e) (S (farSize false q+S e)));[unfold farSize;lia..|].
   change (sizeD q0 (p-2)) with e in Band. rewrite !fourS in *. pose proof (four_pos (farSize false q+S e)). lia. }
 split;[|split].
 - eapply evstep_progress_trans;[exact Run|]. eapply progress_trans;[exact Path|]. eapply evstep_progress_trans;[exact Cross|].
   eapply progress_trans;[exact Out|]. rewrite <-Er in Move. assert (Rear:snd (exitRear false q e (f mod 4))=snd (exitRear false q e 0)) by (unfold exitRear;rewrite (proj2 (Nat.eqb_neq _ _) NotOne);reflexivity). rewrite Rear in Move. exact Move.
 - pose proof (row_four n j v B) as Y. cbv zeta in Y. fold k in Y. rewrite <-Y. unfold lin3e540_start.firstReturn.
   rewrite (same_rows k (requestRow k j) (atDate k 3) (firstHeight k)). exact At.
 - destruct Short as ((_ & _ & _ & G0) & _). change (dP d) with (upperP k) in G0.
   pose proof (saved_class k 0 j K (lin3e550_scale.safe_early k 3 K ltac:(lia)) (start_large n j K B)) as Lc.
   unfold lin3e513_gap.saved in Lc. fold gf in Lc. rewrite Z2N.id in Cm by exact G0.
   assert (Db:(Z.of_nat b mod 4=Z.of_nat f mod 4)%Z) by (rewrite <-!(Nat2Z.inj_mod _ 4),Digit;reflexivity).
   clear - Cv Cm Lc Db. lia.
Qed.
End C4_w2.
(* From the opening of level 4 to call 0 (date 11), with v = 2 mod 4. *)
Section C4_w3.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e52_e2 lin3e197_guard lin3e91_chain lin3e35_kap lin3e221_loop
 lin3e476_step lin3e93_sweep lin3e607_class lin3zl4_start.
Local Open Scope nat_scope.
Local Opaque p4 jump_at lin3e540_entry.firstHeight lin3e230_fire.third.
Theorem first_call4c : exists R v z c,
 lin3e626_kind.suffix lin3e626_kind.PlainB (N.to_nat 182725)=lin3b2_rle.den R 0inf /\ lin3e621_exit.exitBand q4 (N.to_nat 119642) v /\
 (Z.of_nat v mod 4=2)%Z /\
 lin3e96_ind.swCfg 0 (lin3e96_ind.SwO q4 e2_s e2_n) -[tm]->+ c /\
 lin3e525_bridge.freeAt 0 (Fb1R 1) R (lin3e549_bounds.callDate 0) z c /\
 lin3e578_head.rootCall 4 0 z /\ List.tl z=[lin3e514_place.placed 4 2 (v+2)].
Proof.
 destruct start4c as (gd & h & j & c & G & [W1 W2] & Cj & Run & M).
 assert (G4:Z.of_nat gd=gap4) by (rewrite G,gapN_eq;reflexivity).
 cbn [fst snd] in W1,W2. rewrite G4 in W1,W2. rewrite gap4_mod in W2.
 assert (D:h mod 4=3) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod;exact W2).
 pose proof gap4_low as Low.
 pose proof (contact_one4 0 q4 h j c) as C. cbv zeta in C. change (level 0) with 4 in C.
 rewrite first4,jump4,third4 in C.
 destruct C as (R & v & s & F & B & Go & At & Cv).
 - unfold reserve_at,q4. clear. cbv iota. lia.
 - unfold q4. clear. lia.
 - unfold lin3e401_scale.far_scale,lin3e605_split.farSize,q4. clear. lia.
 - refine (Z.le_trans _ _ _ W1 (Z.le_trans _ _ _ Low _)). apply lin3e216_room.compare_p4. unfold lin3e233_train.z3. clear. lia.
 - rewrite D. discriminate.
 - exact M.
 - destruct (to_first_call 0 (Fb1R 1) R j (v+2) s (proj1 M)) as (z & dst & P & Free & Call & Tl).
   + change (level 0) with 4. unfold lin3e514_link.loaded. rewrite jump4.
     destruct B as [B _]. pose proof (lin3e216_room.compare_p4 (S (N.to_nat 119642)) (q4+N.to_nat 119642) ltac:(unfold q4;clear;lia)) as X. clear - B X. lia.
   + exact At.
   + exists R,v,z,dst. split.
     * rewrite lin3e626_kind.swept_transition,D in F. rewrite <-rear1. exact F.
     * split;[exact B|]. split;[clear - Cv Cj W2;lia|]. split;[|exact (conj Free (conj Call Tl))].
       exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Go P)).
Qed.
End C4_w3.
End lin3zl4_one.

Module lin3zl4_two.
(* Level 4, contact 2 (date 19): the second row can pay, the gate accepts, and digit and amount have known classes mod 4. *)
(* At level 4 the root can answer the calls up to call 9 (date 47). *)
Section S4_ok.
Import Lia.
Theorem calls_four : lin3e595_calls.callsOK 4 9.
Proof.
 unfold lin3e595_calls.callsOK. change (4-4) with 0. change (lin3e549_bounds.callDate 9) with 47. split.
 - apply lin3e550_scale.safe_early;lia.
 - apply lin3e548_count.early_room;lia.
Qed.
End S4_ok.
(* The second row pays its first visits: visit u at level k when early k u holds; at k=4 these are the visits 0 to 9 (early4). *)
Section S4_k5.
Import List Arith Lia NArith ZArith lin3e41_tow lin3e229_hit lin3e42_fast lin3e525_tick lin3e35_kap lin3e20_zone lin3e93_sweep lin3e41_fin lin3e514_deficit
 lin3e437_six lin3e554_source lin3e555_age lin3e476_step lin3e521_scale lin3e566_law lin3e570_row lin3e596_hit lin3e595_mass lin3e573_order lin3e550_early
 lin3e549_normal lin3e549_second.
Definition early k u := (149*Z.of_nat u+2*Z.of_nat k+601<=lin3e83_law.pK k)%Z.
Lemma early4 u : u<=9 -> early 4 u.
Proof. intro U. unfold early. assert (E:lin3e83_law.pK 4=1959%Z) by (vm_compute;reflexivity). rewrite E. lia. Qed.
Lemma early_fund k u : 4<=k -> early k u -> rowFund (secondD k) (initialUpper k) u.
Proof.
 intros K U. exact (lin3e596_link.second_funded k u K (lin3e550_early.safe_second k u K U)).
Qed.
End S4_k5.
(* Every exact value of the second row has the class of the ladder mod 4^(w+1), for w<=15 and every k>=4. *)
Section S4_k6.
Import List Arith Lia NArith ZArith lin3e93_sweep lin3e41_tow lin3e27_geo lin3e39_inst lin3e549_normal lin3e549_second lin3e35_kap lin3e595_mass
 lin3e554_source lin3e437_six lin3e566_law lin3e570_row lin3e572_frame lin3e573_order lin3e514_deficit lin3e622_scan.
Local Open Scope Z_scope.
Lemma lam2_part : (4^16 | lam2^2).
Proof. exists (lam2^2/4^16). vm_compute. reflexivity. Qed.
Lemma second_level k : (4<=k)%nat -> LvD (secondD k).
Proof. intro K. exact (lin3e41_fin.lvg3_T k ltac:(lia)). Qed.
Section Classes.
Variables k w : nat.
Hypothesis K : (4<=k)%nat.
Hypothesis W : (w<=15)%nat.
Hypothesis Wk : (2*S w<=PbK k)%nat.
Lemma scale_part : (lin3e9_inv.mZ w | 4^16).
Proof. unfold lin3e9_inv.mZ. exists (4^(16-Z.of_nat (S w))). rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma mass_part h j : (j<=h)%nat -> (lin3e9_inv.mZ w | capital (secondD k) (valueAt (secondD k) (initialUpper k) h j)).
Proof.
 intro J. rewrite mass_mark by (exact (second_level k K) || exact J).
 apply Z.divide_mul_r. unfold capital. rewrite scale3_here,offset3_here,(initial_mass k K).
 unfold regularPrice,basePrice. apply Z.divide_mul_r,Z.divide_mul_r,Z.divide_mul_r,Z.divide_mul_l.
 exact (Z.divide_trans _ _ _ scale_part lam2_part).
Qed.
Theorem value_class h j : (j<=h)%nat ->
 valueAt (secondD k) (initialUpper k) h j mod lin3e9_inv.mZ w=lin3e267_law.residue k w 0.
Proof.
 intro J. pose proof (mass_part h j J) as [a A]. unfold capital,vL in A. rewrite scale3_here,offset3_here in A.
 set (x:=valueAt (secondD k) (initialUpper k) h j) in *.
 pose proof (res_tower k w 1 ltac:(lia) Wk) as B.
 change (kapT k 1) with (kap3K k) in B. change (lamT 1) with lam3 in B.
 unfold lin3e267_law.residue. set (c:=cT k 1) in *.
 pose proof (lin3e9_inv.mZ_pos w) as Mp. set (m:=lin3e9_inv.mZ w) in *.
 apply Z.mod_divide in B;[|lia]. destruct B as [b B].
 destruct (Z.divide_trans _ _ _ scale_part lam3_div16) as [l L]. fold m in L.
 replace x with (c+(l*(x-c)-a+b)*m).
 - apply Z_mod_plus_full.
 - generalize dependent (kap3K k). generalize dependent lam3. intros. clearbody x c m. subst. nia.
Qed.
End Classes.
End S4_k6.
(* The hit of the second row's first visits is ready at k=4: its value is 5*target+19 mod 4^12, and the gate accepts this class (gate4). *)
Section S4_k7.
Import List Arith Lia NArith ZArith lin3e20_zone lin3e223_place lin3e38_lvl lin3e566_law lin3e93_sweep lin3e41_tow lin3e35_kap lin3e38_fin lin3e554_source
 lin3e437_six lin3e570_row lin3e572_frame lin3e573_order lin3e514_deficit lin3e622_scan lin3e555_age.
Theorem hit_class k w : 4<=k -> w<=15 -> 2*S w<=PbK k ->
 (initialHit (secondD k) (initialUpper k) mod lin3e9_inv.mZ w=
  (5*lin3e267_law.target k 0+19) mod lin3e9_inv.mZ w)%Z.
Proof.
 intros K W B. pose proof (regPL k 2 ltac:(lia)) as R. change (PL k 2) with (upstairs k) in R.
 rewrite (lin3e622_first.first_prices (secondD k) (initialUpper k) (second_level k K)).
 change (dP (secondD k)) with (upstairs k). rewrite <-lin3e229_hit.hit_closed by exact R.
 refine (lin3e272_residue.collision_residue k 0 w _ _ _ ltac:(lia) B _ _ _).
 - change (w<=upstairs k). unfold upstairs,upperP,Pnx,PK,PbK in *. lia.
 - exact (value_class k w K W B 0 0 (le_n _)).
 - exact (value_class k w K W B 1 0 (Nat.le_0_l _)).
Qed.
Lemma hit_bounds k : 4<=k -> early k 2 -> 
 (0<=initialHit (secondD k) (initialUpper k) /\ 4*initialHit (secondD k) (initialUpper k)<=p4 (2*S (upstairs k)+2))%Z.
Proof.
 intros K E. apply (first_hit (secondD k) (initialUpper k)).
 - exact (lin3e42_fast.regA_PL k 2 ltac:(lia)).
 - pose proof (lin3e596_hit.second_capital k K). lia.
 - intros h H. apply early_fund;[exact K|]. unfold early in *. lia.
Qed.
Lemma initial_hit k : initialHit (secondD k) (initialUpper k)=
 lin3e229_hit.hitY (upstairs k) (ageBase k 0) (ageBase k 1) (rowPrice (secondD k) (initialUpper k) 2).
Proof. unfold initialHit. rewrite input_second. reflexivity. Qed.
Lemma gate4 : lin3e580_sound.allGate (N.to_nat 125524) 10 11 0 (Z.to_N ((5*lin3e267_law.target 4 0+19) mod lin3e9_inv.mZ 11))=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma accept_class P N a j t x r : N=2*S P+2 -> (0<=x)%Z -> (x mod lin3e9_inv.mZ j=r)%Z ->
 lin3e580_sound.allGate N a j t (Z.to_N r)=true -> lin3e581_paid.accepts P x.
Proof.
 intros -> L C G. exists a,j,t. rewrite (lin3e33_l2.to_N_mod _ j L), C. exact G.
Qed.
Lemma size4 : N.to_nat 125524=2*S (upstairs 4)+2.
Proof. apply Nat.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma wide4 : 2*S 11<=PbK 4.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Lemma hit_accepted4 : lin3e581_paid.accepts (upstairs 4) (initialHit (secondD 4) (initialUpper 4)).
Proof.
 refine (accept_class _ _ 10 11 0 _ _ size4 (proj1 (hit_bounds 4 (le_n _) (early4 2 ltac:(lia)))) _ gate4).
 exact (hit_class 4 11 (le_n _) ltac:(lia) wide4).
Qed.
Theorem armed_from k u : 4<=k -> early k 2 -> (2048*p4 (upstairs k+upstairs k)<=u)%Z ->
 lin3e581_paid.accepts (upstairs k) (initialHit (secondD k) (initialUpper k)) ->
 lin3e619_short.armed (secondD k) u (ageBase k 0) (ageBase k 1) (ageBase k 2) (rowPrice (secondD k) (initialUpper k) 2).
Proof.
 intros K E U A.
 assert (F:forall h,h<3 -> rowFund (secondD k) (initialUpper k) h).
 { intros h H. apply early_fund;[exact K|]. unfold early in *. lia. }
 pose proof (lin3e42_fast.regA_PL k 2 ltac:(lia)) as R. change (lin3e42_fast.RegA (dP (secondD k))) in R.
 pose proof (lin3e689_arm.first_arm (secondD k) (initialUpper k) u R (Z.lt_le_incl _ _ (lin3e596_hit.second_capital k K))
   (lin3e413_seed.seed_upper _ _ R (lin3e41_fin.lvg3_T k ltac:(lia)) U) F (fun _=>A)) as H.
 cbv zeta in H. rewrite input_second in H. exact (proj1 H).
Qed.
End S4_k7.
(* The seed of the second row at contact 2 lies between v/2-8*p4(third) and v+32*p4(upperP); so the row is armed and its merge gap is short. Every k>=4. *)
Section S4_k8.
Import List Arith Lia NArith ZArith lin3e255_tick lin3e507_seq lin3e20_zone lin3e35_kap lin3e223_place lin3e93_sweep lin3e41_tow lin3e38_fin lin3e230_fire
 lin3e546_gate lin3e505_pay lin3e554_source lin3e437_six lin3e570_row lin3e514_deficit lin3e622_scan lin3e555_age.
Local Open Scope Z_scope.
Lemma p4_up a b : (a<=b)%nat -> p4 a<=p4 b.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma p4_more a b : p4 (a+b)=p4 a*p4 b.
Proof. rewrite !p4_eq,Nat2Z.inj_add. apply Z.pow_add_r;lia. Qed.
Lemma p4_one a : 1<=p4 a.
Proof. rewrite p4_eq. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat a) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma rest_bounds k v : (4<=k)%nat -> rootLimit k 7 -> 2*(2+3072*(p4 (upperP k)*p4 (upperP k)))<=Z.of_nat v ->
 Z.of_nat v<=2*lin3e513_gap.rest k 2 v+16*p4 (third k) /\ lin3e513_gap.rest k 2 v<=Z.of_nat v+32*p4 (upperP k).
Proof.
 intros K H B. pose proof (lin3e557_band.at_four k 2 K H) as R.
 destruct (proj1 (lin3e595_range.regular_lands k 2 K R)) as [Y [W _]].
 pose proof (lin3e297_interval.bill_interval (upperP k) (lin3e512_range.payout k 2) (fee k 2)
    (lin3e42_fast.regA_PL k 1 ltac:(lia)) Y W) as I.
 change (0<=lin3e513_gap.cost k 2<=8*p4 (third k)) in I.
 destruct R as (C & _ & D & _).
 pose proof (lin3e288_class.max_width _ (root_ok k 0 0 0 ltac:(lia))) as M.
 change (4*M2K k<=4^Z.of_nat (upperP k)) in M.
 pose proof (lin3e557_band.actual_range k (2*2) 2 7 K ltac:(lia) H eq_refl) as [_ C2].
 pose proof (lin3e557_band.actual_range k (2*2+1) 3 7 K ltac:(lia) H eq_refl) as [D2 _].
 assert (X:Z.of_nat v<=2*lin3e513_gap.saved k 2 v /\ lin3e513_gap.saved k 2 v<=Z.of_nat v+32*p4 (upperP k)).
 { unfold lin3e513_gap.saved. rewrite lin3e513_gap.lock_value. split.
   - exact (lin3e391_range.lower_at (upperP k) v (exitPay k (2*2) 2) (exitPay k (2*2+1) 3) (lin3e42_fast.regA_PL k 1 ltac:(lia)) B C ltac:(lia)).
   - exact (lin3e232_upper.frozen_upper k v (exitPay k (2*2) 2) (exitPay k (2*2+1) 3) ltac:(lia) ltac:(lia) D2). }
 unfold lin3e513_gap.rest. lia.
Qed.
Theorem armed_band k v : (4<=k)%nat -> rootLimit k 7 -> early k 2 ->
 lin3e581_paid.accepts (upstairs k) (initialHit (secondD k) (initialUpper k)) ->
 p4 (2*upstairs k+8)<=Z.of_nat v -> Z.of_nat v<=p4 (4*upstairs k+7) ->
 let u:=lin3e513_gap.rest k 2 v in
 lin3e619_short.armed (secondD k) u (ageBase k 0) (ageBase k 1) (ageBase k 2) (rowPrice (secondD k) (initialUpper k) 2) /\
 lin3e619_guard.shortInterval (upstairs k) (ageBase k 0) u.
Proof.
 intros K H E A L U u. set (P:=upstairs k) in *.
 assert (T:(third k=S P /\ upperP k+upperP k+7<=P /\ 1<=P)%nat).
 { unfold P,upstairs,third. unfold Pnx. unfold upperP. unfold Pnx. lia. }
 destruct T as (T & Q & P1).
 pose proof (p4_one (P+P)) as O. pose proof (p4_up (S P) (P+P) ltac:(lia)) as O1.
 pose proof (p4_up (upperP k+upperP k+7) (P+P) ltac:(lia)) as O2. rewrite (p4_more (upperP k+upperP k) 7),(p4_more (upperP k) (upperP k)) in O2. change (p4 7) with 16384 in O2.
 pose proof (p4_up (upperP k) (P+P) ltac:(lia)) as O3. pose proof (p4_one (upperP k+upperP k)) as O4. rewrite p4_more in O4.
 replace (2*P+8)%nat with ((P+P)+8)%nat in L by lia. rewrite p4_more in L. change (p4 8) with 65536 in L.
 assert (V0:2*(2+3072*(p4 (upperP k)*p4 (upperP k)))<=Z.of_nat v) by (clear - L O O2 O4;lia).
 destruct (rest_bounds k v K H V0) as [R1 R2]. fold u in R1,R2. rewrite T in R1.
 assert (U0:2048*p4 (P+P)<=u) by (clear - R1 O1 L O;lia).
 pose proof (armed_from k u K E U0 A) as Ar. split;[exact Ar|].
 destruct Ar as (Reg & _ & Lone & _).
 pose proof (lin3e619_fee.fee_bounds (secondD k) (ageBase k 0) Reg Lone) as F. cbv zeta in F.
 change (dP (secondD k)) with P in F.
 assert (Z1:p4 (S (Pnx P))=16*p4 (4*P+7)).
 { replace (S (Pnx P)) with ((4*P+7)+2)%nat by (unfold Pnx;lia). rewrite p4_more. change (p4 2) with 16. lia. }
 unfold lin3e619_guard.shortInterval. rewrite Z1. lia.
Qed.
End S4_k8.
(* The numbers of level 4 that contact 2 needs. *)
Section S4_k9.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e52_e2 lin3e91_chain lin3e20_zone lin3e221_loop lin3e93_sweep
 lin3e607_class lin3zl4_start lin3zl4_one.
Local Open Scope nat_scope.
Lemma up4 : lin3e514_deficit.upstairs 4=N.to_nat 62760.
Proof. apply Nat.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma next4 : S (Pnx (lin3e514_deficit.upstairs 4))=N.to_nat 251049.
Proof. rewrite up4. unfold Pnx. lia. Qed.
Lemma band4 v : (p4 (N.to_nat 182726)<=Z.of_nat v<=512*p4 (N.to_nat 182726))%Z ->
 (p4 (2*lin3e514_deficit.upstairs 4+8)<=Z.of_nat (v+2) /\ Z.of_nat (v+2)<=p4 (4*lin3e514_deficit.upstairs 4+7))%Z.
Proof.
 rewrite up4. set (b:=N.to_nat 182726).
 assert (N1:2*N.to_nat 62760+8<=b) by (unfold b;lia).
 assert (N2:b+5<=4*N.to_nat 62760+7) by (unfold b;lia).
 pose proof (p4_up _ _ N1) as H1. pose proof (p4_up _ _ N2) as H2. rewrite p4_more in H2.
 change (p4 5) with 1024%Z in H2. pose proof (p4_one b) as H3. clear N1 N2. clearbody b.
 revert H1 H2 H3. generalize (p4 (2*N.to_nat 62760+8)) (p4 (4*N.to_nat 62760+7)) (p4 b). intros. lia.
Qed.
Lemma spacing4 : lin3e521_scale.spacing (lin3e514_deficit.upstairs 4) (N.to_nat 119642).
Proof. unfold lin3e521_scale.spacing,lin3e20_zone.PEof. rewrite up4. lia. Qed.
Lemma stable4 : lin3e628_ratio.stableSize lin3e626_kind.PlainB (N.to_nat 182725) (S (Pnx (lin3e514_deficit.upstairs 4))).
Proof. rewrite next4. unfold lin3e628_ratio.stableSize. cbn [lin3e628_ratio.slack]. split;[exact I|]. lia. Qed.
Lemma hit_small4 : (4*lin3e229_hit.hitY (lin3e514_deficit.upstairs 4) (lin3e555_age.ageBase 4 0) (lin3e555_age.ageBase 4 1) (lin3e570_row.rowPrice (lin3e437_six.secondD 4) (lin3e554_source.initialUpper 4) 2)<=p4 (2*S (lin3e514_deficit.upstairs 4)+2))%Z.
Proof. rewrite <-initial_hit. exact (proj2 (hit_bounds 4 (le_n _) (early4 2 ltac:(lia)))). Qed.
End S4_k9.
(* The final digit for a single waiting row only depends on its last gap. *)
Section C4_x1.
Import Individual62 ES_v3 List Arith Lia NArith ZArith Bool ListNotations lin3e9_inv lin3e27_geo lin3e34_tr lin3e41_tow lin3e20_zone lin3e525_tick
 lin3e526_stop lin3zl4_one.
Local Open Scope Z_scope.
Local Opaque Pnx.
Theorem leaf_digit P y g gf d ds row ss r : shortPath d ds row ss r -> Pnx (dP d)=P ->
 tl (zoneT (d::ds) (row::ss) [])=[lvOf P ([y],sixGap P,Some g,Some gf)] ->
 lin3e42_fast.RegA P -> Z.of_nat P mod 4=0 ->
 Z.of_nat (lin3e93_sweep.bres (lin3e626_leaf.leafReading (d::ds) (row::ss) r))=Z.of_N gf mod 4.
Proof.
 intros Short Up E Reg P0. destruct row as [[[rs0 G0] [g0|]] [gf0|]];try (destruct ds;contradiction).
 destruct ds as [|e es]; destruct Short as [_ Short]; destruct ss as [|z zs];try contradiction;[discriminate E|].
 destruct Short as [De Short]. rewrite Up in De. cbn [zoneT tl] in E. rewrite De in E.
 destruct z as [[[rs Gz] [a|]] [b|]];try (destruct es;contradiction).
 assert (J:es=[]/\zs=[]).
 { destruct es as [|f es]; destruct zs as [|z zs];cbn [shortPath] in Short;try (destruct Short;contradiction);[split;reflexivity|discriminate E]. }
 destruct J as [-> ->]. destruct Short as ((Sc & _ & _ & Gp) & _). rewrite De in Gp.
 cbn [zoneT lvOf] in E. injection E as El Ea Eb. subst a b.
 cbn [lin3e626_leaf.leafReading lin3e626_leaf.leafData lin3e281_last.lastRow fst]. unfold lin3e529_amount.stopValue. rewrite De.
 rewrite lin3c5_mod.reading_class,Z2N.id by exact Gp. exact (lin3e348_residue.child_fee _ gf Reg P0).
Qed.
End C4_x1.
(* The second row's last gap has class v+2, where v is the load of the root row. *)
Section C4_x3.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3e38_fin lin3r_rules lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow
 lin3e93_sweep lin3e35_kap lin3zl4_one lin3e607_class lin3zl4_start.
Local Open Scope Z_scope.
Lemma upstairs_four k : (4<=k)%nat -> Z.of_nat (lin3e514_deficit.upstairs k) mod 4=0.
Proof. intro K. pose proof (width_four k ltac:(lia)). unfold lin3e514_deficit.upstairs,upperP,Pnx. lia. Qed.
(* the load v of the root row reaches the seed of the second row *)
Theorem row_seed_class k v : (4<=k)%nat -> lin3e546_gate.rootLimit k 7 ->
 2*(2+3072*(p4 (upperP k)*p4 (upperP k)))<=Z.of_nat v ->
 lin3e513_gap.rest k 2 v mod 4=(Z.of_nat v+2) mod 4.
Proof.
 intros K H B. assert (R:lin3e42_fast.RegA (upperP k)) by exact (lin3e42_fast.regA_PL k 1 ltac:(lia)).
 pose proof (saved_class k 2 v K H B) as L.
 pose proof (lin3e348_mod.bill_four (upperP k) (lin3e512_range.payout k 2) (lin3e507_seq.fee k 2) R) as F.
 change (lin3e513_gap.cost k 2 mod 4=0) in F.
 change (lin3e513_gap.rest k 2 v) with (lin3e513_gap.saved k 2 v-lin3e513_gap.cost k 2). lia.
Qed.
End C4_x3.
(* Contact 2 uses the usual first short contact with no callers. *)
Section C4_x4.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e52_e2 lin3e91_chain lin3e20_zone lin3e221_loop lin3e223_place
 lin3e41_tow lin3e93_sweep lin3e607_class lin3zl4_start lin3zl4_one.
Local Open Scope nat_scope.
Lemma upper_twice m : upperP m+upperP m+7<=lin3e514_deficit.upstairs m.
Proof. unfold lin3e514_deficit.upstairs. unfold Pnx. unfold upperP. unfold Pnx. lia. Qed.
Lemma double_reach a b : a<=b -> a<=2*b+8.
Proof. lia. Qed.
Import lin3e626_kind lin3e91_chain lin3e615_edit lin3e514_deficit lin3e555_age lin3b2_rle.
Definition resumedC n w p (gf:N) c :=
 let k:=level n in let P:=upstairs k in let q:=S (Pnx P) in
 exists rho R v dst,
 suffix (nextKind PlainB rho) (nextSize PlainB p q rho)=den R 0inf /\ payBand p q v /\
 c -[tm]->+ dst /\ lin3e617_lift.pending n (Fb1R (S n)) R [] P (ageBase k) 3 (paidRows v w) dst /\
 (Z.of_nat rho=Z.of_N gf mod 4)%Z.
Section Second.
Variables (n:nat). Let k:=level n.
Let d:=lin3e437_six.secondD k. Let P:=lin3e514_deficit.upstairs k. Let g:=lin3e555_age.ageBase k.
Theorem contact_two_class R z c v x y p h :
 lin3e595_calls.callsOK k x -> 3<=x -> lin3e546_gate.rootLimit k 7 ->
 (2*(2+3072*(p4 (upperP k)*p4 (upperP k)))<=Z.of_nat v)%Z ->
 let u:=lin3e513_gap.rest k 2 v in
 lin3e619_short.armed d u (g 0) (g 1) (g 2) y -> lin3e619_guard.shortInterval P (g 0) u ->
 (4*lin3e229_hit.hitY P (g 0%nat) (g 1%nat) y<=p4 (2*S P+2))%Z -> lin3e521_scale.spacing P h ->
 lin3e628_ratio.stableSize lin3e626_kind.PlainB p (S (Pnx P)) -> lin3e626_kind.suffix lin3e626_kind.PlainB p=lin3b2_rle.den R 0inf ->
 lin3e578_head.rootCall k 0 z -> List.tl z=[lin3e514_place.placed k 2 v] ->
 lin3e525_bridge.freeAt n (lin3e91_chain.Fb1R (S n)) R (lin3e549_bounds.callDate 0) z c ->
 exists w gf dst, c -[tm]->+ dst /\ resumedC n w p gf dst /\ (Z.of_N gf mod 4=(Z.of_nat v+2) mod 4)%Z /\
  List.tl w=[] /\ w<>[] /\ lin3e552_scan.observed P (g 2) (lin3e619_place.readyPair P (g 0) (g 1) u) w.
Proof.
 intros X3 L Lim Big u A Sh Hit Sp Size Rear Call Tl Free.
 assert (K:4<=k) by (unfold k,level;lia).
 assert (Pd:lin3e617_lift.pending n (lin3e91_chain.Fb1R (S n)) R [] P g 0 (lin3e572_start.singleton P u) c).
 { exists z. split;[exact Call|]. split;[|exact Free]. rewrite Tl. exact (lin3e617_path.noCaller _ _ _ _). }
 pose proof A as (Reg & Seed & Lone & Bud & _).
 assert (M:lin3e583_pass.routeActions P g 0 1 false 0 (lin3e572_start.singleton P u) false 0 (lin3e614_seed.merged P (g 0) u)).
 { exists false,0,(lin3e614_seed.merged P (g 0) u).
   split;[exact (lin3e614_seed.paid_merge d u (g 0) false 0 Seed Lone)|]. repeat split. }
 destruct (lin3e617_lift.advance_calls n _ R [] P g 0 _ c x 1 _ K X3 ltac:(cbn [lin3e617_path.clockAt];lia) (le_n 1) Pd I M) as (b & Run & N1).
 destruct (lin3e623_detail.detailed_request n R [] d g u b x h y PlainB p K X3 L N1 I A Sh Hit Sp Size Rear)
   as (w & rho & Rt & amt & last & Dig & _ & Suf & Pay & Path & Pend & Ob & Ne & Tw).
 assert (P0:(Z.of_nat P mod 4=0)%Z) by exact (upstairs_four k K).
 destruct (Dig eq_refl) as (dr & ds & row & ss & Hp & Short & Top & Dr).
 exists w,(lin3e619_balance.savedWord P (g 0) u),b.
 split;[exact Run|]. split.
 { exists rho,Rt,amt,last. refine (conj Suf (conj Pay (conj Path (conj Pend _)))).
   rewrite Dr. exact (leaf_digit P (g 1) (lin3e271_full.train_cost P (g 0) (g 1))
     (lin3e619_balance.savedWord P (g 0) u) dr ds row ss _ Short ltac:(rewrite Hp;reflexivity) Top Reg P0). }
 split;[|exact (conj Tw (conj Ne Ob))].
 exact (eq_trans (lin3c5_mod.merged_class d (g 0) u Reg P0 Seed Lone) (row_seed_class k v K Lim Big)).
Qed.
End Second.
Theorem contact_two4c : exists u y w gf dst,
 let P:=lin3e514_deficit.upstairs 4 in let g:=lin3e555_age.ageBase 4 in
 lin3e96_ind.swCfg 0 (lin3e96_ind.SwO q4 e2_s e2_n) -[tm]->+ dst /\
 resumedC 0 w (N.to_nat 182725) gf dst /\ (Z.of_N gf mod 4=2)%Z /\
 lin3e619_short.armed (lin3e437_six.secondD 4) u (g 0) (g 1) (g 2) y /\
 List.tl w=[] /\ w<>[] /\ lin3e552_scan.observed P (g 2) (lin3e619_place.readyPair P (g 0) (g 1) u) w.
Proof.
 destruct first_call4c as (R & v & z & c & Rear & [L U] & Cv & Run & Free & Call & Tl).
 assert (Q:q4+N.to_nat 119642=N.to_nat 182726) by (unfold q4;lia). rewrite Q in L,U.
 assert (J:lin3e546_gate.rootLimit 4 7) by (apply lin3e550_scale.safe_early;lia).
 pose proof (armed_band 4 (v+2) (le_n _) J (early4 2 ltac:(lia)) hit_accepted4) as A. cbv zeta in A.
 destruct (band4 v (conj L U)) as [V1 V2]. destruct (A V1 V2) as [Ar Sh].
 assert (Big:(2*(2+3072*(p4 (upperP 4)*p4 (upperP 4)))<=Z.of_nat (v+2))%Z).
 { pose proof (upper_twice 4) as T.
   pose proof (p4_up _ _ (double_reach _ _ T)) as O.
   rewrite (p4_more (upperP 4+upperP 4) 7),(p4_more (upperP 4) (upperP 4)) in O. change (p4 7) with 16384%Z in O.
   pose proof (p4_one (upperP 4+upperP 4)) as O1. rewrite p4_more in O1. clear - O O1 V1. lia. }
 pose proof (contact_two_class 0 R z c (v+2) 9 (lin3e570_row.rowPrice (lin3e437_six.secondD 4) (lin3e554_source.initialUpper 4) 2) (N.to_nat 182725) (N.to_nat 119642)) as C.
 change (level 0) with 4 in C. cbv zeta in C.
 assert (T3:3<=9) by (clear;lia).
 specialize (C calls_four T3 J Big Ar Sh hit_small4 spacing4 stable4 Rear Call Tl Free).
 destruct C as (w & gf & dst & Go & Res & Cg & T & Ne & Ob).
 exists (lin3e513_gap.rest 4 2 (v+2)),(lin3e570_row.rowPrice (lin3e437_six.secondD 4) (lin3e554_source.initialUpper 4) 2),w,gf,dst. cbv zeta.
 split;[exact (progress_trans _ _ _ _ Run Go)|]. split;[exact Res|].
 split;[rewrite Cg;clear - Cv;lia|]. split;[exact Ar|]. split;[exact T|]. split;[exact Ne|exact Ob].
Qed.
End C4_x4.
End lin3zl4_two.

Module lin3zl4_clock.
(* Level 4, from contact 2 to date 48. The contact digit is 2, which suffices to identify the train. *)
(* Every later hit of the second row that its prices reach is ready (fourFund): four_from for every level k>=4 whose gate accepts the hit, four_at4 for the visits h<=6 at k=4. *)
Section S4_k10.
Import List Arith Lia NArith ZArith lin3e20_zone lin3e35_kap lin3e223_place lin3e93_sweep lin3e41_tow lin3e554_source lin3e437_six lin3e570_row lin3e570_slots
 lin3e572_frame lin3e573_land lin3e514_deficit lin3zl4_two.
Section Hits.
Variables k h : nat.
Hypothesis K : 4<=k.
Hypothesis E : early k (h+3).
Let d := secondD k. Let r := initialUpper k.
Lemma funds i : i<=h+3 -> rowFund d r i.
Proof. intro H. apply early_fund;[exact K|]. unfold early in *. lia. Qed.
Lemma later_bounds : (0<=hitAt d r h /\ 4*hitAt d r h<=p4 (2*S (dP d)+2))%Z.
Proof.
 apply row_hit.
 - exact (lin3e42_fast.regA_PL k 2 ltac:(lia)).
 - pose proof (lin3e596_hit.second_capital k K). unfold d,r. lia.
 - intros i I. apply funds. lia.
Qed.
Lemma later_class w : w<=15 -> 2*S w<=PbK k ->
 (hitAt d r h mod lin3e9_inv.mZ w=(5*lin3e267_law.target k 0+19) mod lin3e9_inv.mZ w)%Z.
Proof.
 intros W B. unfold hitAt,feeAt.
 rewrite (lin3e271_full.train_price d _ _ (lin3e41_fin.lvg3_T k ltac:(lia)) (proj1 (lin3e570_block.price_bounds _ _ _ (funds (S h) ltac:(lia)))) (proj1 (lin3e570_block.price_bounds _ _ _ (funds (S (S h)) ltac:(lia))))).
 refine (lin3e272_residue.collision_residue k 0 w _ _ _ ltac:(lia) B _ _ _).
 - change (w<=upstairs k). unfold upstairs,upperP,Pnx,PK,PbK in *. lia.
 - exact (value_class k w K W B (S h) (S h/2) ltac:(pose proof (Nat.Div0.mul_div_le (S h) 2);lia)).
 - exact (value_class k w K W B (S (S h)) (S (S h)/2) ltac:(pose proof (Nat.Div0.mul_div_le (S (S h)) 2);lia)).
Qed.
Theorem four_from : lin3e581_paid.accepts (upstairs k) (hitAt d r h) -> lin3e630_seed.fourFund d r h.
Proof.
 intro A. split;[intros i I;apply funds;lia|].
 apply lin3e582_route.accepted_route;[exact later_bounds|exact A].
Qed.
End Hits.
Theorem four_at4 h : h<=6 -> lin3e630_seed.fourFund (secondD 4) (initialUpper 4) h.
Proof.
 intro H. assert (E:early 4 (h+3)) by (apply early4;lia).
 apply (four_from 4 h (le_n _) E).
 refine (accept_class _ _ 10 11 0 _ _ size4 (proj1 (later_bounds 4 h (le_n _) E)) _ gate4).
 exact (later_class 4 h (le_n _) E 11 ltac:(lia) wide4).
Qed.
End S4_k10.
(* The clock from after contact 2 to call 9 (date 47), at every level where the visits 3 to 8 are paid; there is no caller between the root and the second row. *)
Section S4_k11.
(* the single row: its gap is short and nothing rises from it *)
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3e42_fast lin3r_rules lin3e221_loop lin3e20_zone lin3e41_tow lin3e93_sweep.
Local Open Scope nat_scope.
Definition restSingle C t := lin3e536_flow.narrowSeed C t /\ lin3e306_gap.short_gap C t /\ (forall x v, ~lin3e525_tick.Rise C x (lin3e572_start.singleton C t) v).
Theorem to_call9 n R v w u y p c :
 let k:=level n in let d:=lin3e437_six.secondD k in let r:=lin3e554_source.initialUpper k in
 let P:=lin3e514_deficit.upstairs k in let C:=Pnx P in let g:=lin3e555_age.ageBase k in
 let t:=lin3e570_slots.sentAt d r 3 (N.of_nat v) in
 lin3e595_calls.callsOK k 9 -> 20<=p -> p+6<=S C -> lin3e626_kind.payBand p (S C) v ->
 lin3e619_short.armed d u (g 0) (g 1) (g 2) y ->
 lin3e552_scan.observed P (g 2) (lin3e619_place.readyPair P (g 0) (g 1) u) w -> List.tl w=[] ->
 lin3e630_seed.fourFund d r 3 -> (forall i,7<=i<9 -> lin3e570_row.rowFund d r i) ->
 lin3e617_lift.pending n (lin3e91_chain.Fb1R (S n)) R [] P g 3 (lin3e615_edit.paidRows v w) c ->
 exists w' dst, c -[tm]->+ dst /\ lin3e617_lift.pending n (lin3e91_chain.Fb1R (S n)) R [] P g 9 w' dst /\
  lin3e570_row.present d r 9 w' /\ lin3e551_read.visible w'=lin3e729_quiet.advanceFields d r 7 2 (3,lin3e570_slots.keptAt d r 3,None,None) /\
  List.tl w'=lin3e572_start.singleton C t /\ restSingle C t.
Proof.
 intros k d r P C g t X L U B Ar Ob Tl F4 F2 Pd.
 assert (K:4<=k) by (unfold k,level;lia).
 assert (R0:RegA P) by exact (lin3e42_fast.regA_PL k 2 ltac:(lia)).
 assert (R1:RegA C) by exact (lin3e42_fast.regA_PL k 3 ltac:(lia)).
 assert (Dv:LvD d) by exact (lin3e41_fin.lvg3_T k ltac:(lia)).
 assert (G:lin3e570_row.rowIn d r=g) by exact (lin3e572_frame.input_second k).
 pose proof (lin3e638_slots.armed_present d r u y) as Pr. cbv zeta in Pr. rewrite G in Pr. specialize (Pr Ar).
 assert (Ob':lin3e552_scan.observed P (lin3e570_row.rowIn d r 2) (lin3e619_place.readyPair P (g 0) (g 1) u) w) by (rewrite G;exact Ob).
 pose proof (lin3e630_paid.after_payment d r 3 _ w v p R0 Dv eq_refl Pr Ob' Tl B) as Em.
 destruct (lin3e630_seed.paid_block d r 3 v p _ R0 R1 L U B F4 eq_refl Em) as (w1 & A1 & (Pr1 & V1 & T1) & Na).
 destruct (lin3e729_quiet.quiet_exact d r 7 2 w1 F2 Pr1 ltac:(change (3+4) with 7 in V1;rewrite V1;cbn;lia)) as (w2 & A2 & Pr2 & T2 & Ph).
 rewrite G in A1,A2.
 pose proof (lin3e583_pass.route_join P g 3 4 2 _ _ _ _ _ _ _ _ _ A1 A2) as A3.
 destruct (lin3e617_lift.advance_calls n _ R [] P g 3 _ c 9 6 _ K X (le_n _) ltac:(lia) Pd I A3) as (dst & Run & Pd').
 exists w2,dst. split;[exact Run|]. split;[exact Pd'|]. split;[exact Pr2|].
 split;[change (3+4) with 7 in V1;rewrite Ph,V1;reflexivity|]. split;[rewrite T2;exact T1|exact Na].
Qed.
End S4_k11.
(* The rear of level 4 after contact 2, by the digit rho of the contact. *)
Section S4_k12.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e52_e2 lin3e91_chain lin3e20_zone lin3e221_loop lin3e93_sweep
 lin3zl4_start lin3zl4_one lin3zl4_two.
Local Open Scope nat_scope.
Definition rear4 rho := lin3e626_kind.suffix (lin3e626_kind.nextKind lin3e626_kind.PlainB rho)
 (lin3e626_kind.nextSize lin3e626_kind.PlainB (N.to_nat 182725) (S (Pnx (lin3e514_deficit.upstairs 4))) rho).
End S4_k12.
(* One root step at a call, with the second row alone behind the root and not full; any level, any call u. *)
Section S4_k13.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow.
Local Open Scope nat_scope.
Theorem step_call n Fb R u w c :
 let k:=level n in let d:=lin3e437_six.secondD k in let r:=lin3e554_source.initialUpper k in let Q:=lin3e549_bounds.callDate u in
 lin3e546_gate.rootLimit k Q -> lin3e525_relay.roomAt n Q -> lin3e570_row.rowFund d r u -> lin3e570_row.present d r u w ->
 lin3e257_forget.phaseR (lin3e551_read.visible w)<3 ->
 lin3e617_lift.pending n Fb R [] (lin3e514_deficit.upstairs k) (lin3e555_age.ageBase k) u w c ->
 exists z dst,c -[tm]->+ dst /\ lin3e525_bridge.freeAt n Fb R (S Q) z dst /\
  lin3e544_head.rootShape k (S Q) z /\ lin3e558_idle.rootStock k z /\ lin3e551_gap.restoredHead k (S u) z /\
  lin3e570_row.present d r (S u) (List.tl z) /\ List.tl (List.tl z)=List.tl w /\
  lin3e551_read.visible (List.tl z)=lin3e257_budget.localNext d (lin3e570_row.rowIn d r u) (lin3e551_read.visible w).
Proof.
 intros k d r Q L Room F Pr Ph (s & Call & T & Free). assert (K:4<=k) by (unfold k,level;lia).
 assert (E:List.tl s=w) by (inversion T;reflexivity). cbn [lin3e617_path.clockAt] in Call,Free.
 destruct (lin3e729_quiet.quiet_exact d r u 1 w ltac:(intros i I;replace i with u by lia;exact F) Pr ltac:(lia)) as (w' & A & Pr' & Tl & P').
 rewrite Nat.add_1_r in Pr'. cbn [lin3e729_quiet.advanceFields] in P'.
 destruct A as (h & i & v & A & (-> & -> & ->)).
 assert (G:lin3e570_row.rowIn d r=lin3e555_age.ageBase k) by exact (lin3e572_frame.input_second k). rewrite G in A. rewrite <-E in A.
 destruct (lin3e595_calls.regular_accept k u false 0 s false 0 w' K Call L A) as (z & Go & Stock & Tz & Shape & Sent).
 pose proof (lin3e578_gap.gap_call k u s z K Call Sent) as Head.
 pose proof (lin3e614_free.flat_action _ _ _ _ _ _ _ _ Go eq_refl) as Up.
 destruct (lin3e614_free.free_single n Fb R Q s z c Room Free Up) as (dst & Run & At).
 exists z,dst. split;[exact Run|]. split;[exact At|]. split;[exact Shape|]. split;[exact Stock|]. split;[exact Head|].
 rewrite Tz. split;[exact Pr'|]. split;[exact Tl|exact P'].
Qed.
Lemma slots_call k u z : 1<=u -> lin3e551_gap.restoredHead k (S u) z -> lin3e551_read.visible z=lin3e720_land.slots k (S (lin3e549_bounds.callDate u)).
Proof.
 intros U (G & V & _ & E). rewrite V. unfold lin3e720_land.slots.
 assert (F:lin3e668_law.finalCall (S (lin3e549_bounds.callDate u))=u).
 { unfold lin3e668_law.finalCall. assert (E4:S (lin3e549_bounds.callDate u)-12=u*4) by (unfold lin3e549_bounds.callDate;lia). rewrite E4. apply Nat.div_mul. discriminate. }
 unfold lin3e720_land.tailPhase. rewrite F,Nat.sub_diag. rewrite <-E,N2Z.id. reflexivity.
Qed.
(* the root row at date q: its shape, what it shows, and the runs B behind it *)
Definition joinAt n q (B:list run) (c:Q*tape) : Prop :=
 exists R z, lin3e544_head.rootShape (level n) q z /\ lin3e558_idle.rootStock (level n) z /\
  lin3e551_read.visible z=lin3e720_land.slots (level n) q /\
  lin3e669_entry.onRoot n R q z c /\ lin3e20_zone.runsZ (lin3e20_zone.Pnx (lin3e223_place.upperP (level n))) (List.tl z) R=B.
End S4_k13.
(* Only the contact digit matters at the exit. *)
Section C4_x5.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e52_e2 lin3e91_chain lin3e20_zone lin3e221_loop lin3e41_tow lin3e93_sweep
 lin3zl4_start lin3zl4_one lin3zl4_two.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma prices4 : lin3e640_stop.lastPrices (lin3e437_six.secondD 4) (lin3e554_source.initialUpper 4) 3.
Proof. split;[apply four_at4;clear;lia|]. intros i I. apply early_fund;[apply le_n|]. apply early4. clear - I. lia. Qed.
Theorem join48_4c : exists R v w dst,
 let P:=lin3e514_deficit.upstairs 4 in let d:=lin3e437_six.secondD 4 in let r:=lin3e554_source.initialUpper 4 in
 lin3e96_ind.swCfg 0 (lin3e96_ind.SwO q4 e2_s e2_n) -[tm]->+ dst /\
 joinAt 0 48 (runsZ P w R) dst /\ rear4 2=lin3b2_rle.den R 0inf /\
 lin3e626_kind.payBand (N.to_nat 182725) (S (Pnx P)) v /\
 lin3e738_exact.exactTen d r 3 w /\ lin3e640_stop.atTen d r 3 v w.
Proof.
 destruct contact_two4c as (u & y & w0 & gf & c0 & Run0 & Res & Cg & Ar & Tl & Ne & Ob).
 destruct Res as (rho & R & v & dst0 & Rear & Pay & Go0 & Pd0 & Cr).
 assert (Rh:rho=2) by (rewrite Cg in Cr;clear - Cr;lia). subst rho.
 assert (B1:20<=N.to_nat 182725) by (clear;lia).
 assert (B2:N.to_nat 182725+6<=S (Pnx (lin3e514_deficit.upstairs 4))) by (rewrite next4;clear;lia).
 pose proof (to_call9 0 R v w0 u y (N.to_nat 182725) dst0) as Call. cbv zeta in Call. change (level 0) with 4 in Call.
 destruct (Call calls_four B1 B2 Pay Ar Ob Tl (proj1 prices4) (fun i I=>proj2 prices4 i ltac:(clear - I;lia)) Pd0)
   as (w & c & Go1 & Pd & Pr & Ph & T & Na).
 pose proof (progress_trans _ _ _ _ Run0 (progress_trans _ _ _ _ Go0 Go1)) as Run.
 assert (L:lin3e546_gate.rootLimit 4 (lin3e549_bounds.callDate 9)) by (apply lin3e550_scale.safe_early;[apply le_n|unfold lin3e549_bounds.callDate;clear;lia]).
 assert (Ro:lin3e525_relay.roomAt 0 (lin3e549_bounds.callDate 9)) by (apply lin3e548_count.early_room;unfold lin3e549_bounds.callDate;clear;lia).
 pose proof (step_call 0 (Fb1R 1) R 9 w c) as C. cbv zeta in C. change (level 0) with 4 in C.
 specialize (C L Ro (proj2 prices4 9 ltac:(clear;lia)) Pr). specialize (C ltac:(rewrite Ph;cbn;clear;lia) Pd).
 destruct C as (z & dst & Go & At & Shape & Stock & Head & Pr2 & T2 & P2).
 exists R,v,(List.tl z),dst. cbv zeta.
 split;[exact (progress_trans _ _ _ _ Run Go)|]. split.
 - exists R,z. change (level 0) with 4. split;[exact Shape|]. split;[exact Stock|].
   split;[exact (slots_call 4 9 z ltac:(clear;lia) Head)|]. split;[exact At|reflexivity].
 - split;[exact Rear|]. split;[exact Pay|].
   rewrite Ph in P2. rewrite T in T2. split;[exact P2|].
   split;[exact Pr2|]. split;[rewrite P2;reflexivity|]. split;[exact T2|exact Na].
Qed.
End C4_x5.
End lin3zl4_clock.
