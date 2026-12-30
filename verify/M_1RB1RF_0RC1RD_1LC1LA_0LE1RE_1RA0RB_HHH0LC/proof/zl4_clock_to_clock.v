(* 3 former files, each a module of its old name. *)
From Coq Require Arith Bool Lia List NArith ZArith.
From BusyCoq Require BB62 ES_v3 Individual62 TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e112_to_e216_room e12_to_e12_place e197_to_e356_size e206_to_e618_low
 e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e306_to_e534_residue
 e311_to_e525_entry e39_to_w48_pow e407_to_e490_ten e488_to_e607_rise e495_to_e498_short e52_to_e52_e2 e53_to_e231_rear
 e540_to_e559_prefix e556_to_i44_tape e573_to_e601_four e595_to_e595_mass e602_to_zl4_start e623_to_w03_size e724_to_xv5_poly
 e74_to_e96_ind e84_to_e734_frozen r_to_t_count.
Import List.ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3zl4_one.
(* From date 4 to call 0 (date 11), at every level and for any loaded token. *)
Section S4_c2.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3e549_bounds lin3r_rules lin3e221_loop lin3e223_place lin3e525_bridge lin3e476_step
 lin3e540_entry lin3e540_touch lin3e540_start lin3h15_e505_step lin3e505_step lin3e514_place lin3e512_turn lin3e526_test lin3h17_base.
Local Open Scope nat_scope.
Local Opaque upperP.
Theorem to_first_call n R v c : let k:=level n in loadedW k v ->
 freeAt n R 4 (line k 4 (refreshed 2 v) []) c ->
 exists dst,c -[tm]->+ dst /\ lin3e636_base.callState false n R 0
   (lin3e572_start.singleton (lin3e514_deficit.upstairs k) (lin3e513_gap.rest k 2 v)) dst.
Proof.
 intros k L F. assert (K:4<=k) by (unfold k,level;lia).
 destruct (@lin3h17_e595_handoff.seven_calls false k v K (lin3e550_scale.safe_early k 11 K ltac:(lia)) L) as [T _].
 destruct T as (t & Up & Six).
 destruct (lin3e525_relay.free_stepO false n R 4 _ t c (lin3e548_count.early_room n 4 ltac:(lia)) F Up)
   as (mid & Run & Next).
 destruct (lin3e636_base.run_plan (lin3h07_free.free_steps false n 11 (lin3e548_count.early_room n 10 ltac:(lia)) R)
    (regular_schedule _ _ 6 _ _ Six false 0) Next (le_n _) (le_n _)) as (dst & Move & Free).
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ Run Move) Free).
Qed.
End S4_c2.

Section S4_c3.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e52_e2 lin3e197_guard lin3e91_chain lin3e35_kap lin3e221_loop
 lin3e476_step lin3e93_sweep lin3zl4_start.
Local Open Scope Z_scope.
Definition gapN := (10*Z.of_N (lin3b1_jump.LpN (P0K 4))-4-lin3d25_window.UoN (P0K 4)-lin3s6_kd.KdC (P0K 4)).
Lemma gapN_eq : minGap 0=gapN.
Proof.
 unfold gapN. rewrite lin3s6_kd.KdC_eq,lin3m2_rcfg.KdF_eq,lin3d25_window.UoN_eq,lin3b1_jump.LpN_eq,nat_N_Z. reflexivity.
Qed.
Definition gap4 := gapN+(Z.of_N (4+3*e2_s+e2_n)%N-thrD 0).
Lemma gap4_low : gap4<=p4 (N.to_nat 119000). Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Lemma first4 : lin3e540_entry.firstHeight 4=N.to_nat 56878. Proof. vm_cast_no_check (eq_refl (N.to_nat 56878)). Qed.
Lemma jump4 : jump_at 4=N.to_nat 119642. Proof. vm_cast_no_check (eq_refl (N.to_nat 119642)). Qed.
Lemma third4 : lin3e230_fire.third 4=N.to_nat 62761. Proof. vm_cast_no_check (eq_refl (N.to_nat 62761)). Qed.
Definition q4 := N.to_nat 63084.
End S4_c3.

(* The first contact uses the ordinary short exit. Its payment
   starts the root row, and either suffix can fund the second call. *)
Section C4_w2.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch
 lin3e41_tow lin3e366_train lin3e91_chain lin3e401_scale lin3e233_train lin3e526_stop lin3e525_bridge lin3e20_zone lin3e279_rows lin3b2_rle lin3e93_sweep
 lin3e610_shift lin3e13_turn lin3r_round lin3e612_all lin3e529_join lin3e621_exit lin3e42_fast lin3e540_entry lin3e9_ret lin3e292_price
 lin3e422_light lin3t_round lin3b1_jump lin3e602_seed lin3e582_flow lin3e540_start lin3h15_e505_step lin3e505_step lin3e512_turn lin3e526_test
 lin3e595_return lin3e213_train lin3zl4_start.
Local Open Scope nat_scope.
Local Opaque p4 upperP Pnx exitRear.
Theorem contact_one4 n q f j c :
 let k:=level n in let p:=firstHeight k in let e:=jump_at k in
 p+3<=reserve_at false q -> 64<=q-2 -> far_scale e (farSize false q) ->
 (Z.of_nat f<=p4 (z3 (lin3e230_fire.third k) (p-2)))%Z ->
 measuredSeed n false q f j c ->
 exists R v dst, snd (exitRear false q e (f mod 4))=den R 0inf /\ exitBand q e v /\ c -[tm]->+ dst /\
 freeAt n R 4 (line k 4 (refreshed 2 (v+2)) []) dst.
Proof.
 intros k p e Fit Min Size Top (B & M). assert (K:4<=k) by (unfold k,level;lia).
 destruct (regular_inputs n j K B) as [Pay Stop].
 destruct M as (Money & R0 & Eq & Start).
 destruct (lin3e636_base.run_plan (lin3h07_free.free_steps false n 3 (lin3e548_count.early_room n 2 ltac:(lia)) R0)
   (regular_schedule _ _ _ _ _ Pay true 0) Start (le_n _) (le_n _)) as (s & Run & F).
 pose proof (lin3e599_cross.cross_budget _ _ _ Fit Money) as Paid.
 destruct (lin3e626_cross.cross_closed n false q 3 p f s (descriptor k) [] (requestRow k j) [] R0
   (lin3e548_count.early_room n 3 ltac:(lia)) Min Size
   (conj Paid Top)
   eq_refl Stop (lin3e373_cost.scales_jump k) Eq F) as (R & v & last & Rear & Band & Go & At).
 exists R,v,last.
 split;[exact Rear|]. split;[exact Band|]. split;[exact (evstep_progress_trans _ _ _ _ Run Go)|].
 pose proof (@lin3e559_return.clear_request false k j (descriptor k) (Z.of_nat (v+2)) K eq_refl) as Clear.
 rewrite Nat2Z.id in Clear.
 replace (Z.to_N (Z.of_nat (v+2))) with (N.of_nat (v+2)) in Clear by lia.
 rewrite <-Clear. exact At.
Qed.
End C4_w2.

Section C4_w3.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e52_e2 lin3e197_guard lin3e91_chain lin3e35_kap lin3e221_loop
 lin3e476_step lin3e93_sweep lin3zl4_start.
Local Open Scope nat_scope.
Local Opaque p4 jump_at lin3e540_entry.firstHeight lin3e230_fire.third.
Import lin3e626_kind.
Theorem first_call4c : exists R v c digit,
 suffix (nextKind (Swept false) digit) (nextSize (Swept false) q4 (N.to_nat 119642) digit)=lin3b2_rle.den R 0inf /\
 lin3e621_exit.exitBand q4 (N.to_nat 119642) v /\
 lin3e96_ind.swCfg 0 (lin3e96_ind.SwO q4 e2_s e2_n) -[tm]->+ c /\
 lin3e636_base.callState false 0 R 0
   (lin3e572_start.singleton (lin3e514_deficit.upstairs 4) (lin3e513_gap.rest 4 2 (v+2))) c.
Proof.
 destruct start4c as (gd & h & j & c & G & [W1 _] & Run & M).
 assert (G4:Z.of_nat gd=gap4) by (rewrite G,gapN_eq;reflexivity).
 cbn [fst] in W1. rewrite G4 in W1.
 pose proof gap4_low as Low.
 pose proof (contact_one4 0 q4 h j c) as C. cbv zeta in C. change (level 0) with 4 in C.
 rewrite first4,jump4,third4 in C.
 destruct C as (R & v & s & F & B & Go & At).
 - unfold reserve_at,q4. clear. cbv iota. lia.
 - unfold q4. clear. lia.
 - unfold lin3e401_scale.far_scale,lin3e605_split.farSize,q4. clear. lia.
 - refine (Z.le_trans _ _ _ W1 (Z.le_trans _ _ _ Low _)). apply lin3e216_room.compare_p4. unfold lin3e233_train.z3. clear. lia.
 - exact M.
 - destruct (to_first_call 0 R (v+2) s) as (dst & P & Init).
   + exact (lin3h17_base.loaded_at 4 (q4+N.to_nat 119642) (v+2)
       ltac:(rewrite third4;unfold q4;clear;lia) ltac:(destruct B as [L _];clear - L;lia)).
   + exact At.
   + exists R,v,dst,(h mod 4). rewrite lin3e626_kind.swept_transition in F.
     split;[exact F|]. split;[exact B|]. split;[|exact Init].
       exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Go P)).
Qed.
End C4_w3.
End lin3zl4_one.

Module lin3zl4_two.
Section S4_k9.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e52_e2 lin3e91_chain lin3e20_zone lin3e221_loop lin3e93_sweep
 lin3zl4_start lin3zl4_one lin3e223_place.
Local Open Scope nat_scope.
(* The saved root payment opens the new row by the same estimate
   as an interior payment. *)
Lemma armed k d v :
 4<=k -> lin3e546_gate.rootLimit k (2*d+3) ->
 lin3e614_save.largeToken (upperP k) (N.of_nat v) ->
 lin3e614_save.largeEntry (lin3e514_deficit.upstairs k) (lin3e513_gap.rest k d v).
Proof.
 intros K H Paid. destruct (@lin3h18_call.root_prices false k d K H) as (A & B & Route).
 destruct (lin3e614_save.large_saved _ _ _ _ _ _ (lin3e42_fast.regA_PL k 1 ltac:(lia)) A B Route Paid)
   as (_ & _ & Entry).
 unfold lin3h17_e513_gap.rest,lin3h16_e513_gap.saved. rewrite lin3e513_gap.lock_value.
 replace (N.of_nat v-2)%N with (N.of_nat (v-2)) in Entry by lia. exact Entry.
Qed.
Lemma up4 : lin3e514_deficit.upstairs 4=N.to_nat 62760.
Proof. apply Nat.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma next4 : S (Pnx (lin3e514_deficit.upstairs 4))=N.to_nat 251049.
Proof. rewrite up4. unfold Pnx. lia. Qed.
Lemma entry4 v : lin3e621_exit.exitBand q4 (N.to_nat 119642) v ->
 lin3e614_save.largeEntry (lin3e514_deficit.upstairs 4) (lin3e513_gap.rest 4 2 (v+2)).
Proof.
 intro Band. apply (armed 4 2 _ (le_n _) (lin3e550_scale.safe_early 4 7 (le_n _) ltac:(lia))).
 refine (lin3zh0_arrive.exit_credit _ _ _ _ _ _ Band).
 - change (lin3e514_deficit.upstairs 4+lin3e514_deficit.upstairs 4+7<=q4+N.to_nat 119642).
   rewrite up4. unfold q4. lia.
 - change (q4+N.to_nat 119642+5<=Pnx (lin3e514_deficit.upstairs 4)). rewrite up4. unfold q4,Pnx. lia.
Qed.
Import lin3e626_kind.
Lemma stable4 digit : lin3e628_ratio.stableSize (nextKind (Swept false) digit)
 (nextSize (Swept false) q4 (N.to_nat 119642) digit) (S (Pnx (lin3e514_deficit.upstairs 4))).
Proof.
 rewrite next4. unfold nextKind,nextSize,lin3e628_ratio.stableSize,q4.
 cbn [lin3e476_step.far_plain lin3e605_split.farSize].
 destruct (Nat.eqb digit 1); cbn [lin3e628_ratio.slack];(split;[exact I|lia]).
Qed.
End S4_k9.
End lin3zl4_two.

Module lin3zl4_clock.
(* The two digits affect the result by only three cells in total. *)
Section C4_x5.
Import Individual62 ES_v3 List Arith NArith ZArith Lia ListNotations lin3r_rules lin3e52_e2 lin3e91_chain lin3e20_zone lin3e221_loop lin3e41_tow lin3e93_sweep
 lin3zl4_start lin3zl4_one lin3zl4_two.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Import lin3e223_place lin3e786_clock lin3e437_six.
Import lin3e626_kind.
Definition rear4 R := exists kind N, (forall o,kind<>Swept o) /\
 suffix kind N=lin3b2_rle.den R 0inf /\ (433775<=Z.of_nat N<=433778)%Z.
Theorem join49_4c :
 lin3e548_cut.firstOver 4 49 ->
 lin3e674_clock.walkingVisits (upperP 4) (lin3e540_touch.atDate 4) 49 (lin3e669_entry.onRoot 0) ->
 exists R w dst,
 let P:=lin3e514_deficit.upstairs 4 in
 lin3e96_ind.swCfg 0 (lin3e96_ind.SwO q4 e2_s e2_n) -[tm]->+ dst /\
 arrived 0 49 (runsZ P w R) dst /\ rear4 R /\
 lin3i13_top.holdAt P w.
Proof.
 intros F Walk.
 destruct first_call4c as (R & v & c & digit & Rear & Band & Run & Init).
 pose proof (entry4 v Band) as Entry.
 pose proof (proj2 (end_visits false 0 49 (le_n _) (proj1 F) Walk 9
   (proj2 (lin3e668_law.final_bounds 4 49 (le_n _) F)))) as Clock.
 pose proof (lin3i36_visit.flat_of_walking _ _ _ _ 10 (le_n _) Clock) as Flat.
 set (u:=lin3e513_gap.rest 4 2 (v+2)).
 destruct (lin3zh2_arm.ten_calls 0 R u c _ _ (endClock false 0 9 49) (fun _=>True)
   Init Entry (stable4 digit) Rear (fun _ _ _ H=>H) Flat (fun _ _ _ _ _ _ _=>I))
   as (rho & Rt & dst & w & _ & Suf & Go & At & Held).
 exists Rt,w,dst. cbv zeta.
 split;[exact (progress_trans _ _ _ _ Run Go)|]. split;[exact At|]. split;[|exact Held].
 clear - Suf.
 destruct (lin3f49_tail.tail_any false q4 digit rho (N.to_nat 119642) (S (Pnx (lin3e514_deficit.upstairs 4)))
   ltac:(clear;unfold q4;lia)) as (Width & Kd).
 set (s:=nextKind (Swept false) digit) in *.
 set (p:=nextSize (Swept false) q4 (N.to_nat 119642) digit) in *.
 exists (nextKind s rho),(nextSize s p (S (Pnx (lin3e514_deficit.upstairs 4))) rho).
 split;[intros o;destruct Kd as [H|[H|H]];rewrite H;discriminate|].
 split;[exact Suf|]. unfold q4 in Width. clear - Width.
 rewrite next4 in Width |- *. revert Width.
 generalize (nextSize s p (N.to_nat 251049) rho). clear. intros. lia.
Qed.
End C4_x5.
End lin3zl4_clock.
