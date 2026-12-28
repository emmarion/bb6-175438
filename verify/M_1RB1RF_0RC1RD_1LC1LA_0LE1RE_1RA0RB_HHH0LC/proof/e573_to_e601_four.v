(* 65 former files, each a module of its old name. *)
From L3 Require lin3ex6_far lin3w11_mass.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e110_to_e766_turn e12_to_e12_place e137_to_e293_walk e15_to_e17_bval e197_to_e356_size
 e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e252_to_e620_drop e270_to_e615_leaf e27_to_e38_up
 e305_to_e311_small e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor
 e39_to_w48_pow e415_to_e415_join e445_to_i49_final e478_to_e478_gen e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route e495_to_e498_short
 e508_to_e510_size e516_to_e581_gate e522_to_e596_marker e540_to_e559_prefix e556_to_i44_tape e575_fit_to_words e595_to_e595_mass e724_to_xv5_poly
 e83_to_e105_model e89_to_e493_accept e9_to_e16_pi ex6_to_ex6_row ex6_to_ex6_wave h17_to_x17_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3h52_entry.
Import Znumtheory Zpow_facts lin3e41_tow lin3e34_tr lin3e570_row lin3e570_lift lin3e569_track lin3e551_read lin3e552_start lin3e558_quiet lin3e544_head.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma half_odd m : ((2*m+1)/2=m)%nat.
Proof. symmetry. apply (Nat.div_unique _ 2 m 1);lia. Qed.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Rect.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variables U K : nat.
Hypothesis R : lin3x17_row.rowRect e W x U K.
Local Notation P := (dP e).
Local Notation r := (x 0%nat).
Local Notation Rl := (rowList e r).
Lemma rect_lam : 2<=dlam e.
Proof. destruct R as (_ & _ & _ & Hl & _). lia. Qed.
Theorem rect_slots h m G t : h=(2*m+1)%nat -> (h<=U)%nat -> (m<=K)%nat -> B0of P (dM e)<=Z.of_N G ->
 emptySlots e r h G (lvOf P (Rl h,G,None,None)::t) t.
Proof.
 intros E HU HK B.
 assert (Hm:(h/2=m)%nat) by (subst h;apply half_odd).
 assert (Len:length (Rl h)=m) by (rewrite lin3ex6u_c_h50_bridge.list_length;exact Hm).
 split;[|split;[rewrite visible_row,Len,Hm;reflexivity|reflexivity]].
 split;[split|].
 - exists (Rl h),G,(@None N),(@None N),t. split;[reflexivity|].
   split;[exact (proj1 (budget_solid e (rowIn e r h) (Rl h) (proj1 (lin3ex6u_c_h50_bridge.rect_fund e W x U K R h HU ltac:(lia)))))|].
   split;[rewrite Len;unfold rowList;rewrite Hm;reflexivity|].
   rewrite Len. cbn [spare]. lia.
 - unfold exactCount. rewrite visible_row,Len. cbn [spare]. lia.
 - unfold stocked,pocket. rewrite visible_row. exact B.
Qed.
End Rect.
End lin3h52_entry.

Module lin3ex6u_c_h22_values.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3e41_tow lin3e503_direct lin3e238_range lin3e40_l3 lin3e41_fin lin3e39_inst
 lin3e514_deficit lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Local Open Scope Z_scope.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Opaque lam3 kap3K.
Lemma value_band_at ka U v c : (5<=ka)%nat -> rootLimit ka (4*U+24) ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) ->
 wt 0<=c<=wt U -> lo3K ka<=v<=M3K ka.
Proof.
 intros K H E [C0 C4]. assert (K6:(4<=ka)%nat) by lia.
 pose proof (lin3h20_adm.amount_band ka K (prior_limit ka 24 (4*U+24) K6 ltac:(lia) H)) as [Lo _].
 pose proof (lin3h20_adm.amount_mass ka K (prior_limit ka 11 (4*U+24) K6 ltac:(lia) H)) as MA.
 rewrite core_mass in MA by exact K6.
 pose proof (third_range ka _ ltac:(lia) (lin3h20_admt.core_tiny_at ka U ltac:(lia) H)) as [[_ Hi] _].
 pose proof (third_range ka _ ltac:(lia) (lin3h20_admt.core_tiny ka ltac:(lia) (prior_limit ka 24 (4*U+24) K6 ltac:(lia) H))) as [_ P0].
 rewrite <-(lin3h20_adm.amount_exact ka K (prior_limit ka 11 (4*U+24) K6 ltac:(lia) H)),MA in P0.
 pose proof (triple_factor ka (lin3h20_admt.core0 ka U) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 pose proof lam3_ge as G. pose proof (wt_pos 0) as W0.
 revert E MA T P0. generalize (vL lam2 (kap2K ka) (due ka 0)). generalize (factor (upperP ka) lam2).
 intros f m E MA T P0.
 assert (Y:0<=f*m).
 { replace (f*(wt 0*m)) with (wt 0*(f*m)) in P0 by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) P0). }
 replace (f*(c*m)) with (c*(f*m)) in E by ring. replace (f*(wt 0*m)) with (wt 0*(f*m)) in MA by ring.
 replace (f*(wt U*m)) with (wt U*(f*m)) in T by ring.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y C0) as A0. pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y C4) as A4.
 rewrite <-E in A0,A4. rewrite <-MA in A0. rewrite <-T in A4. unfold vL in A0,A4.
 split.
 - apply (Z.le_trans _ _ _ Lo). apply (Z.mul_le_mono_pos_l _ _ (lam3-1));lia.
 - apply (fun X=>Z.le_trans _ _ _ X Hi). apply (Z.mul_le_mono_pos_l _ _ (lam3-1));lia.
Qed.
Theorem value_tests ka v c : (5<=ka)%nat -> rootLimit ka 40 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) ->
 wt 0<=c<=wt 4 -> lin3x17_row.occurs c ->
 lo3K ka<=v<=M3K ka /\ lin3e15_ucls.LandG (lin3e15_inst.ucz3 lin3k_phi.pA) (upstairs ka) (Z.to_N v) /\
 merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v.
Proof.
 intros K H Hd E C Q.
 pose proof (value_band_at ka 4 v c ltac:(lia) H E C) as Band.
 destruct (lin3x17_row.value_any ka v c ltac:(lia) E Q Band) as [Land Merge].
 split;[exact Band|]. split;[exact Land|exact Merge].
Qed.
Lemma amount_value ka u : (5<=ka)%nat -> rootLimit ka (4*S (S u)+3) ->
 vL lam3 (kap3K ka) (amountAt ka u)=factor (upperP ka) lam2*(wt u*vL lam2 (kap2K ka) (due ka 0)).
Proof. intros K L. rewrite (@lin3h20_adm.call_mass LINE_ ka u ltac:(lia) (prior_limit ka (4*S (S u)+2) (4*S (S u)+3) ltac:(lia) ltac:(lia) L)),core_mass by lia. reflexivity. Qed.
Lemma mixed_value ka u : (5<=ka)%nat -> rootLimit ka (4*S (S (S u))+3) ->
 vL lam3 (kap3K ka) (4*amountAt ka (S u)-3*amountAt ka u)=
 factor (upperP ka) lam2*((4*wt (S u)-3*wt u)*vL lam2 (kap2K ka) (due ka 0)).
Proof.
 intros K L. pose proof (amount_value ka (S u) K L) as A.
 pose proof (amount_value ka u K (prior_limit ka (4*S (S u)+3) (4*S (S (S u))+3) ltac:(lia) ltac:(lia) L)) as B.
 unfold vL in *. lia.
Qed.
End Line.
End lin3ex6u_c_h22_values.

Module lin3i27_rect.
Import Znumtheory Zpow_facts lin3e41_tow lin3e302_pure lin3e15_ucls lin3h32_line lin3e267_class lin3h51_adm.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Opaque lin3e39_inst.lamT.
Section Chain.
Variables (ka i0:nat) (cl:lin3e15_ucls.ucl) (h0 kc0 jc0 kk0:nat) (fa fb fw:nat->nat).
Variables (W0:Z) (x0:nat->Z).
Definition rowT (j:nat) : lin3e41_tow.ldat :=
 match j with 0%nat => descriptor ka i0 cl h0 kc0 jc0 kk0 | S j' => towerD ka (S (i0+j')) (fa j') (fb j') (fw j') end.
Fixpoint WT (j:nat) : Z :=
 match j with 0%nat => W0
 | S j' => factor (dP (rowT j')) (dlam (rowT j'))*(cfL (dlam (rowT j')) 4 1*WT j') end.
Fixpoint XT (j:nat) : nat->Z :=
 match j with 0%nat => x0 | S j' => childClock (rowT j') (XT j' 0%nat) end.
Lemma row_shape j : exists c h a b w, rowT j=descriptor ka (i0+j) c h a b w.
Proof.
 destruct j as [|j].
 - rewrite Nat.add_0_r. exists cl,h0,kc0,jc0,kk0. reflexivity.
 - rewrite Nat.add_succ_r. unfold rowT,towerD. do 5 eexists. reflexivity.
Qed.
End Chain.
Lemma row_lam ka cl h0 kc0 jc0 kk0 fa fb fw j :
 lin3e41_tow.dlam (rowT ka 2 cl h0 kc0 jc0 kk0 fa fb fw j)=lin3e39_inst.lamT (S (S (S j))).
Proof. destruct j;reflexivity. Qed.
End lin3i27_rect.

Module lin3i31_tower.
Import Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3e41_tow lin3h22_values lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3e38_lvl lin3h36_four lin3i25_sizes lin3i27_grow lin3i27_rect.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Definition dscG (ka i:nat) : ldat := match i with 0%nat => e4 ka 0 | S j => rowG ka j end.
Lemma rowP_PL ka a J : rowP (PL ka a) J=PL ka (J+a).
Proof. induction J as [|J IH];[reflexivity|]. cbn [rowP]. rewrite IH. reflexivity. Qed.
Lemma row_size ka j : dP (rowG ka j)=PL ka (S (S (S (S j)))).
Proof. destruct j;reflexivity. Qed.
Local Opaque lin3h22_values.amountAt.
Section Rows.
Variables (n kc jc kk:nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) kc jc kk).
Local Notation x3 := (childClock (d3K (level n) 17 17 0) (am (level n) 0)).
Local Notation x4 := (childClock (e4 (level n) 0) (x3 0%nat)).
Lemma clock_eq j :
 XT (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) x4 j
 =childClock (lowD d2 (dscG ka) (S j)) (lowR n d2 (dscG ka) (S j)).
Proof.
 induction j as [|j IH].
 - reflexivity.
 - cbn [XT]. rewrite IH. reflexivity.
Qed.
End Rows.
End lin3i31_tower.

Module lin3ex6_next.
Import Zpow_facts lin3e35_kap lin3e41_tow lin3h30_ladder lin3e302_pure lin3h32_line lin3e581_range Znumtheory lin3e40_x lin3e38_lvl lin3e39_inst
 lin3e267_class lin3ex6_wave.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Notation factor := lin3e302_pure.factor.
Local Opaque lamT.
Lemma widths_wide ka i : (6<=ka)%nat -> (i<=200+ka)%nat -> (2*S (childH ka i)<=PbK ka)%nat /\ (childH ka i<=PL ka 2)%nat.
Proof. intros K I. exact (proj2 (widths_all ka i K I)). Qed.
Lemma tower_wide ka i a b w : (6<=ka)%nat -> (3<=i<=200+ka)%nat -> LvD (lin3h51_adm.towerD ka i a b w).
Proof.
 intros K I. destruct (widths_wide ka i K ltac:(lia)) as (W1 & W2). unfold childH in W1,W2.
 apply lin3e267_class.valid_descriptor;[lia|lia|lia|exact (lin3e40_x.clsX_D _ (or_introl eq_refl))|].
 exact (lin3e270_complete.higher_windows ka i ltac:(lia) ltac:(lia)).
Qed.
Lemma carried_chain ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 : (4<=ka)%nat -> carried ka i0 W0 ->
 forall j, carried ka (i0+j) (lin3i27_rect.WT ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 j).
Proof.
 intros K B. induction j as [|j IH].
 - rewrite Nat.add_0_r. exact B.
 - rewrite Nat.add_succ_r. cbn [lin3i27_rect.WT].
   destruct (lin3i27_rect.row_shape ka i0 cl h0 kc0 jc0 kk0 fa fb fw j) as (c & h & a & b & w & E). rewrite E.
   exact (carried_up ka (i0+j) _ 4 1 K IH ltac:(lia) ltac:(lia)).
Qed.
Lemma carried_first ka w : (4<=ka)%nat -> carried ka 2 (factor (dP (lin3h36_four.e4 ka w)) (lamT 2)*(cfL (lamT 2) 4 1*lin3h36_four.W4 ka (lin3h30_ladder.coefAt 4 1))).
Proof. intro K. exact (carried_four ka _ 4 1 K (lin3x34_cap.deep_unit 4 1 ltac:(lia) ltac:(lia)) ltac:(lia) ltac:(lia)). Qed.
End lin3ex6_next.

Module lin3i34_line.
Import lin3e83_law Znumtheory Zpow_facts lin3e221_loop lin3h05_origin lin3e137_cnt lin3h17_e546_gate lin3i31_line.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Lemma root_wide ka Q : (9<=ka)%nat -> (Q<=848*4^(ka-6))%nat -> RL ka Q.
Proof.
 intros K H. apply root_safe;[lia|].
 pose proof (pk_closed ka ltac:(lia)) as P. rewrite (pow_split ka ltac:(lia)) in P.
 pose proof (lin3ex6_far.far_six ka ltac:(lia)) as T.
 apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_mul in H.
 revert P T H. generalize (Z.of_nat (4^(ka-6))),(lin3e83_law.pK ka). intros t p P T H. lia.
Qed.
Lemma room_wide n Q : (5<=n)%nat -> (Q<=848*4^(n-2)+16)%nat -> lin3h05_origin.roomAtO true n Q.
Proof.
 intros K H.
 assert (EL:level n=(n+4)%nat) by (unfold level;lia).
 pose proof (pk_closed (level n) ltac:(lia)) as P. rewrite (pow_split (level n) ltac:(lia)) in P.
 replace (level n-6)%nat with (n-2)%nat in P by lia.
 pose proof (lin3ex6_far.far_two n ltac:(lia)) as T.
 apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_add,Nat2Z.inj_mul in H.
 pose proof (lin3e137_cnt.kL_closed (S n)) as KL.
 replace (4^Z.of_nat (S n+2)) with (1024*Z.of_nat (4^(n-2))) in KL.
 2:{ rewrite Nat2Z.inj_pow. change (Z.of_nat 4) with 4.
     replace (Z.of_nat (S n+2)) with (5+Z.of_nat (n-2)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
 apply lin3h18_room.exact_roomO.
 - lia.
 - revert P T H. generalize (Z.of_nat (4^(n-2))),(lin3e83_law.pK (level n)). intros t p P T H. lia.
 - apply Nat2Z.inj_le. rewrite Nat2Z.inj_add,Nat2Z.inj_mul.
   assert (C:4<=(if Nat.even (S n) then 4 else 5)<=5) by (destruct (Nat.even (S n));lia).
   revert KL C T H. generalize (if Nat.even (S n) then 4 else 5),(Z.of_nat (4^(n-2))),(Z.of_nat (lin3e137_cnt.kL (S n))).
   intros c t k KL C T H. lia.
Qed.
End lin3i34_line.

Module lin3i34_ten.
Import Znumtheory Zpow_facts lin3e41_tow lin3e20_zone lin3e223_place lin3e38_lvl lin3e42_fast lin3i31_tower lin3i25_sizes.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma t_big ka : (9<=ka)%nat -> (64<=4^(ka-6))%nat.
Proof.
 intro K. replace (ka-6)%nat with (3+(ka-9))%nat by lia. rewrite Nat.pow_add_r.
 pose proof (Nat.pow_nonzero 4 (ka-9) ltac:(lia)). change (4^3)%nat with 64%nat. lia.
Qed.
Lemma regA_row ka J : (3<=ka)%nat -> lin3e42_fast.RegA (rowP (Pnx (lin3e223_place.upperP ka)) J).
Proof.
 intro K. change (Pnx (lin3e223_place.upperP ka)) with (lin3e38_lvl.PL ka 2). rewrite rowP_PL.
 exact (lin3e42_fast.regA_PL ka _ K).
Qed.
Lemma dsc_size ka j : dP (dscG ka j)=rowP (Pnx (lin3e223_place.upperP ka)) (S j).
Proof.
 change (Pnx (lin3e223_place.upperP ka)) with (lin3e38_lvl.PL ka 2). rewrite rowP_PL.
 destruct j as [|j];[reflexivity|]. cbn [dscG]. rewrite row_size. f_equal. lia.
Qed.
Lemma dsc_chain ka i : (9<=ka)%nat -> (i<=195+ka)%nat -> lin3e41_tow.ChD (dscG ka i) (dscG ka (S i)).
Proof.
 intros K Hi. destruct i as [|i].
 - exact (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) 0 0 0 0 ltac:(lia)).
 - cbn [dscG].
   destruct (lin3i27_rect.row_shape ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) i) as (c & h & a & b & w & E).
   rewrite E.
   destruct (lin3ex6_next.widths_wide ka (S (2+i)) ltac:(lia) ltac:(lia)) as (Wa & _). unfold lin3e581_range.childH in Wa.
   exact (lin3e267_class.next_descriptor ka (2+i) c h a b w lin3e39_ncfz.ucb3 (lin3e270_range.span ka (S (2+i))) 0 0 0 ltac:(lia) ltac:(lia)).
Qed.
End lin3i34_ten.

Module lin3i36_line.
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3h05_origin lin3e20_zone lin3e34_tr lin3h15_e505_step lin3h16_e512_turn lin3h17_e512_turn
 lin3h18_touch lin3h18_cycle lin3h20_cycle.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Notation freeAtT := lin3h07_young.freeAtT.
Section Line.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Definition callV (FbN:N) : lin3e636_ports.visitState :=
 fun R u z c => freeAtT n FbN R (2*(2*u+4)+3) (rowAt ka (2*u+4) z) c /\ @rowReady true ka (2*u+4) (rfd (2*u+4-2)).
Definition callG (u:nat) : Z := callAmount ka (2*u+4) (rfd (2*u+4-2)).
Lemma call_flexible (FbN:N) : lin3e666_tail.flexible (Pnx up) (callV FbN).
Proof.
 intros R j z c T w [H Y] E. split;[|exact Y].
 unfold rowAt,lin3h15_e505_step.line in *. rewrite (@lin3h16_e512_turn.last_shape true) in *.
 cbn [lin3h15_e505_step.frame] in *.
 unfold lin3h07_young.freeAtT,lin3h05_origin.freeAtO,lin3e20_zone.denZ in *. cbv zeta in *.
 cbn [lin3e20_zone.runsZ lv lin3e34_tr.lvOf] in *. rewrite <-E. exact H.
Qed.
End Line.
End lin3i36_line.

Module lin3e579_tower.
Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e579_class lin3e579_age lin3e267_class lin3e267_law lin3e35_kap
 lin3e579_speed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma generated_class k i cl h a b w :
 3<=k -> 2*S h<=PbK k -> compatible (descriptor k i cl h a b w).
Proof.
 intros K H.
 unfold compatible,capital,vL. cbv beta iota zeta delta [descriptor dlam dkap dh dc residue].
 split;[exact (scale_even _)|].
 split;[apply Z.mod_pos_bound,mZ_pos|].
 rewrite Z.add_comm. exact (res_modc _ _ _ _ (mZ_pos _) (res_tower k h (S i) K H)).
Qed.
Theorem generated_alignment k i cl h a b w r u :
 let d:=descriptor k i cl h a b w in
 3<=k -> 2*S h<=PbK k -> LvD d ->
 S h<=speed (S i)*(u-u/2) -> alignedScan d r u.
Proof.
 intros d K H D A. apply (proj2 (youngest d r u D (generated_class k i cl h a b w K H))).
 exact (scale_age (S i) (u-u/2) h (capital d r) A).
Qed.
End lin3e579_tower.

Module lin3e645_wide.
Import Individual62 lin3e270_range lin3e35_kap lin3e38_lvl lin3e40_w3 lin3e581_range lin3e584_row.
Lemma all_width k z :
 4<=k -> z<=k -> let j:=childH k (rowIndex z) in 2*S j<=PbK k /\ j<=PL k 2.
Proof.
 intros K Z0 j. pose proof (P3_ka k ltac:(lia)).
 unfold j,childH,span,rowIndex,PbK,P0K,lK. pose proof (LpN_lin (k-1)). lia.
Qed.
End lin3e645_wide.

Module lin3e658_general.
Import Individual62 lin3e267_law lin3e38_lvl lin3e39_inst lin3e584_row lin3e9_unit lin3e581_range lin3e15_cross lin3e27_geo lin3e645_wide lin3e267_class
 lin3e267_small lin3e270_complete lin3e270_range lin3e40_x lin3e40_w4 lin3e41_fin lin3e316_wide lin3e318_three lin3e318_ratio lin3e305_room lin3e42_fast
 lin3e38_sz.
Local Opaque lamT PL AP WokG.
Lemma quick_scale i : (16<=lamT (S i))%Z.
Proof.
 rewrite lamT_S. unfold lamNext. rewrite Z.pow_2_r. pose proof (lamT_ge i).
 set (q:=(lamT i*muL (lamT i))%Z).
 assert (T:(10<=q)%Z) by (unfold q,muL;nia). nia.
Qed.
Lemma broad_profile k z :
 4<=k -> z<=k -> rapid (profile k z) /\ wide (profile k z).
Proof.
 intros K Z0. set (i:=rowIndex z). set (P:=PL k (S (S i))).
 assert (R:RegSz P) by exact (proj1 (regA_PL k _ ltac:(lia))).
 split.
 - exact (conj (quick_scale i) (conj (kap_all k (S i) ltac:(lia)) (toll_ratio P R))).
 - split;[exact R|]. split;[reflexivity|]. split;[destruct z;cbn;lia|].
   change (WokG (AP P) (rowClass z) P (span k i) (residue k (span k i) i)=true).
   destruct (all_width k z K Z0) as [U V]. unfold childH in U,V. fold i in U,V. unfold P.
   rewrite (small_landing k (span k i) i (rowClass z) ltac:(lia) ltac:(lia) ltac:(lia)).
   unfold i. destruct z as [|z].
   + change (WokG (target k 2) ucf3A (PL k 4) (span k 2) 3=true).
     replace (span k 2) with (k+11) by (unfold span;lia). exact (proj1 (windows5 k ltac:(lia))).
   + exact (proj1 (higher_windows k (rowIndex (S z)) ltac:(lia) ltac:(unfold rowIndex;lia))).
Qed.
End lin3e658_general.

Module lin3e695_line.
Import Individual62 lin3e9_unit lin3e9_inv lin3e41_tow lin3e316_wide lin3e269_low lin3e270_range lin3e267_law lin3e695_drop lin3e39_ncfz lin3e40_x
 lin3e437_six lin3e38_lvl lin3e39_inst lin3e40_w3 lin3e40_w4 lin3e41_fin lin3e581_range lin3e584_row lin3e645_wide lin3e658_general.
Local Opaque mZ PL AP target.
Lemma profiles_lined k z : 4<=k -> z<=k -> linedUp (profile k z).
Proof.
 intros K Z0. split;[exact (proj2 (broad_profile k z K Z0))|].
 split;[change (1<=span k (rowIndex z));unfold span;lia|].
 destruct (all_width k z K Z0) as [U V]. unfold childH in U,V.
 destruct (small_residue k (span k (rowIndex z)) (rowIndex z) ltac:(lia) ltac:(lia) ltac:(lia)) as [q E].
 exists (target k (rowIndex z)),q. exact (conj (in_range k (rowIndex z) ltac:(lia)) E).
Qed.
Lemma from_params d P h c T q :
 wide d -> 1<=h -> dP d=P -> dh d=h -> dc d=c ->
 room P h T -> (AP P-(c-3)=T+q*mZ h)%Z -> linedUp d.
Proof.
 intros W L B H C R E. unfold linedUp. cbv zeta.
 split;[exact W|]. rewrite H,C,B. exact (conj L (ex_intro _ T (ex_intro _ q (conj R E)))).
Qed.
Lemma room_at k h i :
 3<=k -> span k i=h -> room (PL k (S (S i))) h (target k i).
Proof. intros K <-. apply in_range;lia. Qed.
Lemma third_lined k : 4<=k -> linedUp (d4K k 0 0 0).
Proof.
 intro K.
 destruct (small_residue k (k+9) 1 ltac:(lia) (Hj9 k ltac:(lia)) ltac:(pose proof (P3_ka k ltac:(lia));lia)) as [q E].
 refine (from_params _ (PL k 3) (k+9) _ _ _ _ ltac:(lia) _ _ _ (room_at k (k+9) 1 ltac:(lia) ltac:(unfold span;lia)) E).
 - split;[exact (regPL k 3 ltac:(lia))|]. split;[reflexivity|].
   exact (conj (proj2 (clsX_D ucb3 (or_introl eq_refl))) (wokG4_K k ltac:(lia))).
 - reflexivity.
 - reflexivity.
 - exact (c4h_eq k).
Qed.
Lemma second_lined k : 4<=k -> linedUp (secondD k).
Proof.
 intro K. split;[exact (wide_middle k _ _ _ ltac:(lia))|].
 split;[change (1<=k+7);lia|].
 destruct (width_div (k+7) (PL k 2) ltac:(pose proof (P3_ka k ltac:(lia));lia)) as [a A].
 exists (target k 0),(2*a+c3z k/mZ (k+7))%Z. split;[exact (room_at k (k+7) 0 ltac:(lia) ltac:(unfold span;lia))|].
 change (AP (PL k 2)-(c3z k mod mZ (k+7)-3)=target k 0+(2*a+c3z k/mZ (k+7))*mZ (k+7))%Z.
 pose proof (land3_c3z k ltac:(lia)) as G.
 change (AP (PL k 2)-(c3z k-3)=2*mZ (PL k 2)+target k 0)%Z in G.
 rewrite A in G. pose proof (Z.div_mod (c3z k) (mZ (k+7)) ltac:(pose proof (mZ_pos (k+7));lia)).
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc,(Z.mul_comm (_ / _)). lia.
Qed.
End lin3e695_line.

Module lin3i37_inst.
Import Znumtheory Zpow_facts lin3e41_fin lin3h17_e512_turn lin3h18_touch.
Local Open Scope nat_scope.
Local Notation linedUp := lin3e695_drop.linedUp.
Lemma amt_callG ka D : @lin3h52_chain.amtD true ka D=callAmount ka D (@lin3h17_e512_turn.refund true ka (D-2)).
Proof. unfold lin3h52_chain.amtD,callAmount. reflexivity. Qed.
Lemma lined_d3 ka a b c : 7<=ka -> linedUp (lin3e41_fin.d3K ka a b c).
Proof.
 intro K. destruct (lin3e695_line.second_lined ka ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K)))) as (_ & H1 & T & q & Rm & E).
 exact (lin3e695_line.from_params _ _ _ _ T q (lin3e316_wide.wide_middle ka a b c ltac:(lia)) H1 eq_refl eq_refl eq_refl Rm E).
Qed.
End lin3i37_inst.

Module lin3f34_rows.
(* A paid or unvisited row keeps its original fields. *)
Import Individual62 lin3e41_tow lin3e227_upper lin3e257_budget lin3e570_row lin3e766_roll lin3e767_walk lin3f27_link.
Definition normalOK d r u m := m<=u \/ (tollL (dP d)<=rowPrice d r u)%Z.
Lemma returned_runs d r u m v T :
 normalOK d r u m -> returnedRuns d r u m v T=rowRuns d r u m v T.
Proof.
 intro H. unfold returnedRuns,rowRuns. cbv zeta.
 destruct (andb (u <? m) (rowPrice d r u <? tollL (dP d))%Z) eqn:E;[|reflexivity].
 apply andb_prop in E. destruct E as [A B]. apply Nat.ltb_lt in A. apply Z.ltb_lt in B.
 unfold normalOK in H. lia.
Qed.
Definition paidFields P x g : fields :=
 match spentSlot P x g with
 | (G::_,a,b) => (0,G,a,b)
 | ([],a,b) => (0,0%N,a,b)
 end.
End lin3f34_rows.

Module lin3f58_third.
Import lin3e570_row lin3e566_law lin3e41_fin lin3e653_start lin3e597_fund.
Local Opaque rowFund.
Lemma third_funded k i :
 6<=k -> i<horizonY k -> rowFund (d4K k 0 0 0) (thirdValue k 0) i.
Proof.
 intros K I. pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 pose proof (proj1 (proj2 Y)).
 exact (proj2 (fund_regular k _ _ i ltac:(lia) X Y ltac:(lia)) I).
Qed.
End lin3f58_third.

Module lin3f63_eight.
Import lin3e38_lvl lin3e20_zone lin3f27_fold.
Lemma lift_PL k n : forall i,liftP n (PL k i)=PL k (n+i).
Proof.
 induction n as [|a IH];intro i;[reflexivity|]. cbn [liftP]. change (Pnx (PL k i)) with (PL k (S i)).
 rewrite IH. f_equal. lia.
Qed.
End lin3f63_eight.

Module lin3v17_line.
Import lin3e41_tow lin3e20_zone lin3e223_place.
Local Notation profile := lin3e584_row.profile.
Lemma lift_top k z j : k=z+7 -> j=3+z ->
 lin3f27_fold.liftP j (Pnx (lin3e223_place.upperP k))=dP (profile k (S z)).
Proof.
 intros K J. change (Pnx (lin3e223_place.upperP k)) with (lin3e38_lvl.PL k 2).
 rewrite lin3f63_eight.lift_PL,lin3e684_depth.price_at. f_equal. lia.
Qed.
End lin3v17_line.

Module lin3e588_cost.
Import lin3e572_depth lin3e584_row lin3e584_plan lin3e586_orbit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition rowAt k z h := rowDataOf (profile k z) (amount k z) h (altitude k z).
Definition linked k z := represents (accountAt k z) (rowAt k z 0).
End lin3e588_cost.

Module lin3e573_scan.
Import lin3e41_tow lin3e34_tr lin3e530_ledger lin3e570_row lin3e15_ucls lin3e503_direct lin3e573_order.
Definition individualTests d r u :=
 (forall j,j<=u/2 -> LandG (dcl d) (dP d) (Z.to_N (valueAt d r u j))) /\
 merge_test (dP d) (dD0 d) (rowPrice d r u).
Lemma row_markers d r u :
 LvD d ->
 newL (dP d) (rowIn d r u) (rowList d r u)=
  map (valueAt d r u) (seq 0 (S (u/2))).
Proof.
 intro D. unfold rowIn,rowList. rewrite rewrite_ledger by
   (exact (proj1 (proj2 D)) || (pose proof (Nat.Div0.mul_div_le u 2);lia)).
 unfold ledger,tagged. replace (S u-1) with u by lia. reflexivity.
Qed.
End lin3e573_scan.

Module lin3e597_bound.
Import lin3e27_geo lin3e523_paid lin3e530_ledger lin3e39_inst lin3e550_gain lin3e550_first lin3e40_l3 lin3e554_source lin3e554_guard lin3e555_age
 lin3e565_seed lin3e565_tail lin3e40_w4 lin3e566_law lin3e252_range lin3e236_deposit lin3e567_age lin3e597_order lin3e597_cut lin3e597_mass
 lin3e596_price lin3e576_gain.
Local Open Scope Z_scope.
Local Opaque lam3 upperValue ageValue lamT kapT.
Lemma cheap_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (j<=h)%nat -> (h+j<thirdLength x)%nat ->
 thirdMarker k h j<=thirdValue k (h+j).
Proof.
 intros K X J H.
 assert (M:3<=lamT 2) by (vm_compute;discriminate).
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (proj2 (band_regular k x K X))
   (unused_gain _ h j M J)) as E.
 rewrite <-(gain_regular k x h j K X ltac:(lia) J),<-scaled_mass in E.
 fold (inputAt (lamT 2) (kapT k 2) (thirdValue k 0) (h+j)) in E.
 rewrite <-(iter_regular k x (h+j) K X H) in E.
 unfold vL in E. apply (proj2 (Z.mul_le_mono_pos_l _ _ (lamT 2-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Lemma space_regular k x a b :
 (4<=k)%nat -> firstPrice k x -> (a+b+10<x /\ b<=a+10)%nat ->
 tiny4 k (ageValue k a b).
Proof.
 intros K X [H J]. pose proof (kap3_positive k ltac:(lia)) as C.
 assert (A:0<=ageValue k a b).
 { pose proof (regular_order k 0 0 (a+b) b K ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
   rewrite !age_at in E by lia. replace (a+b-b)%nat with a in E by lia.
   pose proof (proj1 (first_band k K)) as B. unfold lo3K in B.
   change (initialUpper k<=ageValue k a b) in E. lia. }
 split;[exact A|]. split;[exact C|]. apply (reserve4 _ _ _ (M3K k) A C).
 - change ((4^Z.of_nat (front3 k)-(12*Z.of_nat (front3 k)+16))/4<=4^Z.of_nat (front3 k)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (front3 k)) ltac:(lia)). lia.
 - set (u:=(a+b+10)%nat) in *.
   assert (U:upperValue k u b<=M3K k).
   { destruct (proj2 (regular_second k u K) (proj2 (X u) H)) as [[_ F] _].
     assert (B:(b<=u/2)%nat) by (apply Nat.div_le_lower_bound;unfold u;lia).
     exact (proj2 (proj1 (F b B))). }
   eapply Z.le_trans;[|exact (vL_mono' lam3 (proj1 high_scale) _ _ _ U)].
   rewrite age_at by (unfold u;lia). rewrite !age_mass.
   replace (Z.of_nat (u-b)) with (10+Z.of_nat a) by (unfold u;lia).
   rewrite Z.pow_add_r by lia. apply Z.eq_le_incl;ring.
Qed.
Theorem value_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (14+4*h<x)%nat ->
 thirdValue k h<=M4K k.
Proof.
 intros K X H. pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 rewrite (budget_regular k x h K X ltac:(lia)).
 exact (proj2 (proj1 (fourth_range k _ ltac:(lia)
    (space_regular k x (3+2*h) (1+2*h) (lin3r_rules.le_4_6 _ K) X ltac:(lia))))).
Qed.
Local Open Scope nat_scope.
Theorem minimum_regular k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> x<=14+6*y.
Proof.
 intros K X (_ & H & F). apply Nat.le_ngt. intro L.
 pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 pose proof (Nat.Div0.mul_div_le y 2).
 apply (Nat.lt_irrefl y). assert (U:y<thirdLength x) by lia. apply (proj1 (F y U)). apply (proj2 (priced_regular k x y K X U)).
 exact (Z.le_trans _ _ _ (cheap_regular k x y (y/2) K X ltac:(lia) ltac:(lia))
    (value_regular k x (y+y/2) K X ltac:(lia))).
Qed.
End lin3e597_bound.

Module lin3e575_ages.
Import lin3e40_w4 lin3e570_row lin3e566_law lin3e574_hit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition highPrice k := rowPrice (highD k) (thirdValue k 0).
End lin3e575_ages.

Module lin3e597_frozen.
Import lin3e35_kap lin3e508_dist lin3e35_hcr lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e511_price lin3e514_deficit lin3e229_hit
 lin3e531_accept Znumtheory lin3e567_class lin3e567_size lin3e575_prices lin3e575_fit lin3e510_spans lin3e575_scale lin3e575_gate lin3e597_res
 lin3e597_fixed lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque hitY.
Theorem regular_frozen k a b j x :
 (6<=k)%nat -> (8<=2+2*a /\ b<=2+2*a /\ 4*j<=2+2*a)%nat ->
 let Y:=hitY (Pnx (upstairs k)) (diagonalAge k a b j) (diagonalAge k (a+2) (b+2) j) x in
 0<=Y -> acceptsFrozen (size4 k) Y.
Proof.
 intros K J Y X.
 destruct (le_dec 60 k) as [T|T];[exact (frozen_history k a b j x T J X)|].
 set (h:=(k+15-1)%nat). exists h.
 pose proof (lK_Z k ltac:(lia)) as B. rewrite <-p4_eq in B.
 pose proof (scale_bound k ltac:(lia)) as I.
 pose proof (upper_level k ltac:(lia)) as P.
 assert (Space:(4<=h /\ 2*S h<=P0K k /\ 2*h+h+2<=size4 k /\ S h<=Pnx (upstairs k))%nat).
 { unfold size4,h,upstairs,upperP,Pnx,PK,P0K in *. lia. }
 destruct Space as (L & U & V & _).
 assert (G:8*Z.of_nat (size4 k)+7<=p4 h).
 { unfold h. replace (k+15-1)%nat with (k+14)%nat by lia.
   rewrite quad_plus. change (p4 14) with 268435456. unfold size4,upstairs,Pnx. lia. }
 set (y:=(128219+320000*lK k)%N).
 assert (E:15*Z.of_N y=323285+p4 k*1600000).
 { unfold y. rewrite N2Z.inj_add,N2Z.inj_mul. lia. }
 assert (A:4*Z.of_nat (size4 k)+7<=Z.of_N y) by (unfold size4,upstairs,Pnx;lia).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (k+15)%nat by (unfold h;lia). rewrite quad_plus. change (p4 15) with 1073741824. lia. }
 assert (Z0:exists z,crossing4 (2+2*a) b j=0+z*mZ h).
 { set (d:=(2+2*a)%nat) in *.
   destruct (proj2 (crossing_shape d b j)) as [v W].
   replace (localSpan d) with ((k+15)+(localSpan d-(k+15)))%nat in W by (unfold localSpan;lia).
   rewrite quad_plus in W. exists (v*p4 (localSpan d-(k+15))).
   unfold mZ. replace (S h) with (k+15)%nat by (unfold h;lia). rewrite <-p4_eq,W. ring. }
 pose proof (mod_price _ _ _ X (cross_regular k a b j x h 0 _ ltac:(lia) U Z0 E) ltac:(lia)) as R.
 clear T.
 destruct (regular_frozen_words k y K E M) as (W & S0 & T & F & C).
 rewrite R.
 refine (frozen_prices (size4 k) h h y ltac:(clear - L;lia) L _ _ _ _ M W S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
End lin3e597_frozen.

Module lin3e597_land.
Import lin3e550_first lin3e562_fields lin3e565_tail lin3e40_w4 lin3e566_law lin3e567_class lin3e574_hit lin3e575_ages lin3e597_order lin3e597_fund
 lin3e597_frozen lin3e583_link.
Lemma regular_age4 k x h :
 6<=k -> firstPrice k x -> h<thirdLength x ->
 highPrice k h=diagonalAge k (3+2*(h-h/2)) (1+2*(h-h/2)) (h/2).
Proof.
 intros K X H. rewrite <-(age_regular k x h (h/2) ltac:(lia) X H ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia)).
 rewrite <-(at_regular k x h _ ltac:(lia) X H). reflexivity.
Qed.
Lemma regular_shared4 k x h :
 6<=k -> firstPrice k x -> h+2<thirdLength x -> h mod 4=1 ->
 exists a b j,(8<=2+2*a /\ b<=2+2*a /\ 4*j<=2+2*a) /\
 highPrice k (S h)=diagonalAge k a b j /\
 highPrice k (S (S h))=diagonalAge k (a+2) (b+2) j.
Proof.
 intros K X H J. destruct (slot_offsets h J) as (E & F & _).
 rewrite (regular_age4 k x (S h) K X ltac:(lia)),(regular_age4 k x (S (S h)) K X ltac:(lia)).
 rewrite <-F,E. set (j:=S h/2).
 exists (3+2*(S h-j)),(1+2*(S h-j)),j.
 pose proof (Nat.Div0.mul_div_le (S h) 2) as B. fold j in B.
 split;[lia|]. split;[reflexivity|].
 replace (3+2*(S (S h)-j)) with (3+2*(S h-j)+2) by lia.
 replace (1+2*(S (S h)-j)) with (1+2*(S h-j)+2) by lia. reflexivity.
Qed.

Lemma regular_accept4 k x h p :
 6<=k -> firstPrice k x -> h+2<thirdLength x -> h mod 4=1 ->
 priceAccepts (highD k) (thirdValue k 0) h p.
Proof.
 intros K X H U. unfold priceAccepts. fold (highPrice k).
 destruct (regular_shared4 k x h K X H U) as (a & b & j & J & A & B).
 rewrite A,B. intro Pos.
 destruct (regular_frozen k a b j p K J Pos) as [w W].
 exists w,w,0. apply orb_true_iff. left. apply orb_true_iff. right. exact W.
Qed.
End lin3e597_land.

Module lin3e597_link.
Import lin3e39_inst lin3e42_fast lin3e35_kap lin3e550_first lin3e514_deficit lin3e437_six lin3e554_source lin3e521_scale lin3e564_request lin3e565_seed
 lin3e565_tail lin3e40_w4 lin3e566_law lin3e572_step lin3e572_real lin3e573_guard lin3e574_hit lin3e597_cut lin3e597_fund lin3e597_bound lin3e597_land
 lin3e267_class lin3e578_four lin3e583_link lin3e583_depth lin3e597_order.
Lemma space_third k : 4<=k ->
 spacing (thirdSize k) (riseHeight k) /\ S (thirdSize k)+2<=riseHeight k.
Proof.
 intro K. pose proof (start_spacing k) as R.
 destruct (spacing_step _ _ R) as (A & _ & F).
 unfold thirdSize,riseHeight. split;[apply F|lia].
 rewrite exponent_distance. unfold P0K. lia.
Qed.

Lemma regular_third_link k x y i :
 6<=k -> firstPrice k x -> thirdLimit k x y -> nextHeight k+3<=i ->
 routeLink i (thirdData k x) (fourthData k y).
Proof.
 intros K X Y Cap.
 destruct (ch45_K k 0 0 0 0 0 0 ltac:(lia)) as (P & B & C & _).
 split.
 - split;[exact P|]. split;[exact B|]. rewrite kapLv_unf. exact C.
 - split.
   + change (nextBase (highD k) (thirdValue k 0)=nextBase (highD k)
       (nextBase (secondD k) (initialUpper k))).
     rewrite (start_regular k x K X). reflexivity.
   + split;[reflexivity|]. pose proof (minimum_regular k x y K X Y) as Min.
     pose proof (proj1 (proj2 (second_before_root k x K X))) as XL.
     pose proof (proj1 (proj2 Y)) as M. pose proof (proj1 (third_tail y ltac:(lia))) as H.
     change (routeGuard (highD k) (nextBase (secondD k) (initialUpper k)) i
       (thirdLength x) (thirdLength y) (riseHeight k)).
     rewrite (start_regular k x K X).
     refine (accepted_guard (highD k) (thirdValue k 0) i (thirdLength x) (thirdLength y) (riseHeight k)
       (regA_PL k 3 ltac:(lia)) (proj1 (space_third k ltac:(lia))) (third_spare k)
       ltac:(lia) Cap (proj2 (band_regular k x K X)) _ _).
     * intros u U. exact (proj2 (fund_regular k x y u K X Y ltac:(lia)) ltac:(lia)).
     * intros u U J. exact (regular_accept4 k x u _ K X ltac:(lia) J).
Qed.
End lin3e597_link.

Module lin3e642_pay.
Import lin3e565_seed lin3e641_seed.
Definition visits_left a := S (bound_age a).
Lemma last_age a : visits_left (S a)=thirdDate (visits_left a).
Proof. unfold visits_left,thirdDate. cbn [bound_age]. lia. Qed.
Lemma left_enough a : 10<=visits_left a.
Proof. unfold visits_left. induction a;cbn [bound_age];lia. Qed.
End lin3e642_pay.

Module lin3e641_shift.
Import Individual62 lin3e27_geo lin3e302_pure lin3e302_positive lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e566_weight lin3e555_order lin3e641_seed lin3e41_tow
 lin3e573_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque factor lamNext lamT kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_law.thirdBase
 lin3e570_row.rowPrice.
Lemma first_two l P V h : 2<=l -> 0<V -> (h=3 \/ h=5)%nat ->
 0<factor P l*(gainAt l (h-1) (h/2-1)*V)<=childWeight P l V.
Proof.
 intros L B E. pose proof (factor_pos P l L) as U.
 assert (M:2<=muL l) by (unfold muL;lia).
 change (0<factor P l*(gainAt l (h-1) (h/2-1)*V)<=factor P l*(muL l*(l^3*V))).
 split.
 - unfold gainAt. repeat apply Z.mul_pos_pos;try apply Z.pow_pos_nonneg;lia.
 - apply Z.mul_le_mono_nonneg_l;[lia|]. rewrite (Z.mul_assoc (muL l)).
   apply Z.mul_le_mono_nonneg_r;[lia|].
   rewrite <-(Z.pow_1_r (muL l)) at 1.
   change (gainAt l (h-1) (h/2-1)<=gainAt l 4 1).
   destruct E as [->| ->];apply gain_order;try assumption;cbn;lia.
Qed.
Local Open Scope nat_scope.
Definition rowCredit k i d r a :=
 dP d=PL k (S i) /\ dlam d=lamT i /\ dkap d=kapT k i /\
 covers k i (capital d r) (bound_age a).
End lin3e641_shift.

Module lin3e641_band.
Import Arith Lia ZArith NArith List lin3e27_geo lin3e586_gain lin3e641_seed Individual62 ES_v3 lin3e570_row lin3e41_tow lin3e641_rate lin3e573_order
 lin3e641_shift ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e302_pure.factor lamNext lin3e39_inst.lamT lin3e39_inst.kapT lin3e305_room.row_scale lin3e549_second.basePrice
 lin3e547_product.startMass lin3e39_inst.lam3 lin3e566_law.thirdBase capital rowPrice lin3e566_weight.childWeight.
Lemma credit_high k i d r a u :
 3<=k -> rowCredit k i d r a -> LvD d -> dM d=ceiling (dP d) ->
 u<=bound_age a -> (rowPrice d r u<=dM d)%Z.
Proof.
 intros K (P & L & C & H) D M U.
 apply (proj2 (price_strict _ (dkap d) _ _ (proj1 (proj2 D)))).
 change (capital d (valueAt d r u (u/2))<vL (dlam d) (dkap d) (dM d+1))%Z.
 rewrite mass_mark by (assumption || (apply Nat.div_le_upper_bound;lia)).
 rewrite M,P,L,C. exact (covered_price k i _ _ _ K H U).
Qed.
End lin3e641_band.

Module lin3e644_row.
(* The same mass invariant controls the marks and the visits, including
   the final visit whose target may already be above the ceiling. *)
Import lin3e41_tow lin3e573_order lin3e584_row lin3e587_edge lin3e641_seed lin3e641_shift lin3e641_band lin3ex6_wave.
Definition rowFacts k z r a :=
 let d:=profile k z in
 rowCredit k (S (rowIndex z)) d r a /\
 carried k (rowIndex z) (capital d r) /\ (dlo d<=r)%Z.

Lemma row_positive k z r a :
 rowFacts k z r a -> (0<=capital (profile k z) r)%Z.
Proof. intros ((_ & _ & _ & P & _) & _). exact (Z.lt_le_incl _ _ P). Qed.

Lemma provision_bounds k z r a :
 4<=k -> rowFacts k z r a -> LvD (profile k z) ->
 inRange (profile k z) r (bound_age a).
Proof.
 intros K (C & _ & L) D. split;[exact L|].
 exact (credit_high k _ _ _ _ _ ltac:(lia) C D eq_refl (le_n _)).
Qed.
End lin3e644_row.

Module lin3e648_wide.
Import lin3e267_class lin3e270_complete lin3e40_x lin3e41_tow lin3e581_range lin3e584_row lin3e42_fast lin3e579_class lin3e579_tower lin3e645_wide.
Theorem profiles k z :
 4<=k -> z<=k -> LvD (profile k z) /\ RegA (dP (profile k z)) /\ compatible (profile k z).
Proof.
 intros K Z0. destruct (all_width k z K Z0) as [U V]. unfold childH in U,V.
 split.
 - destruct z as [|z];[rewrite profile_zero;apply fifth_ok;lia|].
   unfold profile. apply valid_descriptor;try lia.
   + exact (clsX_D _ (or_introl eq_refl)).
   + exact (higher_windows k (rowIndex (S z)) ltac:(lia) ltac:(unfold rowIndex;lia)).
 - split;[exact (regA_PL k (S (S (rowIndex z))) ltac:(lia))|].
   unfold profile. apply generated_class;lia.
Qed.
End lin3e648_wide.

Module lin3e644_floor.
Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e302_positive lin3e39_inst lin3e39_sz lin3e40_w4 lin3e41_fin lin3e38_lvl lin3e42_fast lin3e20_zone
 lin3e305_poly lin3e305_room lin3e311_factor lin3e311_kappa lin3e550_scale lin3e555_order.
Local Open Scope Z_scope.
Local Opaque factor lamNext lamT kapT row_scale.
Lemma kappa_limit k i : (4<=k)%nat -> kapT k i<=row_scale k i.
Proof. intro K. induction i;[apply root_constant|apply next_constant];auto;lia. Qed.
Lemma charge_short l x p k :
 2<=l -> 0<=p -> 24*p+32<=x -> k<=l*x ->
 spread l*((l-1)*(18*p+166+64*x)+10*k) <= 2^20*x^3*l^3*lamNext l^2*l^2.
Proof.
 intros L P X K. pose proof (spread_size l L) as [U V].
 assert (D:(l-1)*(18*p+166+64*x)+10*k<=90*l*x) by nia.
 eapply Z.le_trans with (32*l^3*(90*l*x)).
 - eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact U|exact D]|].
   apply Z.mul_le_mono_nonneg_r;[nia|exact V].
 - replace (32*l^3*(90*l*x)) with (2880*x*l^3*1*l) by ring.
   pose proof (lamNext_ge l L).
   assert (T:x<=x^3) by (replace x with (x^1) at 1 by ring;apply Z.pow_le_mono_r;lia).
   assert (G:l<=l^2) by (replace l with (l^1) at 1 by ring;apply Z.pow_le_mono_r;lia).
   apply Z.mul_le_mono_nonneg;[(clear - L P X;nia)| |(clear - L;lia)|exact G].
   apply Z.mul_le_mono_nonneg;[(clear - L P X;nia)| |(clear;lia)|(clear - H L;nia)].
   apply Z.mul_le_mono_nonneg;lia.
Qed.
Local Transparent row_scale.
Lemma short_floor k i V :
 (3<=k)%nat -> kapT k i<=row_scale k i -> 0<V ->
 let P:=PL k (S i) in
 vL (lamT (S i)) (kapT k (S i)) (9*Z.of_nat (Pnx P)+111)<=factor P (lamT i)*(lamT i^2*V).
Proof.
 intros K A B P. pose proof (lamT_ge i) as L.
 pose proof (regA_PL k (S i) K) as R. fold P in R.
 pose proof (wide_size P (proj1 R)) as H.
 pose proof (lin3e237_budget.row_const P R) as C.
 unfold row_scale in A. fold P in A.
 unfold vL. rewrite Z.add_comm,kapT_S,lamT_S,kapLv_form. fold P.
 fold (spread (lamT i)).
 replace (9*Z.of_nat (Pnx P)+111-4-CONL P) with
    (18*Z.of_nat P+166+64*4^Z.of_nat P) by (unfold Pnx;lia).
 eapply Z.le_trans;[exact (charge_short (lamT i) (4^Z.of_nat P) (Z.of_nat P) (kapT k i) L ltac:(lia) ltac:(lia) A)|].
 apply Z.mul_le_mono_nonneg.
 - pose proof (lamNext_ge _ L). repeat apply Z.mul_nonneg_nonneg;try (apply Z.pow_nonneg);(clear - H0 L;lia).
 - exact (factor_floor P _ L).
 - apply Z.pow_nonneg;lia.
 - replace (lamT i^2) with (lamT i^2*1) at 1 by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|lia].
Qed.
Lemma any_floor k i V h :
 (4<=k)%nat -> 0<V -> (h=3 \/ h=5)%nat ->
 let P:=PL k (S i) in
 vL (lamT (S i)) (kapT k (S i)) (9*Z.of_nat (Pnx P)+111)<=
  factor P (lamT i)*(gainAt (lamT i) (h-1) (h/2-1)*V).
Proof.
 intros K B E P. pose proof (lamT_ge i) as G.
 eapply Z.le_trans;[exact (short_floor k i V ltac:(lia) (kappa_limit _ _ K) B)|].
 apply Z.mul_le_mono_nonneg_l;[exact (Z.lt_le_incl _ _ (factor_pos _ _ G))|].
 apply Z.mul_le_mono_nonneg_r;[lia|].
 replace (lamT i^2) with (gainAt (lamT i) 2 0) by
    (unfold gainAt;rewrite Z.pow_0_r,Z.mul_1_l;reflexivity).
 destruct E as [->| ->];apply gain_order;try assumption;cbn;lia.
Qed.
End lin3e644_floor.

Module lin3e685_cost.
Import lin3e27_geo lin3e40_w4 lin3e41_fin lin3e20_zone lin3e38_lvl lin3e39_inst lin3e566_weight lin3e586_orbit lin3e641_seed lin3e641_rate lin3e641_shift
 lin3e641_early lin3e644_floor.
Local Opaque lamT kapT childWeight.
Definition priced k i a (b:account) :=
 sizeR b=PL k (S i) /\ scaleR b=lamT i /\ offsetR b=kapT k i /\
 (vL (lamT i) (kapT k i) (9*Z.of_nat (PL k (S i))+111)<=totalR b)%Z /\
 covers k i (totalR b) (bound_age a).
Lemma next_price k i a V : 4<=k ->
 covers k i V (bound_age (S a)) ->
 priced k (S i) a
  (accountOf (Pnx (PL k (S i))) (lamT (S i)) (kapT k (S i))
    (childWeight (PL k (S i)) (lamT i) V)).
Proof.
 intros K H. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (covers_regular k i V a H)].
 eapply Z.le_trans;[exact (any_floor k i V 5 ltac:(lia) (proj1 H) (or_intror eq_refl))|].
 exact (proj2 (first_two (lamT i) (PL k (S i)) V 5 (lamT_ge i) (proj1 H) (or_intror eq_refl))).
Qed.
Lemma all_prices k z a : 4<=k -> z+a+6=k ->
 priced k (z+3) a (accountAt k z).
Proof.
 intro K. revert a. induction z as [|z IH];intros a E.
 - exact (next_price k 2 a _ K (third_credit6 k a ltac:(lia))).
 - destruct (IH (S a) ltac:(lia)) as (P & L & C & _ & B).
   change (priced k (S (z+3)) a (advanceRow (accountAt k z))).
   unfold advanceRow. rewrite P,L,C,<-lamT_S,<-kapT_S. exact (next_price k (z+3) a _ K B).
Qed.
End lin3e685_cost.

Module lin3i46_rows.
(* Both the exact account and the line estimate apply the same child step. *)
Import lin3e685_cost lin3e586_orbit lin3w11_mass.
Lemma mass_profile k z : 4<=k -> z+6<=k -> massR k (S (S z))=totalR (accountAt k z).
Proof.
 intro K. induction z as [|z IH];intro Z0;[reflexivity|].
 destruct (all_prices k z (k-6-z) K ltac:(lia)) as (P & L & _).
 replace (z+3) with (S (S (S z))) in P,L by lia.
 change (accountAt k (S z)) with (advanceRow (accountAt k z)).
 unfold advanceRow. cbn [totalR]. rewrite P,L,<-(IH ltac:(lia)). reflexivity.
Qed.
End lin3i46_rows.

Module lin3h70_link.
Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e223_place lin3e302_pure lin3e304_many lin3e549_second lin3h15_base lin3h68_root lin3e38_k2
 lin3h68_price.
Local Open Scope Z_scope.
Lemma wt_power u : lin3h22_values.wt u=lam3^Z.of_nat u*(muL lam2*lam2^2).
Proof.
 unfold lin3h22_values.wt. pose proof (mass_powers lam2 u) as H.
 replace (4*u+3-(2*u+1))%nat with (2*u+2)%nat in H by (clear;lia). exact H.
Qed.
Lemma second_threshold ka :
 threshold ka 1=vL (lamT 1) (kapT ka 1) ((4^Z.of_nat (PL ka 2)-(12*Z.of_nat (PL ka 2)+16))/4+1).
Proof. reflexivity. Qed.
Local Notation am b ka u := (@lin3h22_values.amountAt b ka u).
Lemma amount_price (b:Line) ka u :
 (5<=ka)%nat -> limitL b ka (lin3e549_bounds.callDate u) ->
 vL lam3 (kap3K ka) (am b ka u)=lam3^Z.of_nat u*basePriceL b ka.
Proof.
 intros K L. rewrite (@lin3ex6u_c_h22_values.amount_value b ka u K L),wt_power.
 unfold basePriceL,startMassL.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due b ka 0%nat)) (factor (upperP ka) lam2)
  (lam3^Z.of_nat u) (muL lam2) (lam2^2). intros. ring.
Qed.
End lin3h70_link.

Module lin3h87_two.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e41_tow lin3e40_l3 lin3e39_inst lin3e20_zone lin3e223_place lin3e27_geo lin3h15_e504_hist lin3e41_fin
 lin3e302_pure lin3h32_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation threshold := lin3e304_many.threshold.
Local Notation BL ka := (lin3h68_price.basePriceL true ka).
Lemma e2_lam ka : dlam (e2 ka)=lam3.
Proof. cbn [dlam d3K]. rewrite <-lam3_T. reflexivity. Qed.
Lemma e2_kap ka : dkap (e2 ka)=kap3K ka.
Proof. cbn [dkap d3K]. rewrite <-(kap3K_T ka). reflexivity. Qed.
Lemma e2_low ka : dlo (e2 ka)=lin3e40_l3.lo3K ka.
Proof. reflexivity. Qed.
Lemma alg_e (F a b s:Z) : F*(a*(b*s))=F*((a*b)*s).
Proof. ring. Qed.
Lemma base_form ka : BL ka=factor (upperP ka) lam2*((muL lam2*lam2^2)*seed ka).
Proof. unfold lin3h68_price.basePriceL,lin3h68_root.startMassL. apply alg_e. Qed.
Lemma unit_two ka : W2 ka=BL ka.
Proof.
 rewrite base_form. unfold W2. rewrite (lin3h70_link.wt_power 0). change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma top_threshold ka : threshold ka 1=vL lam3 (kap3K ka) (lin3e40_l3.M3K ka+1).
Proof. rewrite lin3h70_link.second_threshold,lam3_T,(kap3K_T ka). reflexivity. Qed.
Lemma e2_next ka : dP (e2 ka)=Pnx (upperP ka).
Proof. reflexivity. Qed.
End lin3h87_two.

Module lin3i40_rows.
Import Znumtheory Zpow_facts lin3e38_k2 lin3h30_ladder lin3e39_inst lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3e302_pure lin3h36_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3.
Local Notation TBL ka := (lin3h70_third.thirdBaseL true ka).
Lemma unit_three ka : W4 ka (lin3h30_ladder.coefAt 4 1)=TBL ka.
Proof.
 unfold W4,lin3h70_third.thirdBaseL,lin3e566_weight.childWeight,lin3h68_price.basePriceL,lin3h68_root.startMassL,lin3h30_ladder.coefAt.
 change (4-1)%nat with 3%nat. rewrite (lin3h70_link.wt_power 3).
 change (Z.of_nat 1) with 1. change (Z.of_nat 3) with 3.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0%nat)) (factor (upstairs ka) lam3) (factor (upperP ka) lam2)
  (muL lam2) (muL lam3).
 generalize lam3 lam2. intros. ring.
Qed.
End lin3i40_rows.

Module lin3e698_toll.
Import lin3e27_geo lin3e38_sz lin3e39_inst lin3e227_upper.
Local Open Scope Z_scope.
Lemma toll_bound P l a :
 RegSz P -> 2<=l -> a<=l*4^Z.of_nat P ->
 vL l a (tollL P)<=16*(l*4^Z.of_nat P).
Proof.
 intros R L A. unfold vL,tollL. rewrite (UK_R _ R).
 pose proof (L_A _ R). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 nia.
Qed.
End lin3e698_toll.

Module lin3i40_toll.
Import Znumtheory Zpow_facts lin3e41_tow lin3e39_inst lin3e27_geo lin3h32_line lin3i27_rect.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque kapT.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Lemma cf41 l : cfL l 4 1=muL l*l^3.
Proof. unfold cfL. change (Z.of_nat 1) with 1. change (Z.of_nat (4-1)) with 3. rewrite Z.pow_1_r. reflexivity. Qed.
Lemma rowG_kap k j : dkap (rowG k j)=kapT k (S (S (S j))).
Proof. destruct j;reflexivity. Qed.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Lemma base_mass d W (x:nat->Z) U K : rowRect d W x U K -> vL (dlam d) (dkap d) (x 0%nat)=W.
Proof.
 intros (_ & _ & _ & _ & _ & Hin & _). pose proof (Hin 0%nat (Nat.le_0_l _)) as M.
 unfold lin3h32_line.massG in M. rewrite M. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l.
Qed.
End lin3i40_toll.

Module lin3x12_line.
Import lin3e41_tow lin3e39_inst lin3e27_geo lin3e302_pure lin3e38_lvl lin3e508_dist lin3e93_sweep lin3h36_four lin3i27_rect lin3i31_tower lin3i40_rows
 lin3i40_toll lin3w11_mass lin3ex6_wave.
Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque lamT.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Lemma line_two k : (7<=k)%nat -> 16336*BL k=massR k 0.
Proof. intro K. exact (eq_sym (lin3h68_price.base_scale true k ltac:(lia))). Qed.
Lemma line_three k : (4<=k)%nat -> 16336*TBL k=massR k 1.
Proof. intro K. exact (eq_sym (lin3h70_third.third_scaleL true k ltac:(lia))). Qed.
Lemma mass_step k i W V : 16336*W=massR k i -> V=factor (PL k (S (S i))) (lamT (S i))*(cfL (lamT (S i)) 4 1*W) -> 16336*V=massR k (S i).
Proof.
 intros H ->. cbn [massR]. unfold lin3e566_weight.childWeight. rewrite <-H,cf41. generalize (factor (PL k (S (S i))) (lamT (S i))) (muL (lamT (S i))) (lamT (S i)^3).
 clear. intros. ring.
Qed.
Lemma line_mass k j : (4<=k)%nat -> 16336*WG k j=massR k (S (S j)).
Proof.
 intro K. induction j as [|j IH].
 - apply (mass_step k 1 (TBL k) _ (line_three k K)).
   change (WG k 0) with (factor (PL k 3) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))). rewrite unit_three. reflexivity.
 - apply (mass_step k (S (S j)) (WG k j) _ IH).
   change (WG k (S j)) with (factor (dP (rowG k j)) (dlam (rowG k j))*(cfL (dlam (rowG k j)) 4 1*WG k j)).
   rewrite (lin3i27_rect.row_lam k lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j),(row_size k j). reflexivity.
Qed.

(* The regular mass is 16,336 times the line mass. Its coefficient gains
   two known base-four digits and fits in seven extra digits. *)
Lemma scale_carried k i W :
 carried k i W -> carried k i (16336*W).
Proof.
 intros (t & r & B & (Tr & Pos & D & R & U & V) & C).
 exists (t+2)%nat,(r+7)%nat,(16336*B). split.
 - unfold roomy. split;[lia|]. split;[lia|]. split;[|split;[|split]].
   + destruct D as [q Q]. rewrite quad_plus. change (p4 2) with 16.
     exists (1021*q). rewrite Q. ring.
   + rewrite quad_plus. change (p4 7) with 16384. lia.
   + rewrite (quad_plus t). change (p4 2) with 16.
     assert (A:0<p4 (2*i+20)) by apply quad_pos.
     eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_r;[lia|exact U]].
     rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;lia.
   + rewrite (quad_plus t). change (p4 2) with 16. pose proof (quad_pos t). lia.
 - intros h H. apply waved_mul. exact (C h H).
Qed.

Theorem regular_carried k j : (4<=k)%nat ->
 carried k (S (S j)) (massR k (S (S j))).
Proof.
 intro K. rewrite <-(line_mass k j K). apply scale_carried.
 exact (lin3ex6_next.carried_chain k 2 lin3e40_x.ucf3A (k+11) 0 0 0
   (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k) K
   (lin3ex6_next.carried_first k 0 K) j).
Qed.
End lin3x12_line.

Module lin3e686_chain.
Import lin3e41_tow lin3e565_tail lin3e573_order lin3e584_row lin3e584_plan lin3e586_gain lin3e586_orbit lin3e588_cost lin3e642_pay lin3e644_row
 lin3e648_wide lin3e685_cost lin3i46_rows lin3x12_line.
Local Opaque profile amount capital accountAt.
Definition fundedPlan k y z :=
 rowAt k z (match z with 0=>thirdLength y | S _=>visits_left (k-6-z) end).

(* The same account gives both the price bounds and the line mass. *)
Lemma facts_from_account k z a :
 k=z+a+6 -> linked k z -> rowFacts k z (amount k z) a.
Proof.
 intros E (_ & _ & _ & W).
 change (totalR (accountAt k z)=capital (profile k z) (amount k z)) in W.
 destruct (all_prices k z a ltac:(lia) ltac:(lia)) as (_ & _ & _ & Low & B).
 replace (z+3) with (S (rowIndex z)) in Low,B by (unfold rowIndex;lia).
 rewrite W in Low,B.
 split;[exact (conj eq_refl (conj eq_refl (conj eq_refl B)))|]. split.
 - rewrite <-W,<-(mass_profile k z ltac:(lia) ltac:(lia)).
   exact (regular_carried k z ltac:(lia)).
 - rewrite profile_low. pose proof (proj1 (profiles k z ltac:(lia) ltac:(lia))) as D.
   apply (proj2 (price_order _ (dkap (profile k z)) _ _ (proj1 (proj2 D)))). exact Low.
Qed.
End lin3e686_chain.

Module lin3e587_inside.
Import lin3e41_tow lin3e530_ledger lin3e573_order lin3e570_row lin3e573_scan lin3e42_fast lin3e567_order lin3e525_pass lin3e587_edge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma mark_in_range d r m u j :
 LvD d -> (0<=capital d r)%Z -> inRange d r m -> u<=m -> j<=u/2 ->
 (dlo d<=valueAt d r u j<=dM d)%Z.
Proof.
 intros D B [L U] H J. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - pose proof (mark_order d r 0 0 u j D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
   unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
   exact (Z.le_trans _ _ _ L V).
 - pose proof (Nat.Div0.mul_div_le (m) 2).
   refine (Z.le_trans _ _ _ (mark_order d r u j (m) (m/2) D B ltac:(lia) ltac:(lia) H _) U).
   transitivity (u/2);[exact J|apply Nat.div_le_mono;lia].
Qed.
Lemma fund_inside d r m u :
 LvD d -> RegA (dP d) -> (0<=capital d r)%Z -> inRange d r m ->
 u<=m -> individualTests d r u -> rowFund d r u.
Proof.
 intros D R B F H [L A]. split.
 - split;[exact D|]. split;[pose proof (proj1 (proj1 R));lia|].
   unfold tested. rewrite (row_markers _ _ _ D).
   unfold rowList,ledger,tagged. rewrite !Forall_map,!Forall_forall.
   split;intros j J;apply in_seq in J.
   + apply (mark_in_range d r m (u-1) j D B F ltac:(lia)).
     pose proof (Nat.div_mod (u-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (u-1) 2 ltac:(lia)).
     pose proof (Nat.Div0.mul_div_le u 2). lia.
   + exact (conj (mark_in_range d r m u j D B F H ltac:(lia)) (L j ltac:(lia))).
 - rewrite (proj1 (price_position d r u (proj1 (proj2 D)))). exact A.
Qed.
End lin3e587_inside.

Module lin3e598_cash.
Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e572_step lin3e565_tail lin3e267_class lin3e566_law lin3e572_real lin3e572_depth lin3e579_capital
 lin3e578_four lin3e573_guard lin3e550_first lin3e586_orbit lin3e597_cut lin3e597_link lin3e597_fund lin3e597_mass lin3e41_fin lin3e437_six lin3e554_source.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma regular_span k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> 9<=thirdLength y.
Proof.
 intros K X Y. pose proof (proj2 (lin3e641_early.third_room6 k (k-6) x y ltac:(lia) X Y)) as A.
 assert (B:9<=lin3e641_seed.bound_age (k-6)) by (destruct (k-6);cbn [lin3e641_seed.bound_age];lia). lia.
Qed.
Lemma total_four k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> cash (thirdData k x)=thirdBase k.
Proof.
 intros K X Y. assert (H:0<thirdLength x) by (pose proof (proj1 (proj2 Y));pose proof (proj1 Y);lia).
 change (vL (lamT 2) (kapT k 2) (nextBase (secondD k) (initialUpper k))=thirdBase k).
 rewrite (start_regular k x ltac:(lia) X),<-(formula_regular k x 0 ltac:(lia) X H), (mass_regular k x 0 ltac:(lia) X H).
 unfold thirdPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma fourth_account k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 represents (firstAccount k) (fourthData k y).
Proof.
 intros K X Y. unfold represents. cbv beta iota zeta delta [sizeR scaleR offsetR totalR firstAccount fourthData desc d5K descriptor dP dlam dkap]. do 3 (split;[reflexivity|]).
 pose proof (regular_third_link k x y (nextHeight k+3) K X Y (le_n _)) as T.
 assert (U:1<=limit (fourthData k y)).
 { change (1<=thirdLength y). pose proof (regular_span k x y K X Y). lia. }
 pose proof (route_cash _ _ _ T U) as E. rewrite (total_four k x y K X Y) in E.
 cbv beta iota zeta delta [thirdData fourthData desc dP dlam d4K] in E. exact (eq_sym E).
Qed.
End lin3e598_cash.

Module lin3e616_small.
Import lin3e35_kap lin3e40_w3 lin3e572_depth lin3e579_capital lin3e550_first lin3e584_row lin3e584_plan lin3e586_orbit lin3e597_cut lin3e598_cash
 lin3e588_cost lin3e583_depth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque amount altitude profile.
Lemma link_next k z h m I : linked k z ->
 routeLink I (rowAt k z h) (rowAt k (S z) m) -> 1<=m -> linked k (S z).
Proof.
 intros B R U. exact (advance_rep (accountAt k z) (rowAt k z h) (rowAt k (S z) m) I B R U).
Qed.
Lemma start_link k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> linked k 0.
Proof.
 intros K X Y.
 pose proof (fourth_account k x y K X Y) as A. rewrite <-(initial_plan k y 0 0) in A.
 unfold represents in A. cbv beta iota zeta delta [desc base planned cash] in A.
 exact A.
Qed.
Local Transparent profile.
End lin3e616_small.

Module lin3e648_mark.
Import lin3e229_hit lin3e270_range lin3e41_tow lin3e570_row lin3e573_order lin3e581_paid lin3e583_link lin3e584_row lin3e587_edge lin3e587_inside
 lin3e630_seed lin3e644_row lin3e648_wide lin3ex6_wave lin3h32_line.
Local Opaque rowFund rowPrice.
Section Prices.
Variables (k z a:nat) (r:Z).
Hypothesis K : 6<=k.
Hypothesis Z0 : z<=k.
Hypothesis H : rowFacts k z r a.
Local Notation d := (profile k z).
Let D := proj1 (profiles k z ltac:(lia) Z0).
Let M := proj1 (proj2 H).

Lemma row_marker u j : j<=u/2 ->
 (dlo d<=valueAt d r u j<=dM d)%Z -> okG d (valueAt d r u j).
Proof.
 intros J B. pose proof (Nat.Div0.mul_div_le u 2).
 refine (carried_ok k (rowIndex z) (rowClass z) (span k (rowIndex z)) 0 0 0
   _ u j _ K ltac:(unfold rowIndex;lia) _ M ltac:(lia) ltac:(lia) _ B).
 - destruct z;[left|right];split;[reflexivity|reflexivity|unfold rowIndex;lia|reflexivity].
 - exact (mass_mark d r u j D ltac:(lia)).
Qed.

Theorem row_fund n u : inRange d r n -> u<=n -> rowFund d r u.
Proof.
 intros B U. pose proof (proj1 (proj2 (profiles k z ltac:(lia) Z0))) as R.
 pose proof (row_positive k z r a H) as Pos.
 apply (fund_inside _ _ n u D R Pos B U).
 assert (All:forall j,j<=u/2 -> okG d (valueAt d r u j)).
 { intros j J. exact (row_marker u j J (mark_in_range _ _ _ u j D Pos B U J)). }
 split;[intros j J;exact (proj1 (proj2 (All j J)))|exact (proj2 (proj2 (All _ (le_n _))))].
Qed.

(* A fee uses adjacent prices in one column. This includes columns
   zero (opening), two (first contact), and the final send. *)
Theorem row_pair u t : u/2=S u/2 ->
 (0<=hitY (dP d) (rowPrice d r u) (rowPrice d r (S u)) t)%Z ->
 accepts (dP d) (hitY (dP d) (rowPrice d r u) (rowPrice d r (S u)) t).
Proof.
 intro E. pose proof (Nat.Div0.mul_div_le u 2).
 refine (carried_hit k (rowIndex z) (rowClass z) (span k (rowIndex z)) 0 0 0
   _ u (u/2) _ _ t K ltac:(unfold rowIndex;lia) M ltac:(lia) ltac:(lia) _ _).
 - exact (mass_mark d r u (u/2) D ltac:(lia)).
 - rewrite E. exact (mass_mark d r (S u) (S u/2) D ltac:(lia)).
Qed.
Theorem row_four u : S u/2=S (S u)/2 ->
 (forall i,u<=i<u+4 -> rowFund d r i) -> fourFund d r u.
Proof.
 intros E F. split;[exact F|].
 pose proof (proj1 (proj2 (profiles k z ltac:(lia) Z0))) as R.
 exact (paid_route d r u R (row_positive _ _ _ _ H)
   (fun j J=>F j ltac:(lia)) (row_pair (S u) _ E)).
Qed.
End Prices.
End lin3e648_mark.

Module lin3e598_path.
Import lin3e41_tow lin3e521_scale lin3e573_guard lin3e584_row lin3e597_link.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma entry_spacing k : 4<=k -> spacing (dP (profile k 0)) (nextHeight k).
Proof.
 intro K. exact (proj2 (proj2 (spacing_step _ _ (proj1 (space_third k K)))) (third_spare k)).
Qed.
End lin3e598_path.

Module lin3e686_room.
Import Individual62 lin3e20_zone lin3e35_kap lin3e41_tow lin3e521_scale lin3e584_row lin3e584_plan lin3e598_path lin3e684_depth.
Local Opaque P0K altitude.
Lemma reserve_space k z : 4<=k -> z<=k ->
 spacing (dP (profile k z)) (altitude k z) /\
 altitude k z+6<=PEof (dP (profile k z)).
Proof.
 intros K Z0. assert (A:k+3<=P0K k).
 { pose proof (lin3e92_crossz.lK_lin k ltac:(lia)). change (k+3<=N.to_nat (23*lin3e35_kap.lK k+4)). lia. }
 assert (R:forall i,i<=k -> altitude k i+6<=PEof (dP (profile k i))).
 { intros i J. rewrite price_at. unfold PEof. pose proof (altitude_line k i). lia. }
 split;[|exact (R z Z0)].
 induction z as [|z IH];[exact (entry_spacing k K)|].
 rewrite (proj1 (profile_next k z)).
 exact (proj2 (proj2 (spacing_step _ _ (IH ltac:(lia)))) (R z ltac:(lia))).
Qed.
End lin3e686_room.

Module lin3e687_link.
Import Individual62 lin3e570_row lin3e562_fields lin3e583_depth lin3e583_link lin3e584_row lin3e584_plan lin3e588_cost lin3e642_pay lin3e644_row lin3e648_mark
 lin3e648_wide lin3e686_chain lin3e686_room lin3e550_first lin3e597_cut lin3e616_small.
Local Opaque altitude amount profile visits_left rowFund.
Lemma service k z a :
 let d:=profile k z in let r:=amount k z in
 k=z+a+6 -> rowFacts k z r a ->
 forall u,u<visits_left a -> rowFund d r u.
Proof.
 intros d r K H u U.
 pose proof (provision_bounds k z r a ltac:(lia) H (proj1 (profiles k z ltac:(lia) ltac:(lia)))) as B.
 apply (row_fund k z a r ltac:(lia) ltac:(lia) H _ _ B).
 change (u<S (lin3e641_seed.bound_age a)) in U. lia.
Qed.

(* Four visits on the source row pay for the next visit on the target.
   The same argument covers the first link and all subsequent links. *)
Lemma full_link k z a I n :
 k=z+a+7 -> rowFacts k z (amount k z) (S a) ->
 visits_left (S a)<=n -> altitude k (S z)+3<=I ->
 routeLink I (rowAt k z n) (rowAt k (S z) (visits_left a)).
Proof.
 intros K H Limit B. pose proof (service k z (S a) ltac:(lia) H) as Fund.
 rewrite last_age in Fund,Limit.
 destruct (reserve_space k z ltac:(lia) ltac:(lia)) as [P M].
 pose proof (proj1 (proj2 (profiles k z ltac:(lia) ltac:(lia)))) as R.
 pose proof (row_positive _ _ _ _ H) as Pos.
 split;[exact (profile_next k z)|]. split;[reflexivity|]. split;[reflexivity|].
 refine (accepted_guard (profile k z) (amount k z) I n (visits_left a) (altitude k z)
   R P M Limit B Pos Fund _).
 intros u _ J. destruct (slot_offsets u J) as (A & C & _).
 exact (row_pair k z (S a) _ ltac:(lia) ltac:(lia) H (S u) _ (eq_trans (eq_sym A) C)).
Qed.

Theorem ready_all k z a : k=z+a+6 -> linked k z.
Proof.
 induction z as [|z IH] in a |- *;intro E.
 - destruct (first_price k ltac:(lia)) as (x & X & _).
   destruct (regular_limit k x ltac:(lia) X) as (y & Y & _).
   exact (start_link k x y ltac:(lia) X Y).
 - pose proof (IH (S a) ltac:(lia)) as L.
   pose proof (facts_from_account k z (S a) ltac:(lia) L) as Facts.
   pose proof (full_link k z a _ _ ltac:(lia) Facts (le_n _) (le_n _)) as Link.
   assert (U:1<=visits_left a) by (pose proof (left_enough a);lia).
   exact (link_next k z _ _ _ L Link U).
Qed.

Theorem row_facts k z a : k=z+a+6 -> rowFacts k z (amount k z) a.
Proof.
 intro E. exact (facts_from_account k z a E (ready_all k z a E)).
Qed.
End lin3e687_link.

Module lin3e687_row.
Import Individual62 lin3e41_tow lin3e521_scale lin3e583_depth lin3e584_row lin3e584_plan lin3e550_first lin3e597_cut lin3e641_early lin3e686_chain
 lin3e578_four lin3e687_link.
Local Opaque altitude.
Definition dbAt k z := dbHeight (dP (profile k z)) (altitude k z).
(* Each link needs only the height of its own target. At t=1 the third
   row links to profile zero, exactly as every later row links to its successor. *)
Lemma combined_links k x y :
 let rows:=prependRows k x (fundedPlan k y) in
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 forall t,t+5<=k -> forall I,lin3e572_depth.height (rows (S t))+3<=I ->
 routeLink I (rows t) (rows (S t)).
Proof.
 intros rows K X Y [|[|t]] L I H.
 - exact (lin3e596_link.regular_link k x I K X H).
 - pose proof (lin3e597_link.regular_third_link k x y I K X Y H) as G.
   rewrite <-(initial_plan k y 0 0) in G. exact G.
 - set (a:=k-6-S t).
   refine (full_link k t a I _ ltac:(unfold a;lia)
      (row_facts k t (S a) ltac:(unfold a;lia)) _ H).
   destruct t as [|t].
   + exact (proj2 (third_room k a x y ltac:(unfold a;lia) X Y)).
   + unfold a. replace (k-6-S t) with (S (k-6-S (S t))) by lia. reflexivity.
Qed.
End lin3e687_row.

Module lin3e687_plan.
Import Individual62 lin3e20_zone lin3e41_tow lin3e521_scale lin3e584_row lin3e584_plan lin3e371_end lin3e596_reserve lin3e687_row.
Local Opaque altitude.
Lemma touch_prices k z :
 dbAt k z=altitude k z+2*dP (profile k z)+5 /\
 altitude k (S z)=dbAt k z+4*dP (profile k z)+12.
Proof.
 pose proof (successive_height (dP (profile k z)) (altitude k z)) as E.
 change (altitude k (S z)=altitude k z+6*dP (profile k z)+17) in E.
 unfold dbAt,dbHeight,endHeight,PEof. lia.
Qed.
End lin3e687_plan.

Module lin3e622_first.
Import lin3e41_tow lin3e530_ledger lin3e570_row lin3e229_hit lin3e622_scan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque hitY.
Lemma first_prices d r :
 LvD d -> initialHit d r=hitY (dP d) (rowPrice d r 0) (rowPrice d r 1) (rowPrice d r 2).
Proof.
 intro D. pose proof (proj1 (proj2 D)) as L.
 unfold initialHit,rowIn. rewrite <- (first_tagged _ _ r L 0),<- (first_tagged _ _ r L 1).
 reflexivity.
Qed.
End lin3e622_first.

Module lin3e689_digits.
Import lin3e41_tow lin3e581_paid lin3e584_row lin3e584_plan lin3e622_first lin3e622_scan lin3e648_mark lin3e648_wide lin3e687_link.
Lemma initial_accept k z :
 let d:=profile k z in let r:=amount k z in
 z+6<=k ->
 (0<=initialHit d r)%Z -> accepts (dP d) (initialHit d r).
Proof.
 intros d r L. rewrite (first_prices d r (proj1 (profiles k z ltac:(lia) ltac:(lia)))).
 exact (row_pair k z (k-z-6) r ltac:(lia) ltac:(lia)
   (row_facts k z (k-z-6) ltac:(lia)) 0 _ eq_refl).
Qed.
End lin3e689_digits.

Module lin3zh2_arm.
(* The admission test, the first hit and the last four-visit block all
   spend part of the same ten funded visits. *)
Import lin3e41_tow lin3e570_row lin3e584_row lin3e584_plan lin3e622_scan lin3e640_stop lin3e642_pay lin3e644_row lin3e648_mark lin3e648_wide
 lin3e687_link lin3e689_arm lin3e689_digits.
Local Opaque profile amount rowPrice.
Theorem first_ten k i :
 let d:=profile k i in let r:=amount k i in let g:=rowIn d r in
 6+i<=k ->
 lin3e537_cross.loneAdmission d r /\ lastPrices d r 3 /\
 forall u,lin3e261_birth.seedRoom d u ->
 lin3e619_short.armed d u (g 0) (g 1) (g 2) (rowPrice d r 2) /\
 (4*initialHit d r<=lin3e93_sweep.p4 (2*S (dP d)+2))%Z.
Proof.
 intros d r g K. set (a:=k-6-i).
 pose proof (row_facts k i a ltac:(unfold a;lia)) as H.
 pose proof (service k i a ltac:(unfold a;lia) H) as F.
 pose proof (left_enough a). split;[exact (F 0 ltac:(lia))|]. split.
 - split;[apply (row_four k i a r ltac:(lia) ltac:(lia) H 3 eq_refl)|];intros j J;exact (F j ltac:(lia)).
 - intros u Seed. pose proof (proj1 (proj2 (profiles k i ltac:(lia) ltac:(lia)))) as R.
   pose proof (row_positive _ _ _ _ H) as Pos.
   exact (first_arm d r u R Pos Seed (fun h L=>F h ltac:(lia)) (initial_accept k i ltac:(lia))).
Qed.
End lin3zh2_arm.

Module lin3e695_high.
(* After the guaranteed visits, the elapsed steps alone fix the whole
   residue, independently of the starting capital. *)
Import lin3e270_range lin3e573_order lin3e579_speed lin3e579_age lin3e579_tower lin3e581_range lin3e584_row lin3e641_seed lin3e644_row lin3e645_wide
 lin3e648_wide lin3e653_find.
Lemma clock_aligned k z a u :
 k=z+a+6 -> bound_age a<u ->
 S (span k (rowIndex z))<=speed (S (rowIndex z))*(u-u/2).
Proof.
 intros E A. pose proof (age_floor a). pose proof (Nat.Div0.mul_div_le u 2).
 assert (L:64+2*z<=speed (S (rowIndex z))).
 { unfold speed,rowIndex. rewrite !Nat.pow_succ_r by lia.
   pose proof (Nat.pow_gt_lin_r 2 z ltac:(lia)). lia. }
 eapply Nat.le_trans;[|apply Nat.mul_le_mono_r;exact L].
 pose proof (Nat.mul_le_mono_l 4 (u-u/2) (2*z) ltac:(lia)).
 rewrite Nat.mul_add_distr_r. unfold span,rowIndex. lia.
Qed.

Lemma price_aligned k z a r m :
 let d:=profile k z in let u:=limitAt d r m in
 4<=k -> k=z+a+6 -> rowFacts k z r a ->
 u<m -> alignedScan d r u.
Proof.
 intros d u K E H L.
 pose proof (row_positive _ _ _ _ H) as Pos.
 pose proof (proj1 (profiles k z K ltac:(lia))) as D.
 pose proof (proj2 (provision_bounds k z _ _ K H D)) as High.
 destruct (proj1 (proj2 (limit_spec d r m))) as [R|R];fold u in R;[lia|].
 destruct (all_width k z K ltac:(lia)) as [J _]. unfold childH in J.
 apply (generated_alignment k (rowIndex z) (rowClass z) (span k (rowIndex z)) 0 0 0 r u
   ltac:(lia) ltac:(lia) D).
 apply (clock_aligned _ _ _ _ E).
 destruct (lt_dec (bound_age a) u);[assumption|].
 exfalso. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ R (Z.le_trans _ _ _ (row_order d r u (bound_age a) D Pos ltac:(lia)) High))).
Qed.
End lin3e695_high.

Module lin3e729_ready.
(* The early rows and the regular profiles use the same implication
   from a stable residue to all the landings needed on later visits. *)
(* This row can take an extra turn even when y is its deadline. *)
Import lin3e38_lvl lin3e41_fin lin3e550_first lin3e566_law lin3e584_row lin3e597_cut lin3e644_row lin3e648_wide lin3e653_find lin3e695_turn lin3e695_line
 lin3e695_low lin3e695_high lin3e729_row lin3e597_order lin3e658_general lin3e318_ratio lin3e305_room.
Local Opaque limitAt profile firstPrice.
Lemma ready_third k x y m :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 readyRow (d4K k 0 0 0) (thirdValue k 0) 2 y m.
Proof.
 intros K X Y.
 destruct (third_marks k x y K X Y) as (D & Marks).
 destruct (band_regular k x K X) as ((Lo & _) & Pos).
 refine (ready_marked _ _ _ _ _ (conj D (conj (regPL k 3 ltac:(lia))
    (conj Pos Lo))) eq_refl _ (third_lined k ltac:(lia)) Marks).
 exact (conj (quick_scale 1) (conj (kap_all k 2 ltac:(lia))
   (toll_ratio (PL k 3) (regPL k 3 ltac:(lia))))).
Qed.
Lemma ready_higher k z r a m :
 let d:=profile k z in let u:=limitAt d r m in
 4<=k -> k=z+a+6 -> rowFacts k z r a ->
 readyRow d r (3+z) u m.
Proof.
 intros d u K E H J.
 destruct (profiles k z K ltac:(lia)) as (D & R & _ & _ & Digit).
 pose proof (row_positive _ _ _ _ H) as Pos.
 pose proof (proj2 (proj2 H)) as Low.
 refine (ready_marked d r (3+z) u m (conj D (conj (proj1 R) (conj Pos Low))) _
   (proj1 (broad_profile k z K ltac:(lia))) (profiles_lined k z K ltac:(lia)) _ J).
 - replace (3+z) with (S (S (S z))) by lia. reflexivity.
 - apply (marked_later d r u D);[rewrite Z.add_comm;exact Digit|].
   exact (price_aligned k z a r m K E H J).
Qed.
End lin3e729_ready.

Module lin3e767_fund.
Import lin3e41_tow lin3e570_row lin3e525_tick lin3e288_reserve lin3e565_seed lin3e565_tail lin3e729_caller lin3e566_stream.
Definition slotFee d r y :=
 let h:=thirdLength y in let v:=thirdDate h in
 hold (dP d) (rowGap d r h) (rowPrice d r v).
Local Opaque lin3e570_row.rowPrice.
Lemma phase_one d r y :
 y=S (thirdDate (thirdLength y)) ->
 returnFields d r y=(S (thirdDate (thirdLength y)/2),sixGap (dP d),Some (slotFee d r y),None).
Proof.
 intro H. unfold returnFields. cbv zeta.
 replace (y-thirdDate (thirdLength y)) with 1 by lia. reflexivity.
Qed.
Local Transparent lin3e570_row.rowPrice.
End lin3e767_fund.

Module lin3e736_profile.
Import Individual62 lin3r_rules lin3e20_zone lin3e38_lvl lin3e725_tag lin3e735_plain lin3e584_row lin3e648_wide lin3e644_row.
Local Opaque profile.
Lemma profile_plain k z a r :
 6<=k -> z<=k -> rowFacts k z r a ->
 plainRow (profile k z) r.
Proof.
 intros K Z0 F. destruct (profiles k z (lin3r_rules.le_4_6 _ K) Z0) as (D & R & _).
 pose proof (row_positive _ _ _ _ F) as Pos.
 pose proof (proj2 (proj2 F)) as Low.
 split;[exact (conj D (conj (proj1 R) (conj Pos Low)))|].
 split;[|exact (tier_residue k (S (rowIndex z)) (lin3r_rules.le_4_6 _ K))].
 change (Pnx (PL k (S (rowIndex z))) mod 4=0).
 apply Nat.mod_divide;[lia|]. exists (PL k (S (rowIndex z))+2). unfold Pnx. lia.
Qed.
End lin3e736_profile.

Module lin3f59_rows.
(* Facts through the first date. The choice of a later deadline is independent. *)
Import Individual62 lin3e41_tow lin3e42_fast lin3e570_row lin3e584_plan lin3e584_row lin3e687_link lin3e648_mark lin3e653_find lin3e725_tag lin3e736_profile
 lin3e762_edge.
Definition basicRow d r u : Prop :=
 RegA (dP d) /\ plainRow d r /\ forall i,i<u -> rowFund d r i.
Theorem profile_basic k z m :
 4<=k -> z+6<=k -> basicRow (profile k z) (amount k z) (limitAt (profile k z) (amount k z) m).
Proof.
 intros K Z0. pose proof (row_facts k z (k-z-6) ltac:(lia)) as F.
 split;[exact (proj1 (both_regular k z K))|].
 split;[exact (profile_plain k z _ _ ltac:(lia) ltac:(lia) F)|].
 intros i I.
 refine (row_fund k z _ _ ltac:(lia) ltac:(lia) F i i (conj (proj2 (proj2 F)) _) (le_n _)).
 exact (proj2 (proj2 (limit_spec (profile k z) (amount k z) m)) i I).
Qed.
End lin3f59_rows.

Module lin3e736_bare.
Import Individual62 lin3e20_zone lin3e42_fast lin3e105_skel lin3e714_train lin3e41_tow lin3e565_pass lin3e570_row lin3e570_slots lin3e722_price lin3e724_tok
 lin3e715_saved.
Local Opaque rowPrice.
Lemma gap_reserve d r h :
 let P:=dP d in
 RegA P -> P mod 4=0 ->
 (forall i,h<i<h+4 -> earlyPrice P (rowPrice d r i)) ->
 taggedGap (Pnx P) (keptAt d r h).
Proof.
 intros P R D Pay.
 pose proof (returned_band P _ _ _ R D (Pay (S h) ltac:(lia))
   (Pay (S (S h)) ltac:(lia)) (Pay (h+3) ltac:(lia))) as [B M].
 unfold keptAt,feeAt,returnGap. fold P.
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;pose proof (proj1 (proj1 R));lia)).
 split;[unfold ranged;lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z. lia.
Qed.
End lin3e736_bare.

Module lin3f54_fee.
Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e227_upper lin3e525_tick lin3b1_jump lin3e714_train lin3e715_saved lin3e105_skel lin3e93_sweep lin3f27_link
 lin3f31_pair lin3e38_sz lin3e297_threshold lin3e288_reserve.
Local Opaque p4.
Lemma cost_band P : RegSz P -> (0<=KR P+tollL P<=64*p4 P /\ (KR P+tollL P) mod 4=0)%Z.
Proof.
 intro R. pose proof (costs_positive P R) as [A B].
 pose proof (KR_R P R) as K. pose proof (UK_R P R) as U. pose proof (L_A P R) as L.
 unfold tollL. rewrite p4_eq. split;[lia|]. rewrite K,U.
 replace (24*Z.of_N (LpN P)-9*Z.of_nat P-4+(8*Z.of_N (LpN P)-3*Z.of_nat P-4))%Z
  with (4*(8*Z.of_N (LpN P)-3*Z.of_nat P-2))%Z by ring.
 rewrite Z.mul_comm. apply Z_mod_mult.
Qed.
Lemma next_scale P : (4096*p4 P<=p4 (Pnx P))%Z.
Proof.
 pose proof (p4_le (P+6) (Pnx P) ltac:(unfold Pnx;lia)) as H.
 rewrite !p4_eq in *. rewrite Nat2Z.inj_add,Z.pow_add_r in H by lia.
 change (4^Z.of_nat 6)%Z with 4096%Z in H. lia.
Qed.
Lemma hold_value P G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z ->
 (Z.of_N (hold P G a)=Z.of_N G-4+4*a-(KR P+tollL P) /\
  Z.of_N G-4-64*p4 P<=Z.of_N (hold P G a)<=Z.of_N G)%Z.
Proof.
 intros R [[Lo Hi] _] A0 A1. destruct (cost_band P R) as [[C0 C1] _].
 pose proof (next_scale P) as S4.
 pose proof (KR_R P R) as K. pose proof (L_A P R) as L. pose proof (n_A P R) as N.
 pose proof (costs_positive P R) as [_ T0].
 unfold hold,gz. rewrite Z2N.id by lia. rewrite p4_eq in *. split;lia.
Qed.
Theorem hold_fee P G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z ->
 lin3i42_link.feeRange P (hold P G a) /\ rN (hold P G a)=3.
Proof.
 intros R T A0 A1. destruct (hold_value P G a R T A0 A1) as [E [Lo Hi]].
 destruct T as [[G0 G1] Gr]. destruct (cost_band P R) as [_ Cm].
 pose proof (next_scale P) as S4. pose proof (proj1 R) as L976.
 pose proof (big_price P ltac:(lia)) as B.
 split.
 - unfold lin3i42_link.feeRange. lia.
 - apply Nat2Z.inj. unfold rN in *. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z.
   apply (f_equal Z.of_nat) in Gr. rewrite N_nat_Z,N2Z.inj_mod in Gr. change (Z.of_N 4) with 4%Z in Gr.
   rewrite E. change (Z.of_nat 3) with 3%Z in *.
   replace (Z.of_N G-4+4*a-(KR P+tollL P))%Z with (Z.of_N G+(-(KR P+tollL P))+(a-1)*4)%Z by ring.
   rewrite Z_mod_plus_full. rewrite Z.add_mod,Gr by lia.
   rewrite (Z.mod_opp_l_z _ 4) by (lia||exact Cm). reflexivity.
Qed.

(* A held price is enough for every one-fee slot, including the root. *)
Lemma held_slot P n G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z ->
 let v:=(n,sixGap P,Some (hold P G a),None) in
 lin3i42_link.botOKG P (FE,3) v /\ lin3i42_link.botG (FE,3) v=(FV,3).
Proof.
 intros R T A0 A1 v. destruct (hold_fee P G a R T A0 A1) as (Fee & Res).
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|exact Fee].
 - cbn [v lin3i42_link.botG fst snd]. rewrite Res. reflexivity.
Qed.
End lin3f54_fee.

Module lin3i43_root.
Import Znumtheory Zpow_facts lin3e9_unit lin3e41_tow.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Lemma pos_wide (d:ldat) (r:Z) u : 2<=u -> (valueAt d r u 0<=APz (dP d))%Z -> 0<wideMarker d r u.
Proof.
 intros U F. unfold lin3e659_bound.wideMarker.
 pose proof (lin3e653_find.boundary_spec (fun i=>(valueAt d r u i<=?APz (dP d))%Z) (u/2)) as H.
 cbv beta zeta in H. destruct H as (_ & E & _). revert E.
 generalize (lin3e653_find.boundary_at (fun i=>(valueAt d r u i<=?APz (dP d))%Z) (u/2)).
 intros b E. destruct b as [|b];[|clear;lia].
 exfalso. destruct E as [E|E].
 - assert (1<=u/2) by (apply Nat.div_le_lower_bound;clear - U;lia). clear - E H. lia.
 - apply Z.leb_gt in E. clear - E F. lia.
Qed.
End lin3i43_root.

Module lin3i12_rows.
Import lin3e565_seed lin3e736_bare lin3e41_tow lin3e42_fast lin3e715_saved lin3e38_lvl lin3e20_zone lin3e570_row lin3e729_caller lin3e722_price lin3e570_block
 lin3e566_core lin3e566_stream.
Local Opaque rowPrice returnFields.
Theorem none_bottom d r j :
 let P:=dP d in
 RegA P -> P mod 4=0 -> (2<=dlam d)%Z ->
 (forall i,1<=i<thirdDate j -> earlyPrice P (rowPrice d r i)) ->
 returnFields d r (thirdDate j)=(thirdDate j/2,rowGap d r j,None,None) /\ taggedGap (Pnx P) (rowGap d r j).
Proof.
 intros P R D Lm Pay. split;[exact (lin3i09_fee.fields_none d r j)|].
 rewrite <-(kept_gap d r j Lm).
 apply (lin3e736_bare.gap_reserve d r (localDate j) R D).
 intros i I. apply Pay. unfold localDate,thirdDate in *. lia.
Qed.
End lin3i12_rows.

Module lin3h78_wide.
Import Znumtheory Zpow_facts lin3d25_window lin3e9_unit lin3b1_jump lin3e227_upper lin3e38_lvl lin3e38_sz lin3h36_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma toll_form n : RegSz n -> 3*tollL n=32*4^Z.of_nat n-9*Z.of_nat n-20.
Proof.
 intro R. unfold tollL. pose proof (lin3e38_sz.UK_R n R) as U. pose proof (lin3e38_sz.L_A n R) as A.
 revert U A. generalize (lin3d25_window.UoN n) (lin3s6_kd.KdC n) (Z.of_N (LpN n)) (4^Z.of_nat n). intros. lia.
Qed.
Lemma ap_form n : RegSz n -> AP n=8*4^Z.of_nat n-3*Z.of_nat n-12.
Proof.
 intro R. rewrite (lin3e127_toti.AP_R n R). pose proof (lin3e38_sz.L_A n R) as A.
 revert A. generalize (Z.of_N (LpN n)) (4^Z.of_nat n). intros. lia.
Qed.
Lemma rapid_e4 ka w : (3<=ka)%nat -> lin3e318_three.rapid (e4 ka w).
Proof.
 intro K. exact (conj (lin3e658_general.quick_scale 1) (conj (lin3e305_room.kap_all ka 2 K)
   (lin3e318_ratio.toll_ratio (PL ka 3) (lin3e38_lvl.regPL ka 3 K)))).
Qed.
End lin3h78_wide.

Module lin3ex6u_c_h22_general.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3e41_tow lin3e503_direct lin3e40_l3 lin3e41_fin lin3e39_inst lin3e514_deficit
 lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K due lam3 kap3K.
Section Line.
Context {LINE_ : Line}.
Definition goodValue ka (U:nat) v := exists c,
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) /\
 wt 0<=c<=wt U /\ lin3x17_row.occurs c.
Theorem value_tests_at ka U v : (5<=ka)%nat -> rootLimit ka (4*U+24) ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) -> goodValue ka U v ->
 lo3K ka<=v<=M3K ka /\ lin3e15_ucls.LandG (lin3e15_inst.ucz3 lin3k_phi.pA) (upstairs ka) (Z.to_N v) /\
 merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v.
Proof.
 intros K H Hd (c & E & C & Q).
 pose proof (lin3ex6u_c_h22_values.value_band_at ka U v c ltac:(lia) H E C) as Band.
 destruct (lin3x17_row.value_any ka v c ltac:(lia) E Q Band) as [Land Merge].
 split;[exact Band|]. split;[exact Land|exact Merge].
Qed.
Lemma amount_good ka U u : (5<=ka)%nat -> (u<=U)%nat -> rootLimit ka (4*S (S u)+3) ->
 goodValue ka U (amountAt ka u).
Proof.
 intros K HU L. exists (wt u). split;[exact (lin3ex6u_c_h22_values.amount_value ka u K L)|].
 split;[split;apply wt_mono;lia|exact (lin3x17_row.occurs_wt u)].
Qed.
End Line.
End lin3ex6u_c_h22_general.

Module lin3v10_slot.
Import Individual62 lin3e223_place lin3e257_measured lin3e525_tick lin3e720_land lin3e722_price lin3e724_origin lin3e551_gap lin3e668_law
 lin3e257_forget lin3e257_gate lin3e42_fast lin3e548_cut lin3e288_reserve lin3e504_hist lin3e549_second lin3e259_index.
Lemma slots_one k C : 12<=C -> C mod 4=1 ->
 let u:=S (finalCall C) in let v:=launch u in let d:=lowD k 3 in let n:=markerAt 2 v in
 slots k C=(S n,sixGap (upperP k),
   Some (hold (upperP k) (Z.to_N (normalGap k u)) (outR d (lin3e504_hist.due k v) n)),None).
Proof.
 intros L M u v d n. unfold slots. cbv zeta. rewrite (tail_phase C L),M. fold u v d n.
 change (atR d 1 (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None)))
  with (moveR d (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None))).
 unfold moveR. cbn [fst snd]. reflexivity.
Qed.
Theorem root_slots_one k C :
 4<=k -> firstOver k C -> 12<=C -> C mod 4=1 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)=(lin3f27_link.FV,3).
Proof.
 intros K F L M. rewrite (slots_one k C L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+1=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 pose proof (regA_PL k 1 ltac:(lia)) as R.
 assert (E:earlyPrice (upperP k) (outR (lowD k 3) (lin3e504_hist.due k v) (markerAt 2 v))).
 { exact (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)). }
 pose proof (return_price k C u K F (proj2 V)) as Rt.
 pose proof (lin3i20_kinds.rich_tagged _ _ Rt) as T.
 destruct E as (X0 & X1 & _).
 exact (lin3f54_fee.held_slot (upperP k) _ _ _ (proj1 R) T X0 X1).
Qed.
End lin3v10_slot.

Module lin3x05_slot.
Import Individual62 lin3e20_zone lin3e223_place lin3e257_measured lin3e525_tick lin3e27_geo lin3e93_sweep lin3e720_land lin3e722_price lin3e724_origin
 lin3e735_fee lin3e551_gap lin3e668_law lin3e257_gate lin3e505_pay lin3e548_cut lin3e288_reserve lin3e504_hist lin3e549_second lin3e259_index
 lin3v10_slot lin3i09_slots.
Local Opaque lam2.
Lemma launch_one C : 12<=C -> C mod 4=1 -> C=S (launch (S (finalCall C))).
Proof.
 intros L M. unfold launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Lemma final_same C : 12<=C -> C mod 4<>3 -> finalCall (S C)=finalCall C.
Proof.
 intros L M. unfold finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)). pose proof (Nat.div_mod (S C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S C-12) 4 ltac:(lia)). lia.
Qed.
Lemma final_next C : 12<=C -> C mod 4=3 -> finalCall (S C)=S (finalCall C).
Proof.
 intros L M. unfold finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)). pose proof (Nat.div_mod (S C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S C-12) 4 ltac:(lia)). lia.
Qed.
Lemma mod_next C a : C mod 4=a -> a<3 -> S C mod 4=S a.
Proof.
 intros M A. pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.div_mod (S C) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S C) 4 ltac:(lia)). lia.
Qed.
Lemma mark_odd C : C mod 2=1 -> markerAt 2 (S C)=markerAt 2 C.
Proof.
 intro M. unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)).
 pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S C+1) 2 ltac:(lia)). lia.
Qed.
Theorem slots_step k C :
 let P:=upperP k in let x:=exitPay k C (markerAt 2 C) in
 4<=k -> firstOver k C -> 12<=C -> C mod 4=1 ->
 exists G a,rich P G /\ (0<=a)%Z /\
  slots k C=(markerAt 2 C,sixGap P,Some (hold P G a),None) /\
  slots k (S C)=(markerAt 2 (S C),middleFee P x,None,Some (save P G a x)).
Proof.
 intros P x K F L M. pose proof (launch_one C L M) as E.
 assert (O2:C mod 2=1).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia. }
 rewrite (mark_odd C O2).
 pose proof (slots_one k C L M) as S1.
 pose proof (slots_two k (S C) ltac:(lia) (mod_next C 1 M ltac:(lia))) as S2.
 rewrite (final_same C L ltac:(lia)) in S2. cbv zeta in S1,S2.
 set (u:=S (finalCall C)) in *. set (v:=launch u) in *.
 assert (U:4*u+7<C) by (rewrite E;unfold v,launch;lia).
 assert (J:S (markerAt 2 v)=markerAt 2 C).
 { rewrite E. unfold markerAt,v,launch.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 assert (X:outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v))=x).
 { change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)).
   rewrite J. unfold x,lin3h15_e505_pay.exitPay. rewrite E at 2. reflexivity. }
 rewrite X,J in S2. rewrite J in S1.
 exists (Z.to_N (normalGap k u)),(outR (lowD k 3) (lin3e504_hist.due k v) (markerAt 2 v)).
 pose proof (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)) as (A0 & _).
 split;[|split;[exact A0|split;[exact S1|exact S2]]].
 pose proof (return_price k C u K F U) as ((Lo & _) & _).
 unfold rich. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k)));lia).
 refine (Z.le_trans _ _ _ _ Lo).
 fold P. unfold Pnx. rewrite !p4_eq.
 replace (Z.of_nat (4*P+8))%Z with (Z.of_nat P+Z.of_nat P+(2*Z.of_nat P+8))%Z by lia.
 rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 replace (2*Z.of_nat P)%Z with (Z.of_nat P+Z.of_nat P)%Z by lia. rewrite Z.pow_add_r by lia.
 change (4^8)%Z with 65536%Z. nia.
Qed.
End lin3x05_slot.

Module lin3e601_four.
Import Individual62 lin3e550_first lin3e572_real lin3e573_guard lin3e583_depth lin3e596_link lin3e596_reserve lin3e578_four lin3e597_link lin3e597_cut.
Definition startRows k x y d :=
 match d with 0=>secondData k x | 1=>thirdData k x | _=>fourthData k y end.
Theorem first_links k x y I :
 6<=k -> firstPrice k x -> thirdLimit k x y -> nextHeight k+3<=I ->
 forall l,l<2 -> routeLink I (startRows k x y l) (startRows k x y (S l)).
Proof.
 intros K X Y A [|[|l]] L.
 - pose proof (proj2 (reserve_prices k)).
   exact (regular_link k x I K X ltac:(lia)).
 - exact (regular_third_link k x y I K X Y A).
 - lia.
Qed.
End lin3e601_four.
