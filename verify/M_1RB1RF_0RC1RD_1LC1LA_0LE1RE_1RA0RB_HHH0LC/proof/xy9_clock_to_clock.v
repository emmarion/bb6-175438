(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require Import e110_to_h08_path e20_to_ex5_tie e252_to_e391_range e309_factors_to_numbers e30_to_e40_chk e343_to_e695_law e38_to_e579_speed
 e39_to_w08_pow e491_to_e706_join e516_to_e715_compare e585_to_e684_depth e697_to_h22_four e725_space_to_space e774_to_xf2_cut e83_to_e89_tokj
 exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid exw_to_xz3_num f17_to_h93_rows x06_to_xy2_step x12_to_yb7_date xs7_to_xw4_visit xw5_to_yb1_own
 xw9_base_to_base xw9_eight_to_top.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xy9_top.
(* The line's top dates hold at every level k >= 9 (k any residue; m = the root's last call lin3yb1_own.rootM k).
   The line's masses are massR / 16336 (lin3yb1_date): lighter rows, so NatLowL follows from lin3xw9_top.natlow (low_natural). NatUpL needs the row at
   depth 3 over its ceiling at 3364 with the mass divided by 16336: lin3xw9_num's induction with 2^20 more (t_all20, base20: 463 bits to spare). top_line
   : topDatesL k (rootM k). *)
(* Depth 3 with 2^20 to spare *)
Import lin3e39_inst lin3xw9_num lin3xw9_base.
Local Open Scope Z_scope.
Local Notation KL := lin3w11_mass.KL.
Local Notation cR := lin3w11_mass.cR.
Local Notation KLO2 := lin3h87_block.KLO2.
Local Notation pK := lin3e83_law.pK.
Local Notation PL := lin3e38_lvl.PL.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation massR := lin3w11_mass.massR.
Local Notation threshold := lin3e304_many.threshold.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Opaque lamT kapT.
Definition TC (j:nat) : Z := 16*(lamT (S j)*cR j*2^pK (j+8))*(2^20*2^(2*Z.of_nat j)).
Theorem t_base20 (h B q r:nat) (b:Z) : h=(B*q+r)%nat -> 0<=b -> 2^b<=(lamT 2-1)^Z.of_nat B ->
 2*Z.of_nat (h/2)+b*Z.of_nat q<=74+pK 9 -> 16*lamT 2*2^(74+pK 9-(2*Z.of_nat (h/2)+b*Z.of_nat q))<=(lamT 2-1)^Z.of_nat r*KL 9 1 -> TC 1<=TB h 1.
Proof.
 intros Eh b0 HB M Fin. unfold TC,lin3xw9_num.TB. change (1+8)%nat with 9%nat. unfold lin3w11_mass.cR. change (36+16*Z.of_nat 1) with 52. change (2*Z.of_nat 1) with 2.
 pose proof (lin3e40_w4.lamT_ge 2) as L2. pose proof (lin3xw9_num.kl_pos' 9 1) as K0. pose proof (Zle_0_nat (lin3e35_kap.P0K 9)) as P0. change (Z.of_nat (lin3e35_kap.P0K 9)) with (pK 9) in P0.
 revert M Fin P0. generalize (pK 9) as p9. intros p9 M Fin P0.
 set (m:=2*Z.of_nat (h/2)+b*Z.of_nat q) in *. set (x:=lamT 2) in *. set (K:=KL 9 1) in *.
 apply Z.le_trans with (16*x*2^(74+p9-m)*2^m).
 - replace (16*x*2^(74+p9-m)*2^m) with (16*x*(2^(74+p9-m)*2^m)) by ring. rewrite <-two_split by (clear - L2 M b0 m x; lia). replace (16*(x*2^52*2^p9)*(2^20*2^2)) with (16*x*(2^52*2^p9*(2^20*2^2))) by ring. rewrite <-!Z.pow_add_r by (first [clear - P0; lia | clear; lia | lia]).
   apply Z.eq_le_incl. f_equal. f_equal. (clear; lia).
 - apply Z.le_trans with ((x-1)^Z.of_nat r*K*2^m);[apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;(clear; lia)|exact Fin]|].
   apply Z.le_trans with (4^Z.of_nat (h/2)*(2^(b*Z.of_nat q)*(x-1)^Z.of_nat r)*K).
   + apply Z.eq_le_incl. unfold m. rewrite (four_two (Z.of_nat (h/2))) by (clear; lia). rewrite Z.pow_add_r by (clear - L2 M P0 b0 m x; nia). ring.
   + apply Z.mul_le_mono_nonneg_r;[(clear - K K0; lia)|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;(clear; lia)|]. rewrite Eh. apply blk_dn;[(clear - L2 x; lia)|(clear - b0; lia)|exact HB].
Qed.
Lemma base20 : TC 1<=TB 3364 1.
Proof. apply (t_base20 3364 16 210 4 9533);[reflexivity|(clear; lia)|exact lam2_blk|apply Z.leb_le;vm_compute;reflexivity|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Lemma key_more F c1 R C E : 0<=F -> 0<=c1 -> 0<=R -> 0<=C -> 0<=E -> F*c1*R*2^16*C^3*E^3<=F*c1*R*2^16*C^3*(2^20*E)^3.
Proof.
 intros f c r c' e. apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia|]. apply Z.pow_le_mono_l. split;[exact e|]. change (2^20) with 1048576. lia.
Qed.
Theorem t_all_gen (h:nat) : t_cond h -> TC 1<=TB h 1 -> forall j,(1<=j)%nat -> TC j<=TB h j.
Proof.
 intros Cd B1 j J. destruct j as [|j];[lia|]. clear J. induction j as [|j IH];[exact B1|].
 assert (EA:TC (S (S j))=16*(lamT (S (S (S j)))*(2^16*cR (S j))*2^pK (S (S j+8)))*(4*(2^20*2^(2*Z.of_nat (S j))))).
 { unfold TC. rewrite cR_S. replace (2*Z.of_nat (S (S j))) with (2+2*Z.of_nat (S j)) by lia. rewrite (Z.pow_add_r 2 2) by lia. change (2^2) with 4.
   change (S (S j)+8)%nat with (S (S j+8)). generalize (lamT (S (S (S j)))) (cR (S j)) (2^pK (S (S j+8))) (2^(2*Z.of_nat (S j))). clear. intros. ring. }
 rewrite EA. clear EA. change (TB h (S (S j))) with (4^Z.of_nat (h/2)*(lamT (S (S (S j)))-1)^Z.of_nat h*KL (S (S j+8)) (S (S j))).
 pose proof (lam_ge (S (S j))) as L. pose proof (lam_ge (S (S (S j)))) as L'. pose proof (lam_ge 1) as L1.
 assert (HP:0<HL) by (vm_compute;reflexivity).
 eapply (t_step_alg (lamT (S (S j))) (lamT (S (S (S j)))) ((lamT (S (S j))-1)^Z.of_nat h) _ (KL ((S j)+8) (S j)) _ (KLO2 ((S j)+8)) (KLO2 (S ((S j)+8))) (2^24*1022*lamT 1^15) (15^(15*Z.of_nat (S j))) (HL^Z.of_nat (S j))
   (2^pK ((S j)+8)) _ _ _ _ ((2^Z.of_nat h)^4)).
 - lia.
 - apply Z.pow_nonneg;lia.
 - apply Z.lt_le_incl,kl_pos'.
 - apply Z.lt_le_incl,kl_pos'.
 - apply klo_pos.
 - apply Z.lt_le_incl,klo_pos.
 - apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
 - apply Z.pow_nonneg;lia.
 - apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;[lia|unfold pK;lia].
 - unfold cR. apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;lia.
 - apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia].
 - apply Z.pow_nonneg. lia.
 - unfold TC,TB in IH. exact IH.
 - apply lam_up.
 - exact (pow_dnZ _ _ (Z.of_nat h) (Zle_0_nat h) L (lam_dn (S (S j)))).
 - exact (kl_four ((S j)+8) (S ((S j)+8)) (S j)).
 - apply klo_S.
 - apply lin3exw_seq.power_step. lia.
 - pose proof (klo_cube ((S j)+8)) as G3. rewrite six_split in G3. change ((2^Z.of_nat 8)^6) with (2^48) in G3. unfold t_cond in Cd.
   refine (Z.le_trans _ _ _ (t_key _ _ _ _ _ _ _ _ (117*KLc) (Z.of_nat (S j)) (two_pos _) (hl_nn _) (Z.lt_le_incl _ _ (klo_pos _)) c1_nn (four_nn _) k117 (cR_form (S j)) (two_sq _)
     (hl_pow _ (Zle_0_nat _)) G3 Cd (Zle_0_nat _)) _).
   apply key_more;[apply Z.pow_nonneg;clear;lia|exact c1_nn|apply Z.pow_nonneg;clear;lia|unfold cR;apply Z.pow_nonneg;clear;lia|apply Z.pow_nonneg;clear;lia].
Qed.
Theorem t_all20 : forall j,(1<=j)%nat -> TC j<=TB 3364 j. Proof. exact (t_all_gen 3364 cond3 base20). Qed.
Theorem mass_top_gen (h k:nat) : (forall j,(1<=j)%nat -> TC j<=TB h j) -> (9<=k)%nat -> 2^20*(16*(lamT (S (k-8))*4^Z.of_nat (PL k (S (S (k-8))))))<=gainAt (lamT (S (k-8))) h (h/2)*massR k (k-8).
Proof.
 intros All K. set (j:=(k-8)%nat). assert (Ek:k=(j+8)%nat) by (unfold j;lia). assert (J:(1<=j)%nat) by lia. pose proof (All j J) as T. rewrite Ek. clearbody j. clear Ek K k. set (k:=(j+8)%nat) in *.
 assert (K7:(7<=k)%nat) by (unfold k;lia).
 pose proof (proj1 (lin3w11_mass.mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k (PeanoNat.Nat.lt_le_incl _ _ K7)))) as B.
 pose proof (lin3w11_rows.gain_nn _ h (h/2) (lin3e40_w4.lamT_ge (S j))) as G. rewrite (lin3w11_mass.size_unit k j).
 pose proof (gain_ge (lamT (S j)) h (h/2) (lin3e40_w4.lamT_ge (S j)) ltac:(apply Nat.Div0.div_le_upper_bound;lia)) as Gg.
 pose proof (kl_pos' k j) as Kp. unfold TC,TB in T. fold k in T.
 assert (H:2^20*(16*(lamT (S j)*cR j*lin3e309_factors.base_power k))<=gainAt (lamT (S j)) h (h/2)*KL k j).
 { rewrite lin3w13_rootg.bp_form. refine (Z.le_trans _ _ _ _ (Z.le_trans _ _ _ T _)).
   - assert (Z1:1<=2^(2*Z.of_nat j)) by (apply (Z.pow_le_mono_r 2 0);lia).
     assert (W:0<=16*(lamT (S j)*cR j*2^pK k)) by (pose proof (lin3e40_w4.lamT_ge (S j));unfold cR;repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;unfold pK;lia).
     revert W Z1. generalize (16*(lamT (S j)*cR j*2^pK k)) (2^(2*Z.of_nat j)). clear. intros. nia.
   - apply Z.mul_le_mono_nonneg_r;[lia|exact Gg]. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A. pose proof (Z.mul_le_mono_nonneg_r _ _ _ (lin3w11_mass.unitR_nn k j) H) as C. refine (Z.le_trans _ _ _ _ A).
 replace (gainAt (lamT (S j)) h (h/2)*(KL k j*lin3w11_mass.unitR k j)) with (gainAt (lamT (S j)) h (h/2)*KL k j*lin3w11_mass.unitR k j) by ring.
 refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) C). ring.
Qed.
(* a threshold is under 2 lambda tops, and positive *)
Lemma thr_range k j : (7<=k)%nat -> 0<threshold k (S j)<=2*(lamT (S j)*4^Z.of_nat (PL k (S (S j)))).
Proof.
 intro K. unfold threshold,lin3e27_geo.vL. cbv zeta. pose proof (lin3exv_rows.kap_small k (S j) (PeanoNat.Nat.lt_le_incl _ _ K)) as Kp. pose proof (lin3w11_mass.lam_big (S j)) as L.
 pose proof (lin3w11_rows.size_ge k j (PeanoNat.Nat.lt_le_incl _ _ K)) as P9. pose proof (lin3xv6_kind.tops _ P9) as T. pose proof (lin3exv_edge.below_small k (S j) (PeanoNat.Nat.lt_le_incl _ _ K)) as Sm. unfold lin3exv_edge.below in Sm.
 pose proof (Zle_0_nat (PL k (S (S j)))) as Q0.
 set (X:=4^Z.of_nat (PL k (S (S j)))) in *. set (Q:=Z.of_nat (PL k (S (S j)))) in *. set (E:=65*4^Z.of_nat (PL k (S j))) in *.
 pose proof (Z.mul_div_le (X-(12*Q+16)) 4 ltac:(lia)) as D1. pose proof (Z.div_pos (X-(12*Q+16)) 4 ltac:(lia) ltac:(lia)) as D0. set (c:=(X-(12*Q+16))/4) in *. clearbody c X Q E.
 revert L Kp Sm T D1 D0 Q0. generalize (lamT (S j)) (kapT k (S j)). clear. intros l kp L Kp Sm T D1 D0 Q0. assert (A:(l-1)*(c+1)<=(l-1)*X) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (B:(l-1)*E<=(l-1)*X) by (apply Z.mul_le_mono_nonneg_l;lia). assert (C:0<(l-1)*(c+1)) by (apply Z.mul_pos_pos;lia). lia.
Qed.
Lemma up_gen (h k:nat) : (forall j,(1<=j)%nat -> TC j<=TB h j) -> (9<=k)%nat -> lin3yb1_date.lOk k (k-8) h=false.
Proof.
 intros All K. destruct (lin3yb1_date.lOk k (k-8) h) eqn:E;[exfalso|reflexivity]. apply lin3yb1_date.ok_mass in E. unfold lin3yb1_date.lG in E.
 pose proof (mass_top_gen h k All K) as M. pose proof (thr_range k (k-8) ltac:(clear - K;lia)) as (T0 & T). revert E M T0 T. generalize (gainAt (lamT (S (k-8))) h (h/2)*massR k (k-8)) (threshold k (S (k-8))) (lamT (S (k-8))*4^Z.of_nat (PL k (S (S (k-8))))). clear.
 change (2^20) with 1048576. intros. lia.
Qed.
Theorem up_line k : (9<=k)%nat -> lin3yb1_date.NatUpL k.
Proof. intro K. exists 3364%nat. split;[apply le_n|exact (up_gen 3364 k t_all20 K)]. Qed.
(* A lighter row is under its ceiling whenever the pinch row is *)
Theorem ok_light k j h : (7<=k)%nat -> (j+4<=k)%nat -> rowPrice (rD k j) (rR k j) h<=lin3e41_tow.dM (rD k j) -> lin3yb1_date.lOk k j h=true.
Proof.
 intros K J H. apply lin3yb1_date.ok_mass. unfold lin3yb1_date.lG. pose proof (thr_range k j K) as (T0 & _).
 pose proof (lin3exv_rows.row_mass_at k j _ _ h (h/2) (lin3xu0_row.row_is k j (PeanoNat.Nat.lt_le_incl _ _ K) J) ltac:(apply Nat.Div0.div_le_upper_bound;lia)) as E. change (lin3e573_order.valueAt (rD k j) (rR k j) h (h/2)) with (rowPrice (rD k j) (rR k j) h) in E.
 rewrite <-E. rewrite (lin3xu0_row.row_ceiling k j (PeanoNat.Nat.lt_le_incl _ _ K)),(lin3xu0_row.row_size k j (PeanoNat.Nat.lt_le_incl _ _ K) J) in H. unfold lin3e586_gain.ceiling in H.
 assert (A:(lamT (S j)-1)*rowPrice (rD k j) (rR k j) h+kapT k (S j)<threshold k (S j)).
 { unfold threshold,lin3e27_geo.vL. cbv zeta. pose proof (lin3w11_mass.lam_big (S j)) as L. revert H L. generalize (lamT (S j)) (kapT k (S j)) (rowPrice (rD k j) (rR k j) h) ((4^Z.of_nat (PL k (S (S j)))-(12*Z.of_nat (PL k (S (S j)))+16))/4). clear. intros l kp p c H L. nia. }
 lia.
Qed.
Lemma dead_line k : (8<=k)%nat -> (lin3xw3_top.Lk (k-5)<=S (lin3yb1_own.rootM k))%nat.
Proof.
 intro K. pose proof (proj1 (lin3xw9_top.top_safe k K)) as D. change (lin3xu0_row.rM k 0) with (S ((lin3e671_law.rootDate k-12)/4))%nat in D. refine (Nat.le_trans _ _ _ D _). apply le_n_S. unfold lin3yb1_own.rootM. apply Nat.Div0.div_le_mono.
 pose proof (lin3h68_root.date_window true k ltac:(lia)) as W. unfold lin3yb1_own.rootC. lia.
Qed.
Theorem low_natural k : (8<=k)%nat -> lin3yb1_date.NatLowL k (lin3yb1_own.rootM k).
Proof.
 intro K. split;[exact (dead_line k K)|]. intros j J h H. exact (ok_light k j h ltac:(lia) ltac:(lia) (proj2 (lin3xw9_top.natlow k K) j J h H)).
Qed.
Theorem top_line k : (9<=k)%nat -> lin3yb1_date.topDatesL k (lin3yb1_own.rootM k).
Proof. intro K. exact (lin3yb1_date.top_of_nat k _ ltac:(lia) (low_natural k ltac:(lia)) (up_line k K)). Qed.
End lin3xy9_top.

Module lin3xy9_clock.
(* One date premise that is true for every row of the line. readyAt k i u : some s with 8k+64+8i <= 8*2^i*s, 2s <= u, 3 <= u (the premises of
   lin3xw7_clock.lean_fast).
   ready_up : a later date keeps it. ready_lean : it gives the four facts of lin3i43_lean.lean_any. ready_age : it bounds the age a <= 4k+20 by the speed
   of the row. line_ready : every row i + 5 <= k of the line has it at its own date, untied or tied, low or not (from the top date alone; top_line for m
   = rootM k). *)
Local Notation lU := lin3yb1_date.lU.
Definition readyAt (k i u:nat) : Prop := exists s,8*k+64+8*i<=8*2^i*s /\ 2*s<=u /\ 3<=u.
Theorem ready_up k i u v : u<=v -> readyAt k i u -> readyAt k i v.
Proof. intros H (s & A & B & C). exists s. lia. Qed.
Theorem ready_lean d r k i u : 7<=k -> i<=k -> lin3e41_tow.dP d=lin3e38_lvl.PL k (S i) -> lin3e41_tow.dlam d=lin3e39_inst.lamT i -> lin3e41_tow.dkap d=lin3e39_inst.kapT k i ->
 lin3e725_tag.plainRow d r -> lin3e318_three.rapid d -> readyAt k i u ->
 lin3f56_lean.clearOK d r u /\ lin3f27_link.paidOK d r u /\ lin3f27_link.midOK d r u /\ lin3f27_link.leanOK d r u.
Proof. intros K I P L Kp A R (s & X & Y & Z). exact (lin3xw7_clock.lean_fast d r k i u s (PeanoNat.Nat.lt_le_incl _ _ K) I P L Kp A R X Y Z). Qed.
Theorem ready_age k i u a : a<=4*k+20 -> readyAt k i u -> S a<=lin3e579_speed.speed i*(u-u/2).
Proof.
 intros A (s & X & Y & _). unfold lin3e579_speed.speed. assert (S1:s<=u-u/2) by (pose proof (Nat.mul_div_le u 2);lia).
 apply (Nat.mul_le_mono_l _ _ (8*2^i)) in S1. lia.
Qed.
Lemma Fl_four e : 52*4^e<=lin3yb1_date.Fl e+3.
Proof. induction e as [|e IH];[cbn;lia|]. cbn [lin3yb1_date.Fl]. rewrite Nat.pow_succ_r'. lia. Qed.
Theorem line_ready k m i : 7<=k -> i+5<=k -> 49<=lU k m (k-5) -> readyAt k (S i) (lU k m i).
Proof.
 intros K I T. pose proof (lin3yb1_date.low_top k m T i I) as L. pose proof (Fl_four (k-5-i)) as F. exists (13*4^(k-5-i)).
 assert (P:1<=4^(k-5-i)) by (pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate));lia).
 split;[exact (lin3xw7_ready.room k i (PeanoNat.Nat.lt_le_incl _ _ K) I)|]. lia.
Qed.
End lin3xy9_clock.
