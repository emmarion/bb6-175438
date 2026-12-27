(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import c3_to_d28_climb c6_to_m1_ucert d26_to_e65_const e101_to_e121_lev e105_to_e107_skel e111_to_e612_bound e12_to_e17_bval
 e131_to_e197_turn e197_bounds_to_dash e197_to_e213_contact e22_to_e55_even e25_to_e74_c0 e30_to_e40_chk e48_to_e88_norm e50_to_e87_run e56_to_e57_ev
 e67_to_e72_word e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq e77_to_perf_ta e84_to_zq_form e93_to_e612_life.
From L3 Require lin3e213_train.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e105_tw.
Import List lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e50_sweep lin3e82_word lin3e93_sweep.
Definition sOf (h : nat) (P : nat) (Z : list ps) : N := if (h =? 1)%nat then (idx Z + 1)%N else (idx Z + LpN P + 1)%N.
Lemma endV h Z P l n r : okG Z -> length Z = P -> (h <= 1)%nat ->
  cfgK KV [h] Z l n r = rden (FVO P, sOf h P Z, N.of_nat n) l r.
Proof.
  intros HZ HL Hh. destruct (okG_blk Z HZ) as (_ & Hlt & HB). rewrite HL in Hlt, HB.
  unfold cfgK, rden, sOf. cbn [isV rin tin kT phiFN]. unfold phiVON, phiVO_hwN. rewrite Nat2N.id.
  destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb].
  - replace (idx Z + LpN P + 1 =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
    replace (idx Z + LpN P + 1 <=? LpN P)%N with false by (symmetry; apply N.leb_gt; lia).
    cbn [fst snd]. rewrite blkFast_eq. replace (idx Z + LpN P + 1 - LpN P - 1)%N with (idx Z) by lia. rewrite HB. reflexivity.
  - replace (idx Z + 1 =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
    replace (idx Z + 1 <=? LpN P)%N with true by (symmetry; apply N.leb_le; lia).
    cbn [fst snd]. rewrite blkFast_eq. replace (idx Z + 1 - 1)%N with (idx Z) by lia. rewrite HB. reflexivity.
Qed.
Lemma LpN3 P : (3 * Z.of_N (LpN P) + 1 = 4 ^ Z.of_nat (S P))%Z.
Proof.
  induction P as [|P IH]; [reflexivity|]. cbn [LpN].
  replace (Z.of_nat (S (S P))) with (Z.succ (Z.of_nat (S P))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma sOf_lb h Z P : okG Z -> length Z = P -> (h <= 1)%nat ->
  (Eh [h] Z + 4 ^ Z.of_nat (S P) - 1 <= 3 * Z.of_N (sOf h P Z))%Z /\ (sOf h P Z <= 2 * LpN P)%N.
Proof.
  intros HZ HL Hh. destruct (okG_blk Z HZ) as (Hf & Hlt & _). rewrite HL in Hlt.
  pose proof (idx3 Z Hf) as E3. rewrite Ew_Ev, HL in E3. pose proof (LpN3 P) as L3.
  unfold Eh, sOf, hv. rewrite HL. destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb]; split; lia.
Qed.
End lin3e105_tw.

Module lin3e197_guard.
Import lin3k_phi lin3d27_death lin3e35_kap lin3e84_seq lin3e96_ind lin3e137_cnt lin3b1_jump lin3e93_sweep lin3e197_turn lin3e197_dash lin3e197_span
 lin3e72_ind lin3e69_lci lin3e65_const lin3e91_chain lin3e121_lev lin3e79_room lin3e22_chk lin3e69_step.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma threshold_positive n : 0 <= thrD n.
Proof.
 pose proof (thr_ge n). pose proof (thrD_ge n).
 assert (J : 0 <= tAS n).
 { unfold tAS. destruct (Nat.even n) eqn:E.
   - destruct (lin3e72_join.memo_seq_closed n) as (_ & V & K & _).
     pose proof (tA_lb (S n) _ ltac:(lia) V K). nia.
   - exact (tA_pos _ 0%N E). }
 unfold cFS,LN_,aL in *. rewrite LpN_eq in *.
 pose proof (lin3e137_cnt.pow4_lin (S (lin3e56_memo.lp (seqL (S n))))).
 pose proof (Lp_Z (lin3e56_memo.lp (seqL (S n)))). lia.
Qed.
Definition minGap n :=
 let p := P0K (S (S n)+2) in
 10 * Z.of_nat (Lp p) - 4 - lin3d25_comp.Uout p - Kd p.
Lemma regular_gap n a : thrD n <= Z.of_N a ->
 let p := P0K (S (S n)+2) in
 gfar (S n) (Fb0of n a) - 4 - lin3d25_comp.Uout p - Kd p =
 minGap n + (Z.of_N a - thrD n).
Proof.
 intro H. pose proof (proj1 (reg_prem n a H)) as D.
 unfold gfar,Fb0of, gK,thrD,roomNeed,minGap. cbv zeta.
 rewrite Z2N.id by lia. rewrite LpN_eq. lia.
Qed.
Lemma range0 n : let p := P0K (S (S n)+2) in 0 <= minGap n <= 10*Z.of_nat (Lp p).
Proof.
 intros p. pose proof (Kd_nonneg p) as K.
 pose proof (KdU_bnd p ltac:(unfold p,P0K;lia)) as B.
 rewrite LpN_eq in B. unfold minGap. fold p.
 rewrite <- lin3d25_window.UoN_eq. unfold lin3d25_window.UoN.
 rewrite <- lin3d25_window.UoN_eq in B. unfold lin3d25_window.UoN in B. lia.
Qed.
Lemma toll_floor p G : permit p G -> 10*Z.of_nat (Lp p) < toll p G.
Proof.
 intro H. pose proof (wide_floor p G H) as D.
 unfold toll. rewrite p4_eq. unfold wide.
 replace (S (2*p+1)) with (S p + S p)%nat by lia.
 rewrite Nat2Z.inj_add, Z.pow_add_r by lia.
 pose proof (Lp_Z p). pose proof (Lp_pos p). nia.
Qed.
End lin3e197_guard.

Module lin3e395_pieces.
Import List lin3b1_jump lin3e105_tw lin3e107_cons lin3e107_cfold lin3e136_gap lin3e105_skel lin3e111_conv lin3e123_tg lin3e51_vseg lin3e106_cons
 lin3e216_room lin3e38_lvk lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma linear_p4 P : (5<=P)%nat -> 100*Z.of_nat P<=p4 P.
Proof. intro H. rewrite p4_eq. exact (lin3e38_lvk.p4_lin _ H). Qed.
Lemma gap_size P g r a b : b<=2*Z.of_nat P ->
 inGZ g (r,2^a,2^b) -> Z.of_N g<=p4 P.
Proof.
 intros K [_ [_ H]]. refine (Z.le_trans _ _ _ H _).
 rewrite p4_eq. replace 4 with (2^2) by reflexivity.
 rewrite <-Z.pow_mul_r by lia. destruct (Z_lt_ge_dec b 0).
 - rewrite Z.pow_neg_r by lia. apply Z.pow_nonneg;lia.
 - apply Z.pow_le_mono_r;lia.
Qed.
Lemma train_bound q n :
 Z.of_nat (tlenN (dsegN q n))<=4*Z.of_nat n+3*p4 (q+n).
Proof.
 induction n as [|n IH].
 - cbn [tlenN dsegN]. pose proof (p4_pos (q+0)). lia.
 - cbn [dsegN tlenN]. rewrite Nat.add_succ_r,lin3e0_fastphi.LpF_eq,p4S'.
   pose proof (LpN3 (q+n)) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (p4_pos (q+n)). lia.
Qed.
Lemma tlen_join a b : tlenN (a++b)=(tlenN a+tlenN b)%nat.
Proof. induction a;cbn [app tlenN];lia. Qed.
Lemma train_size P q n : (5<=P)%nat -> (q+n<=P)%nat ->
 Z.of_nat (tlenN (dsegN q n)) <= 4*p4 P.
Proof.
 intros H B. pose proof (train_bound q n). pose proof (compare_p4 _ _ B).
 pose proof (linear_p4 _ H). lia.
Qed.
Lemma frozen_size P q g : (5<=P)%nat -> (q<=P)%nat -> Z.of_N g<=p4 P ->
 Z.of_nat (length (fzBL q (N.to_nat g)))<=32*p4 P.
Proof.
 intros H B G. unfold fzBL. rewrite !length_app, !len_p1, flat_len.
 pose proof (rl_fz q). pose proof (p4_Lp q) as E. rewrite p4S' in E.
 pose proof (compare_p4 _ _ B). pose proof (linear_p4 _ H). lia.
Qed.
End lin3e395_pieces.

Module lin3e395_entry.
Import lin3e35_kap lin3e136_gap lin3e91_chain lin3e197_guard lin3e91_sweep lin3e213_train lin3e395_pieces lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma bounded_death m p c gd :
 (5<=p)%nat -> (P0K (S (S m)+2)<=p)%nat ->
 Z.of_nat gd=minGap m+(Z.of_N (aO 1 c)-thrD m) ->
 Z.of_N (aO 1 c)<=p4 p -> Z.of_nat gd<=p4 (p+2).
Proof.
 intros L H Eq B.
 pose proof (proj2 (range0 m)) as T. pose proof (threshold_positive m).
 pose proof (p4_Lp (P0K (S (S m)+2))) as F. rewrite fourS in F.
 pose proof (compare_p4 _ _ H). pose proof (linear_p4 p L).
 replace (p+2)%nat with (S (S p)) by lia. rewrite !fourS. lia.
Qed.
Definition ceiling6 := p4 (N.to_nat 16411559+9+2).
Local Opaque p4 minGap thrD.
End lin3e395_entry.

Module lin3e608_balance.
Import lin3e105_tw lin3e107_cfold lin3e136_dv lin3e82_word lin3e15_psi lin3e17_any lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cancel_head h W P :
 okG W -> length W=P -> (h<=1)%nat -> (2<=P)%nat ->
 4+3*Z.of_N (sOf h P W)-Z.of_nat (cl KV [h] W)-Eh [h] W =
 p4 (S P)-4*Z.of_nat P-1.
Proof.
 intros A L H B. destruct (okG_blk W A) as (F & _).
 pose proof (idx3 W F) as X. rewrite Ew_Ev,L in X.
 pose proof (LpN3 P). rewrite cl_V by
  (try (cbn [hok];apply Nat.leb_le;lia);intro J;rewrite J in L;cbn in L;lia).
 change (hc [h]) with (3+h)%nat.
 unfold Eh,sOf,hv. rewrite p4_eq,L.
 destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb];lia.
Qed.
End lin3e608_balance.
