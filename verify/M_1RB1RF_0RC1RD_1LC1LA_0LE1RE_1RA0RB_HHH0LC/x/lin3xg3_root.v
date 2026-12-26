(* lin3xg3_root (written by work/lin3xg3/gen_lean.py): the lean root test with contact up to 9.9*4^P (lin3w48_c_y01g_num.leanT stops at 9*4^P); lean_keep99: whatever leanT accepts, leanT99 accepts *)
From L3 Require lin3e9_unit lin3e223_place lin3e27_geo lin3e309_factors lin3e38_fin lin3e38_k2 lin3e547_product lin3e547_unit lin3e697_power lin3h17_e546_gate lin3h68_root lin3h78_wide lin3i04_start lin3w08_occ lin3w08_root lin3w13_rootg lin3w22_mid lin3w48_c_y01g_num lin3e221_loop.
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e223_place lin3e309_factors lin3e547_product lin3e547_unit lin3e697_power lin3h68_root lin3w48_pow lin3y01h_cap lin3w48_c_y01g_fast lin3w48_c_y01g_num.
From L3 Require lin3x29_root lin3x11_root.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Local Opaque lin3e671_law.rootDate Z.pow.
Local Opaque startMass limitMass.
Local Notation contactL := lin3w08_occ.contactL.
Theorem below_even99 k a c : (7<=k)%nat -> 0<=c -> 100*(muL lam2*lam2)<=3956*c -> paired^Z.of_nat a*c*startMassL true k<=limitMass k ->
 10*contactL k (2*S a)<=99*root_power k.
Proof.
 intros K C0 Mc H. pose proof (lin3w08_occ.contact_mass k (2*S a) K) as E. rewrite (proj1 (paid_pair (S a))) in E.
 destruct (lin3w08_occ.size_top k K) as [[K0 K1] T]. rewrite lin3w08_occ.limit_form in H. pose proof (start_positive true k ltac:(lia)) as SP.
 assert (P:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (R:0<root_power k) by exact (proj1 (initial_ratio k ltac:(lia))).
 assert (A:100*(paired^Z.of_nat (S a)*startMassL true k)<=3956*(paired^Z.of_nat a*c*startMassL true k)).
 { replace (paired^Z.of_nat (S a)) with (paired^Z.of_nat a*paired) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
   apply (Z.le_trans _ (paired^Z.of_nat a*(3956*c)*startMassL true k)).
   - replace (100*(paired^Z.of_nat a*paired*startMassL true k)) with (paired^Z.of_nat a*(100*paired)*startMassL true k) by (generalize (paired^Z.of_nat a) (startMassL true k) paired;clear;intros;ring).
     apply Z.mul_le_mono_nonneg_r;[clear - SP;lia|]. apply Z.mul_le_mono_nonneg_l;[exact P|]. unfold paired. exact Mc.
   - apply Z.eq_le_incl. generalize (paired^Z.of_nat a) (startMassL true k). clear. intros. ring. }
 rewrite <-E in A. unfold vL in A. revert A H T. generalize (paired^Z.of_nat a*c*startMassL true k).
 generalize (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)). unfold lam2.
 generalize (contactL k (2*S a)) (kap2K k) (M2K k) (root_power k) K0 K1 R. clear. intros x kp M R K0 K1 R0 p P0 w A H T.
 assert (A1:100*(68317413375*x+kp)<=3956*(68317413375*M+kp)) by lia. assert (A2:4*M<=R) by lia. lia.
Qed.
From L3 Require Import lin3e9_unit lin3e35_kap lin3e38_sz lin3e38_lvl lin3e83_law lin3e227_upper lin3e257_measured lin3e573_order lin3e92_crossz lin3h15_e504_hist lin3h17_e546_gate lin3h17_e546_cut lin3w48_c_w11_tests.
(* ceil (100*paired/3956) *)
Definition c99 : Z := 471917994978364576072.
Definition underL (k:nat) (a:Z) : bool := if underRT k a c9 then true else underRT k a c99.
Definition leanT99 (k:nat) (a:Z) : bool :=
 beforeT k a &&& leZ (baseU k ((68317413375*2^70+2^62+1)*8)) (pairD (a+1) (2^38*(lin3i20_start.cL20*4096*Yq k 17 4))) &&& underL k a.
Lemma lean_keep99 k a : leanT k a=true -> leanT99 k a=true.
Proof. unfold leanT,leanT99,underL. rewrite !lazy_and. intros (A & B). rewrite B. exact (conj A eq_refl). Qed.
Lemma toll99 k : (7<=k)%nat -> 99*4^Z.of_nat (upperP k)<10*lin3e227_upper.tollL (upperP k).
Proof.
 intro K. pose proof (regPL k 1 ltac:(clear - K;lia)) as Rg. change (RegSz (upperP k)) in Rg.
 pose proof (lin3h78_wide.toll_form _ Rg) as Tf. pose proof (proj1 Rg) as T5.
 pose proof (lin3e38_lvk.p4_lin (upperP k) ltac:(clear - T5;lia)) as Pl. revert Tf T5 Pl. generalize (upperP k) (lin3e227_upper.tollL (upperP k)).
 intros P tl. generalize (4^Z.of_nat P). clear. intros. lia.
Qed.
Theorem lean_ok99 k a A : (7<=k)%nat -> Z.of_nat a=A -> seedT k=true -> (0<a)%nat -> leanT99 k A=true ->
 (forall Q,(Q<2*S a)%nat -> @lin3h17_e546_gate.rootLimit true k Q) /\ ~ @lin3h17_e546_gate.rootLimit true k (2*S a) /\
 lin3e9_unit.AP (upperP k)<contactL k (2*S a)<lin3e227_upper.tollL (upperP k) /\ 8*4^Z.of_nat (upperP k)<contactL k (2*S a)/\ 10*contactL k (2*S a)<=99*4^Z.of_nat (upperP k).
Proof.
 intros K EA Se A0 T. pose proof (before_ok k a A K EA Se) as BO. pose proof (two_ok0 k a A K EA Se) as TO. pose proof (under_mass k a A K EA Se) as UM. pose proof (cy_nn k Se) as CN.
 unfold leanT99 in T. repeat rewrite lazy_and in T. destruct T as ((B & O) & U). destruct (seed_ok k Se) as (P64 & Y17 & _).
 assert (Hi:8*root_power k<contactL k (2*S a)).
 { apply lin3x11_root.high_contact;[exact K|exact P64|destruct (TO B) as [L|L];[exact L|clear - A0 L;lia]|].
   pose proof (leZ_bounds _ _ _ _ (baseU_ok k ((68317413375*2^70+2^62+1)*8) ltac:(vm_compute;discriminate)) (pairD_ok (A+1) _ ltac:(lia) (Z.mul_nonneg_nonneg (2^38) _ ltac:(vm_compute;discriminate) CN)) O) as H.
   rewrite (proj1 (paid_pair (S a))). replace (Z.of_nat (S a)) with (A+1) by lia. pose proof (base_pos k) as P.
   revert H P. generalize (base_power k) (paired^(A+1)) (lin3i20_start.cL20*4096*Yq k 17 4). clear. intros w p c H P.
   replace (2^38*(p*c)) with (p*(2^38*c)) by (generalize (2^38);clear;intros;ring). refine (Z.lt_le_trans _ _ _ _ H). clear - P. lia. }
 assert (Lo:10*contactL k (2*S a)<=99*root_power k).
 { unfold underL in U. destruct (underRT k A c9) eqn:U9.
   - pose proof (lin3x29_root.below_even k a c9 K ltac:(discriminate) ltac:(vm_compute;discriminate) (UM c9 ltac:(discriminate) U9)) as Lo.
     pose proof (proj1 (initial_ratio k ltac:(clear - K;lia))) as R0. clear - Lo R0. lia.
   - exact (below_even99 k a c99 K ltac:(discriminate) ltac:(vm_compute;discriminate) (UM c99 ltac:(discriminate) U)). }
 split;[exact (BO B)|]. split;[exact (lin3x11_root.over_high k _ K Hi)|]. change (root_power k) with (4^Z.of_nat (upperP k)) in Hi,Lo.
 destruct (ap_facts k K) as (_ & F1 & _). pose proof (toll99 k K) as F2. clear - Hi Lo F1 F2. lia.
Qed.
