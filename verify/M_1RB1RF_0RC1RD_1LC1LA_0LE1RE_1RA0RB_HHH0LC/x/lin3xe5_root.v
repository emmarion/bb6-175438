(* lin3xe5_root: the empty root at an even date with the SHARP upper test (contact <= AP itself, constant 31999/1000 tops, where lin3x31_root.under_even stops at 7*4^P with 24 tops).
   Twin of lin3x31_root.under_even with the arithmetic end of lin3w27_under.under_ap_sharp; the level is a variable. *)
From L3 Require lin3e9_unit lin3e223_place lin3e27_geo lin3e309_factors lin3e38_fin lin3e38_k2 lin3e547_product lin3e547_unit lin3e697_power lin3h17_e546_gate lin3h68_root lin3h78_wide lin3i04_start lin3w08_occ lin3w08_root lin3w13_rootg lin3w22_mid lin3w48_c_y01g_num lin3e221_loop.
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e223_place lin3e309_factors lin3e547_product lin3e547_unit lin3e697_power lin3h68_root lin3w48_pow lin3y01h_cap lin3w48_c_y01g_fast lin3w48_c_y01g_num.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Local Opaque lin3e671_law.rootDate Z.pow.
Local Opaque startMass limitMass.
Local Notation contactL := lin3w08_occ.contactL.
Theorem under_even32 k a c : (7<=k)%nat -> 0<=c -> 1000*paired<=31999*c -> paired^Z.of_nat a*c*startMassL true k<=limitMass k ->
 contactL k (2*S a)<=lin3e9_unit.AP (upperP k).
Proof.
 intros K C0 Mc H. pose proof (lin3w08_occ.contact_mass k (2*S a) K) as E. rewrite (proj1 (paid_pair (S a))) in E.
 pose proof (start_positive true k ltac:(lia)) as SP.
 assert (P:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (A:1000*(paired^Z.of_nat (S a)*startMassL true k)<=31999*(paired^Z.of_nat a*c*startMassL true k)).
 { replace (paired^Z.of_nat (S a)) with (paired^Z.of_nat a*paired) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
   apply (Z.le_trans _ (paired^Z.of_nat a*(31999*c)*startMassL true k)).
   - apply (Z.le_trans _ (paired^Z.of_nat a*(1000*paired)*startMassL true k)).
     + apply Z.eq_le_incl. generalize (paired^Z.of_nat a) (startMassL true k) paired. clear. intros. ring.
     + apply Z.mul_le_mono_nonneg_r;[clear - SP;lia|]. apply Z.mul_le_mono_nonneg_l;[exact P|exact Mc].
   - apply Z.eq_le_incl. generalize (paired^Z.of_nat a) (startMassL true k). clear. intros. ring. }
 rewrite <-E in A. clear E P SP Mc C0.
 assert (B:1000*vL lam2 (kap2K k) (contactL k (2*S a))<=31999*limitMass k).
 { revert A H. generalize (paired^Z.of_nat a*c*startMassL true k) (vL lam2 (kap2K k) (contactL k (2*S a))) (limitMass k). clear. intros. lia. }
 clear A H. rewrite lin3w13_rootg.cap_form in B.
 pose proof (lin3w13_rootg.kap_tiny k K) as A. rewrite lin3w13_rootg.limit_form in A,B. pose proof (lin3w13_rootg.kap_nn k K) as N.
 rewrite (lin3h78_wide.ap_form _ (lin3w13_rootg.reg_row k K)).
 pose proof (lin3w22_mid.upper_big k K) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite lin3w13_rootg.m2_form in A,B.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 revert A B N Dv Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)) (contactL k (2*S a)).
 clear. intros. lia.
Qed.
From L3 Require Import lin3e9_unit lin3e35_kap lin3e38_sz lin3e38_lvl lin3e83_law lin3e227_upper lin3e257_measured lin3e573_order lin3e92_crossz lin3h15_e504_hist lin3h17_e546_gate lin3h17_e546_cut lin3w48_c_w11_tests.
(* ceil (1000*paired/31999) *)
Definition c32 : Z := 583426853381171368774.
Definition underE (k:nat) (a:Z) : bool := if underRT k a c7 then true else underRT k a c32.
Definition emptyT32 (k:nat) (a:Z) : bool :=
 beforeT k a &&& leZ (baseU k (68317413375*2^70+1)) (pairD (a+1) ((2^40-1)*(lin3i20_start.cL20*4096*Yq k 17 4))) &&& underE k a.
Theorem empty_keep k a : emptyT k a=true -> emptyT32 k a=true.
Proof.
 unfold emptyT,emptyT32,underE. intro H. apply lazy_and in H. destruct H as (A & B). apply lazy_and. split;[exact A|rewrite B;reflexivity].
Qed.
Section Even.
Variables (k a:nat) (A:Z).
Hypothesis K : (7<=k)%nat.
Hypothesis EA : Z.of_nat a=A.
Hypothesis Se : seedT k=true.
Lemma c32_ok : 0<=c32 /\ 1000*paired<=31999*c32. Proof. split;vm_compute;discriminate. Qed.
Lemma c7_ok : 0<=c7 /\ 1000*paired<=31999*c7. Proof. split;vm_compute;discriminate. Qed.
Lemma contact_ap : underE k A=true -> contactL k (2*S a)<=lin3e9_unit.AP (upperP k).
Proof.
 unfold underE. destruct (underRT k A c7) eqn:E;intro H.
 - exact (under_even32 k a c7 K (proj1 c7_ok) (proj2 c7_ok) (under_mass k a A K EA Se c7 (proj1 c7_ok) E)).
 - exact (under_even32 k a c32 K (proj1 c32_ok) (proj2 c32_ok) (under_mass k a A K EA Se c32 (proj1 c32_ok) H)).
Qed.
Theorem empty_ok32 : (0<a)%nat -> emptyT32 k A=true ->
 (forall Q,(Q<2*S a)%nat -> @lin3h17_e546_gate.rootLimit true k Q) /\ ~ @lin3h17_e546_gate.rootLimit true k (2*S a) /\ lin3h68_root.rootEmptyL true k (2*S a).
Proof.
 intros A0 T. unfold emptyT32 in T. repeat rewrite lazy_and in T. destruct T as ((B & O) & U). destruct (seed_ok k Se) as (P64 & Y17 & _).
 split;[exact (before_ok k a A K EA Se B)|]. split.
 - apply lin3w08_occ.sharp_over;[exact K|exact P64|destruct (two_ok0 k a A K EA Se B) as [L|L];[exact L|clear - A0 L;lia]|].
   pose proof (leZ_bounds _ _ _ _ (baseU_ok k (68317413375*2^70+1) ltac:(vm_compute;discriminate)) (pairD_ok (A+1) _ ltac:(lia) (Z.mul_nonneg_nonneg (2^40-1) _ ltac:(vm_compute;discriminate) (cy_nn k Se))) O) as H.
   rewrite (proj1 (paid_pair (S a))). replace (Z.of_nat (S a)) with (A+1) by lia. pose proof (base_pos k) as P.
   revert H P. generalize (base_power k) (paired^(A+1)) (lin3i20_start.cL20*4096*Yq k 17 4). clear. intros w p c H P.
   replace ((2^40-1)*(p*c)) with (p*((2^40-1)*c)) by (generalize (2^40-1);clear;intros;ring). refine (Z.lt_le_trans _ _ _ _ H). clear - P. lia.
 - split;[rewrite Nat.mul_comm;apply Nat.Div0.mod_mul|exact (contact_ap U)].
Qed.
End Even.
