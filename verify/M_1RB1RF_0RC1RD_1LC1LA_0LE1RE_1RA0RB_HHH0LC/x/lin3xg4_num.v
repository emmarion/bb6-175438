(* lin3xg4_num (written by work/lin3xg4/gen_num.py): the number test of the merge-class missing root at the odd date S (2a) *)
From L3 Require lin3e221_loop lin3e223_place lin3e224_class lin3e227_upper lin3e27_geo lin3e309_factors lin3e38_fin lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e547_product lin3e547_unit lin3e697_power lin3e772_index lin3e774_residue lin3e83_law lin3e92_inv lin3e9_unit lin3h17_e546_cut lin3h17_e546_gate lin3h68_root lin3h92_meter lin3i04_start lin3i20_start lin3w08_occ lin3w08_root lin3w48_c_y01g_fast lin3w48_c_y01g_num lin3x03_mid lin3x10_good lin3x10_mergeroot lin3x10_root lin3x13_merge lin3xd0_contact lin3xd0_root lin3xg4_win lin3y01g_cap.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e309_factors lin3e547_product lin3e547_unit lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3y01g_cap lin3w48_c_y01g_fast lin3w48_c_y01g_num.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow pK lin3e35_kap.P0K Yq.
Local Opaque startMass limitMass.
Local Notation contactL := lin3w08_occ.contactL.
Local Notation level := lin3e221_loop.level.
(* the contact's upper edge 8.366 (in units 4^P): muM = ceil (1000 muL lam2 / 33463) *)
Definition muM : Z := 1000*muL lam2/33463+1.
Lemma mu_m : 0<muM /\ 1000*muL lam2<=33463*muM.
Proof. split;vm_compute;[reflexivity|discriminate]. Qed.
Theorem contact_wide k a : (7<=k)%nat -> paired^Z.of_nat a*muM*startMassL true k<=limitMass k -> 1000*contactL k (S (2*a))<=8366*root_power k.
Proof.
 intros K H. pose proof (lin3w08_occ.contact_mass k (S (2*a)) K) as E. rewrite (proj2 (paid_pair a)) in E.
 destruct (lin3w08_occ.size_top k K) as [[K0 K1] T]. rewrite lin3w08_occ.limit_form in H. pose proof (start_positive true k ltac:(lia)) as SP.
 assert (P:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (R:0<root_power k) by exact (proj1 (initial_ratio k ltac:(lia))).
 assert (A:1000*(paired^Z.of_nat a*muL lam2*startMassL true k)<=33463*(paired^Z.of_nat a*muM*startMassL true k)).
 { revert P. pose proof (proj2 mu_m) as Mc. revert Mc. generalize (paired^Z.of_nat a),(muL lam2),muM. revert SP. generalize (startMassL true k). clear. intros s0 SP p mu c Mc P.
   replace (1000*(p*mu*s0)) with (p*(1000*mu)*s0) by ring. replace (33463*(p*c*s0)) with (p*(33463*c)*s0) by ring.
   apply Z.mul_le_mono_nonneg_r;[clear - SP;lia|]. apply Z.mul_le_mono_nonneg_l;[exact P|exact Mc]. }
 rewrite <-E in A. unfold vL in A. revert A H T. generalize (paired^Z.of_nat a*muM*startMassL true k).
 generalize (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)). unfold lam2.
 generalize (contactL k (S (2*a))) (kap2K k) (M2K k) (root_power k) K0 K1 R. clear. intros x kp M R K0 K1 R0 p P0 w A H T.
 assert (A1:1000*(68317413375*x+kp)<=33463*(68317413375*M+kp)) by lia. assert (A2:4*M<=R) by lia. lia.
Qed.
(* THE ROOT TEST, k = LEVEL VALUE, root date S (2a): 33/4 < contact/4^P <= 8.366 *)
Definition mergeT (k:nat) (a:Z) : bool :=
 seedT k &&& (1<=?a) &&& underRT k a muM &&&
 leZ (baseU k ((68317413375*2^70+2^62+1)*33)) (pairD a (2^40*(muL lam2*(lin3i20_start.cL20*4096*Yq k 17 4)))).
Theorem merge_ok k (a:nat) A : (7<=k)%nat -> Z.of_nat a=A -> mergeT k A=true ->
 (forall Q,(Q<S (2*a))%nat -> @lin3h17_e546_gate.rootLimit true k Q) /\ ~ @lin3h17_e546_gate.rootLimit true k (S (2*a)) /\
 33*root_power k<4*contactL k (S (2*a)) /\ 1000*contactL k (S (2*a))<=8366*root_power k.
Proof.
 intros K EA T. unfold mergeT in T. repeat rewrite lazy_and in T. destruct T as (((Se & A1) & U) & O). apply Z.leb_le in A1.
 destruct (seed_ok k Se) as (P64 & Y17 & _). assert (A0:0<=A) by (clear - A1;lia). assert (K6:(6<=k)%nat) by (clear - K;lia).
 pose proof (under_mass k a A K EA Se muM (Z.lt_le_incl _ _ (proj1 mu_m)) U) as Um.
 pose proof (start_positive true k K6) as SP.
 assert (PP:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (Sa:limitL true k (2*a)).
 { apply full_limitL. change (increase (2*a)*startMassL true k<=limitMass k). rewrite (proj1 (paid_pair a)). refine (Z.le_trans _ _ _ _ Um).
   apply Z.mul_le_mono_nonneg_r;[clear - SP;lia|]. pose proof (proj1 mu_m) as M0. revert PP M0. generalize (paired^Z.of_nat a) muM. clear. intros. nia. }
 assert (Lim:forall Q,(Q<S (2*a))%nat -> limitL true k Q) by (intros Q H;exact (@prior_limit true k Q (2*a) ltac:(clear - K;lia) ltac:(clear - H;lia) Sa)).
 assert (Hi:33*root_power k<4*contactL k (S (2*a))).
 { apply lin3x13_merge.contact_above;[exact K|exact P64|apply Lim;clear - A1 EA;lia|].
   pose proof (leZ_bounds _ _ _ _ (baseU_ok k ((68317413375*2^70+2^62+1)*33) ltac:(vm_compute;discriminate))
     (pairD_ok A _ A0 (Z.mul_nonneg_nonneg (2^40) _ ltac:(vm_compute;discriminate) (Z.mul_nonneg_nonneg _ _ mul2_nn (cy_nn k Se)))) O) as H.
   rewrite (proj2 (paid_pair a)),EA. pose proof (base_pos k) as P.
   revert H P. generalize (base_power k) (paired^A) (muL lam2) (lin3i20_start.cL20*4096*Yq k 17 4). clear. intros w p u c H P.
   replace (2^40*(p*u*c)) with (p*(2^40*(u*c))) by (generalize (2^40);clear;intros;ring). refine (Z.lt_le_trans _ _ _ _ H). clear - P. lia. }
 split;[exact Lim|]. split;[|split;[exact Hi|exact (contact_wide k a K Um)]].
 intro L. apply full_limitL in L. change (increase (S (2*a))*startMassL true k<=limitMass k) in L.
 rewrite <-(lin3w08_occ.contact_mass k (S (2*a)) K) in L. rewrite lin3w08_occ.limit_form in L.
 destruct (lin3w08_occ.size_top k K) as [[K0 K1] T]. assert (R:0<root_power k) by exact (proj1 (initial_ratio k K6)).
 unfold vL,lam2 in L. revert L Hi T K0 K1 R. generalize (contactL k (S (2*a))) (kap2K k) (M2K k) (root_power k) (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)). clear. intros. lia.
Qed.
(* soundness: the root premise of lin3xg4_step.line_from_merge *)
Theorem mergeRoot_ok n (m:nat) A : (7<=level n)%nat -> Z.of_nat (2*m+6)=A -> mergeT (level n) A=true -> (4*m+14<lin3h92_meter.lastTurnL (level n))%nat ->
 lin3x10_good.mergeRootW n m.
Proof.
 intros K EA T Late. destruct (merge_ok _ _ _ K EA T) as (Lim & Over & Hi & Lo).
 assert (EC:S (2*(2*m+6))=(4*m+13)%nat) by (clear;lia). rewrite EC in *.
 split;[exact Lim|]. split;[exact Over|]. split;[exact Late|]. split.
 - pose proof (ap_facts (level n) K) as F. unfold lin3x10_root.leanAtRoot. cbv zeta. fold (contactL (level n) (4*m+13)).
   change (root_power (level n)) with (4^Z.of_nat (upperP (level n))) in Hi,Lo. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP (level n))) ltac:(lia) ltac:(lia)) as X.
   clear - F Hi Lo X. lia.
 - exact (lin3xg4_win.merge_win_wide n (4*m+13) K (conj Lim Over) (Z.lt_le_incl _ _ Hi) Lo).
Qed.
