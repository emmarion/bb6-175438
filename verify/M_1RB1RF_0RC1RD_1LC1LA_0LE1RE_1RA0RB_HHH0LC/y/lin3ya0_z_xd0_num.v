(* lin3ya0_z_xd0_num: lin3xd0_num, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop lin3e223_place lin3e224_class lin3e27_geo lin3e309_factors lin3e38_fin lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e547_product lin3e547_unit lin3e697_power lin3e772_index lin3e774_residue lin3e83_law lin3e92_inv lin3h17_e546_cut lin3h17_e546_gate lin3h68_root lin3h92_meter lin3i04_start lin3i20_start lin3w08_occ lin3w08_root lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x03_mid lin3xd0_contact lin3xd0_root lin3y01g_cap.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e309_factors lin3e547_product lin3e547_unit lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3y01g_cap lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xd0_num.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow pK lin3e35_kap.P0K Yq.
Local Opaque startMass limitMass.
Local Notation contactL := lin3w08_occ.contactL.
Local Notation level := lin3e221_loop.level.
Definition shortT (k:nat) (a:Z) : bool :=
 seedT k &&& (1<=?a) &&& underRT k a muC &&&
 leZ (baseU k ((68317413375*2^70+2^62+1)*6)) (pairD a (2^38*(muL lam2*(lin3i20_start.cL20*4096*Yq k 17 4)))).
Theorem short_ok k (a:nat) A : (7<=k)%nat -> Z.of_nat a=A -> shortT k A=true ->
 (forall Q,(Q<S (2*a))%nat -> @lin3h17_e546_gate.rootLimit true k Q) /\ ~ @lin3h17_e546_gate.rootLimit true k (S (2*a)) /\
 6*root_power k<contactL k (S (2*a)) /\ 15*(12*Z.of_nat (upperP k)+16+4*contactL k (S (2*a)))<=396*root_power k.
Proof.
 intros K EA T. unfold shortT in T. repeat rewrite lazy_and in T. destruct T as (((Se & A1) & U) & O). apply Z.leb_le in A1.
 destruct (seed_ok k Se) as (P64 & Y17 & _). assert (A0:0<=A) by (clear - A1;lia). assert (K6:(6<=k)%nat) by (clear - K;lia).
 pose proof (under_mass k a A K EA Se muC (Z.lt_le_incl _ _ (proj1 mu_c)) U) as Um.
 pose proof (start_positive true k K6) as SP.
 assert (PP:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (Sa:limitL true k (2*a)).
 { apply full_limitL. change (increase (2*a)*startMassL true k<=limitMass k). rewrite (proj1 (paid_pair a)). refine (Z.le_trans _ _ _ _ Um).
   apply Z.mul_le_mono_nonneg_r;[clear - SP;lia|]. pose proof (proj1 mu_c) as M0. revert PP M0. generalize (paired^Z.of_nat a) muC. clear. intros. nia. }
 assert (Lim:forall Q,(Q<S (2*a))%nat -> limitL true k Q) by (intros Q H;exact (@prior_limit true k Q (2*a) ltac:(clear - K;lia) ltac:(clear - H;lia) Sa)).
 assert (Hi:6*root_power k<contactL k (S (2*a))).
 { apply contact_above;[exact K|exact P64|apply Lim;clear - A1 EA;lia|].
   pose proof (leZ_bounds _ _ _ _ (baseU_ok k ((68317413375*2^70+2^62+1)*6) ltac:(vm_compute;discriminate))
     (pairD_ok A _ A0 (Z.mul_nonneg_nonneg (2^38) _ ltac:(vm_compute;discriminate) (Z.mul_nonneg_nonneg _ _ mul2_nn (cy_nn k Se)))) O) as H.
   rewrite (proj2 (paid_pair a)),EA. pose proof (base_pos k) as P.
   revert H P. generalize (base_power k) (paired^A) (muL lam2) (lin3i20_start.cL20*4096*Yq k 17 4). clear. intros w p u c H P.
   replace (2^38*(p*u*c)) with (p*(2^38*(u*c))) by (generalize (2^38);clear;intros;ring). refine (Z.lt_le_trans _ _ _ _ H). clear - P. lia. }
 split;[exact Lim|]. split;[|split;[exact Hi|exact (contact_below k a K Um)]].
 intro L. apply full_limitL in L. change (increase (S (2*a))*startMassL true k<=limitMass k) in L.
 rewrite <-(lin3w08_occ.contact_mass k (S (2*a)) K) in L. rewrite lin3w08_occ.limit_form in L.
 destruct (lin3w08_occ.size_top k K) as [[K0 K1] T]. assert (R:0<root_power k) by exact (proj1 (initial_ratio k K6)).
 unfold vL,lam2 in L. revert L Hi T K0 K1 R. generalize (contactL k (S (2*a))) (kap2K k) (M2K k) (root_power k) (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)). clear. intros. lia.
Qed.
Theorem shortRoot_ok n (m:nat) A : (7<=level n)%nat -> Z.of_nat (2*m+7)=A -> shortT (level n) A=true -> (S (lin3x03_mid.cutDate m 3)<lin3h92_meter.lastTurnL (level n))%nat ->
 lin3xd0_root.shortRootAt n m /\ 15*lin3e772_index.chargeAt (upperP (level n)) (lin3xd0_root.contactX n m)<=396*4^Z.of_nat (upperP (level n)).
Proof.
 intros K EA T Late. destruct (short_ok _ _ _ K EA T) as (Lim & Over & Hi & Lo).
 assert (EC:S (2*(2*m+7))=lin3x03_mid.cutDate m 3) by (unfold lin3x03_mid.cutDate;clear;lia). rewrite EC in *.
 change (contactL (level n) (lin3x03_mid.cutDate m 3)) with (lin3xd0_root.contactX n m) in Hi,Lo.
 change (root_power (level n)) with (4^Z.of_nat (upperP (level n))) in Hi,Lo.
 split;[|exact Lo]. split;[exact Lim|]. split;[exact Over|]. split;[|split;[|exact Late]].
 - unfold lin3xd0_contact.shortBand. split.
   + unfold lin3e772_index.chargeAt,lin3e774_residue.scale. clear - Hi. lia.
   + unfold lin3e772_index.chargeAt,lin3e774_residue.scale. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP (level n))) ltac:(discriminate)) as X. clear - Lo X. lia.
 - pose proof (proj1 (ap_facts (level n) K)) as F. clear - F Lo. lia.
Qed.
End WidthS.
