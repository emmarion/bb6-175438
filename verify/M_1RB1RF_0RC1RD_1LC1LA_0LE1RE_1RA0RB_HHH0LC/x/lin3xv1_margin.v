From L3 Require lin3xv1_date lin3exg_class lin3exf_root lin3exd_stop lin3e699_guard lin3e699_bound lin3e699_pin lin3w02_s16gen lin3e671_law lin3e83_law lin3e697_power lin3x92_cap.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist lin3e546_gate lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e671_law lin3e9_unit.
From L3 Require Import lin3w13_rootg lin3e227_upper.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xv1_margin (stage lin3xv1): THE MARGIN BETWEEN THE ROOT DATE AND THE LAST TURN.  rootDate k + 32 <= lastTurn k at every level k >= 7; so the checkers' C+3 <= Q and C+4 <= Q are theorems there.
   Same proof as lin3xv1_date.root_before_stop with 31 more turns charged.  Not a statement that the machine never halts. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque pK Yq rootDate lin3e699_guard.lastTurn.
Lemma lam_pos a : 0<=a -> 0<lam2^a.
Proof. intro H. apply Z.pow_pos_nonneg;[reflexivity|exact H]. Qed.
Lemma yq_pos k : 0<Yq k 20 5.
Proof. rewrite lin3exd_stop.Yq_closed. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma mu_big a : 1000<=a -> 160*1021*256*1021*lam2^35*68317413375*2^32*lam2^a<(muL lam2)^a.
Proof.
 intro A. assert (E:3^a*lam2^a<=(muL lam2)^a).
 { rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. split;[vm_compute;discriminate|vm_compute;discriminate]. }
 assert (B:3^1000<=3^a) by (apply Z.pow_le_mono_r;lia).
 assert (N:160*1021*256*1021*lam2^35*68317413375*2^32<3^1000) by (vm_compute;reflexivity).
 pose proof (Z.lt_le_trans _ _ _ N B) as NB. clear N B. eapply Z.lt_le_trans;[|exact E]. clear E. apply Z.mul_lt_mono_pos_r;[apply lam_pos;clear - A;lia|exact NB].
Qed.
Theorem root_margin k : (7<=k)%nat -> (rootDate k+32<=lastTurn k)%nat.
Proof.
 intro K. destruct (Nat.le_gt_cases (rootDate k+32) (lastTurn k)) as [H|H];[exact H|exfalso].
 destruct (lin3e699_bound.turn_spec k K) as (_ & Bad & _). unfold lin3e699_guard.turnsOK in Bad. apply Z.ltb_ge in Bad.
 destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 destruct (lin3exg_class.a_range k a ev K ltac:(lia) W) as (R1 & _).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as D.
 assert (Dn:(rootDate k<=Z.to_nat (2*a+1))%nat) by (rewrite D;destruct ev;lia).
 pose proof (lin3xv1_date.charge_mono k (lastTurn k) (Z.to_nat (2*a+32)) K ltac:(lia)) as Ch.
 assert (Pa:0<2^pK k) by (exact (lin3xv1_date.pow_pos k)).
 assert (Xp:0<lin3exf_root.XR k a) by (apply lin3exf_root.xr_pos;[exact K|lia]).
 destruct (lin3exg_class.win_periodx ev (2^pK k) (lin3exf_root.XR k a) Pa Xp W) as (W1 & _).
 unfold lin3e699_guard.charge in Ch at 2. replace (Z.of_nat (Z.to_nat (2*a+32)+2)) with (a+a+34) in Ch by lia.
 unfold lin3exf_root.XR,lin3e697_power.paired in W1. rewrite Z.pow_mul_l in W1.
 rewrite !Z.pow_add_r in Ch by lia.
 pose proof (mu_big a ltac:(lia)) as M.
 pose proof (yq_pos k) as Y. pose proof (lam_pos a ltac:(clear - R1;lia)) as P.
 assert (E1:1<=4*lin3exg_edge.Ex) by (vm_compute;discriminate).
 set (u:=(muL lam2)^a) in *. set (v:=lam2^a) in *. set (Y0:=Yq k 20 5) in *. set (AA:=2^pK k) in *.
 assert (Vy:0<v*Y0) by (apply Z.mul_pos_pos;assumption).
 assert (U0:0<=u*(v*Y0)) by (apply Z.mul_nonneg_nonneg;[unfold u;apply Z.pow_nonneg;vm_compute;discriminate|lia]).
 assert (S1:u*(v*Y0)<=lam2*(68317413375*2^32*AA)).
 { eapply Z.le_trans;[|exact W1]. replace (4*lin3exg_edge.Ex*(u*v*Y0)) with ((4*lin3exg_edge.Ex)*(u*(v*Y0))) by ring.
   rewrite <-(Z.mul_1_l (u*(v*Y0))) at 1. apply Z.mul_le_mono_nonneg_r;[exact U0|exact E1]. }
 assert (S2:160*1021*256*1021*lam2^35*68317413375*2^32*v*(v*Y0)<u*(v*Y0)) by (apply Z.mul_lt_mono_pos_r;assumption).
 assert (S3:lam2*(68317413375*2^32)*AA<=lam2*(68317413375*2^32)*(160*1021*256*1021*(Y0*(v*v*lam2^34)))).
 { apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|]. eapply Z.le_trans;[exact Bad|exact Ch]. }
 replace (lam2*(68317413375*2^32)*(160*1021*256*1021*(Y0*(v*v*lam2^34)))) with (160*1021*256*1021*lam2^35*68317413375*2^32*v*(v*Y0)) in S3 by ring.
 clear - S1 S2 S3. replace (lam2*(68317413375*2^32*AA)) with (lam2*(68317413375*2^32)*AA) in S1 by ring. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ S2 (Z.le_trans _ _ _ S1 S3))).
Qed.
Theorem root_margin3 k : (7<=k)%nat -> (rootDate k+3<=lastTurn k)%nat.
Proof. intro K. pose proof (root_margin k K). lia. Qed.
Theorem root_margin4 k : (7<=k)%nat -> (rootDate k+4<=lastTurn k)%nat.
Proof. intro K. pose proof (root_margin k K). lia. Qed.
