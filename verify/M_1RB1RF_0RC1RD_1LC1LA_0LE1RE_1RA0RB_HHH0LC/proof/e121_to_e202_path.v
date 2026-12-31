(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb d27_to_d36_late e112_to_e216_room e115_to_e211_gate
 e12_to_e12_place e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e201_to_e203_parent e210_to_e690_price e21_to_e196_balance e25_to_e67_next
 e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e56_to_e84_odd e63_to_e72_lev e74_to_e96_ind e83_to_e105_model e89_to_e701_range e9_to_e16_pi
 r2_to_r6_sym lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e121_ind.
Import lin3e56_memo lin3e72_ind.
Local Open Scope Z_scope.
Notation PbS n q := (2 * lp (seqL (S n)) + 5 + q)%nat.
End lin3e121_ind.

Module lin3e201_apply.
Import lin3e35_kap lin3e84_seq lin3e121_ind lin3e197_dash lin3e72_ind lin3e65_const lin3e112_cls lin3e72_join lin3e69_seq lin3e56_memo lin3e200_size
 lin3e201_law.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition t0 n := lp (seqL (S n)).
Lemma sizes n : 20<=t0 n /\ wide (P0K (S (S n)+2))=4*t0 n+7 /\
 PbS n (S (qE n))=front (t0 n).
Proof.
 destruct (facts n) as (_ & _ & M & Q).
 unfold t0,front,wide. rewrite lp_S in *.
 pose proof (seq_level n) as J.
 pose proof (lev_pa (S n) (seqL n) ltac:(lia) J).
 unfold aL in *. lia.
Qed.
End lin3e201_apply.

Module lin3e216_five.
Import lin3e213_pair.
Definition height ka := countT ka+sizeM ka.
End lin3e216_five.

Module lin3e217_train.
Import lin3e35_kap lin3e20_zone lin3e209_supply lin3e213_pair lin3e203_parent lin3e201_apply lin3e216_five.
Local Open Scope nat_scope.
Lemma older_sizes n :
 let q:=S (height (S (S n)+2)) in let p:=sizeV (t0 n) in
 q=2*p+4 /\ p+q=21*t0 n+55.
Proof.
 intros q p.
 destruct (lin3e201_apply.sizes n) as (H & L & _).
 assert (A:q=2*p+4).
 { unfold q,p,height,sizeM,countT,tsize,PEof,PK,sizeV. unfold lin3e197_dash.wide in L. lia. }
 split;[exact A|unfold p,sizeV in *;lia].
Qed.
End lin3e217_train.

Module lin3e218_space.
Import lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ample z g := (1024*p4 z<=Z.of_nat g)%Z.
Definition slack z h := (256*p4 z<=Z.of_nat h)%Z.
End lin3e218_space.

Module lin3e218_return.
Import lin3e203_parent lin3e201_apply lin3e216_five lin3m2_ahalf.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition frozen0 z g r := WOv (S (S z)) *> [S0]^^g *> r.
Definition depth n := sizeV (t0 n)+S (height (S (S n)+2)).
End lin3e218_return.

Module lin3e219_path.
Import lin3e201_apply lin3e217_train lin3e218_return.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma depth_formula n : depth n=21*t0 n+55.
Proof. exact (proj2 (older_sizes n)). Qed.
Local Open Scope string_scope. Local Open Scope nat_scope.
End lin3e219_path.


Module lin3e221_place.
Import lin3e35_cst lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e38_lvk lin3e35_kap lin3e36_res lin3e212_merge lin3e216_room lin3e83_law
 lin3e12_place lin3e37_lean lin3e92_inv lin3e89_climb lin3e9_inv lin3e220_merge lin3e220_choice lin3e221_blocks lin3e448_cross lin3e93_sweep
 lin3d25_train lin3d28_dd.
Local Open Scope nat_scope. Local Open Scope Z_scope.
(* A stripe closes in front of a gap of X-2 blanks, whether the gap was a token X of the walk or the end of
   the walk. Its last merge and its marker leave this much of the gap behind it. *)
Definition lowerGap ka i t X :=
 Z.to_nat (Z.of_N X+2-32*Z.of_N (LpN (PK ka))+12*Z.of_nat (PK ka)+4*remT ka i (2+t)).
Definition sufficient ka X := 32*Z.of_N (LpN (PK ka))+4^Z.of_nat (PK ka)<=Z.of_N X.
Lemma lower_exact ka i t X :
 (3<=ka)%nat -> expOK i (2+t) -> sufficient ka X -> let w:=lowerGap ka i t X in
 4^Z.of_nat (PK ka)<=Z.of_nat w /\ 3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t).
Proof.
 intros K E S1 w. pose proof (rem_nonneg ka i (2+t) K E) as T.
 pose proof (tok_div3 ka K i (2+t) E) as D. rewrite (KR_K ka K) in D.
 unfold sufficient in S1. pose proof (Z.pow_nonneg 4 (Z.of_nat (PK ka)) ltac:(lia)). unfold w,lowerGap. lia.
Qed.
Theorem lower_room ka i t X z :
 (3<=ka)%nat -> expOK i (2+t) -> (S (S (S (PK ka)))<=z)%nat -> 3*p4 z<=Z.of_N X ->
 sufficient ka X /\ 2*p4 z<=Z.of_nat (lowerGap ka i t X).
Proof.
 intros K E J M. pose proof (rem_nonneg ka i (2+t) K E) as T.
 pose proof (compare_p4 _ _ J) as C. rewrite !fourS in C. pose proof (lin3e17_law.LpN_Z (PK ka)) as L. rewrite <-p4_eq,fourS in L.
 pose proof (four_pos (PK ka)). unfold sufficient,lowerGap. rewrite <-p4_eq. lia.
Qed.
Lemma carry_funds ka i j :
 (3<=ka)%nat -> 0<=remT ka i j -> sufficient ka (N.of_nat (5+countM ka i j)).
Proof.
 intros K T. pose proof (OG_R (PK ka) (lin3e38_lvl.regPL ka 0 K)) as L. pose proof (KR_K ka K) as R.
 pose proof (lin3e35_hcr.pow4_L (PK ka)) as Q. rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q by lia.
 assert (B:1001*4^Z.of_nat (PK ka)<=OGK ka).
 { pose proof (PZ ka K). pose proof (lZ ka K). pose proof (lin3e38_lvk.p4_lin (PK ka) ltac:(unfold PK;lia)).
   assert (C:100<=4^Z.of_nat (PK ka)) by (unfold PK in *;lia). clear - L C. nia. }
 unfold sufficient,countM,gainM. lia.
Qed.
Local Open Scope nat_scope.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3b1_jump.LpN lin3e93_sweep.p4.
(* At a landing, adding one token costs the same amount whether
   the incoming gap was the end of a walk or a fresh token. *)
Lemma place_reading ka i t l G r w c :
 3<=ka -> expOK i (2+t) -> arrives ka i t G l r c ->
 (3*Z.of_nat w=3*Z.of_N G+20-4*tokJ ka i (2+t))%Z ->
 c -[tm]->+
 walkS l (blocks ka i (S t)) (N.of_nat (6*Lp (PK ka)+2)) (train Long (PK ka) w r).
Proof.
 intros K I (_ & s & k & G1 & (S1 & _ & D & U) & ->) V.
 pose proof (tok_div3 ka K i (2+t) I) as T.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 pose proof (KR_K ka K) as E. fold p in E.
 assert (Pl:Places p s G1 (N.of_nat w)).
 { apply (places_K ka);[exact K|exact S1|]. fold p. clear - V E T D. lia. }
 pose proof (e12_place p s k _ _ (ls l (btoks (blocks ka i t))) r ltac:(unfold p,PK;lia) Pl) as Q. rewrite Nat2N.id in Q.
 rewrite more_block. unfold walkS. fold p. rewrite Nat2N.id. cbn [btoks flat_map]. rewrite lin3w_wipe.ls_append.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
   by (clear - T U;lia). exact Q.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3b1_jump.LpN lin3e93_sweep.p4.
End lin3e221_place.

Module lin3e221_full.
Import lin3e35_kap lin3e213_pair lin3e115_entry lin3e216_room lin3e104_cst lin3e92_inv lin3e220_merge lin3e220_branches lin3m2_ahalf lin3e220_choice
 lin3e221_blocks lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition mergeOK ka i t :=
 enables ka i t /\ bandR ka i (2+t)=true.
Definition overOK ka i t w :=
 (signedM ka i (2+t) w+Z.of_nat (cOv (sizeM ka))<=0)%Z.
(* A full merge in front of a wide gap overflows and leaves half of the gap. *)
Lemma ample_guard ka i t w z :
 3<=ka -> wide_band ka i (2+t) -> S (S (sizeM ka))<=z ->
 (2*p4 z<=Z.of_nat w)%Z ->
 overOK ka i t w /\ (p4 z<=Z.of_nat (residueM ka i (2+t) w))%Z.
Proof.
 intros K H Q W.
 pose proof (lin3e212_cost.bill_ceiling (PK ka) (szPL ka 0 K) (remT ka i (2+t)) H) as M.
 change (billM ka i (2+t)<4*4^Z.of_nat (sizeM ka))%Z in M. rewrite <-p4_eq in M.
 pose proof (compare_p4 _ _ Q) as Y. rewrite !fourS in Y.
 pose proof (four_pos (sizeM ka)). pose proof (proj1 (cOv_spec (sizeM ka))).
 unfold overOK,residueM,remain,signedM. lia.
Qed.
End lin3e221_full.

Module lin3e202_path.
Import lin3e201_law lin3e201_apply.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition at_B n g r :=
 lin3e51_wakef.fzB (front (t0 n)) ([S1] *> [S0]^^g *> r).
End lin3e202_path.
