From L3 Require lin3e270_complete lin3e273_merge lin3e40_w4 lin3e40_x lin3e575_fit lin3h51_adm lin3i31_base lin3x15_dig lin3x34_four.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e20_zone lin3e9_inv lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e302_pure lin3e38_lvl lin3e42_fast lin3h32_line lin3e229_hit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e580_sound lin3e581_paid lin3e581_range lin3e267_class lin3e270_range lin3h40_row lin3h41_class lin3h32_rows lin3h36_four lin3h41_four.
Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Notation seedO ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation massF := lin3x34_four.massF.
Definition anyLifts (ka:nat) : Prop := True.
Definition occThree (c:Z) : Prop := exists a b j, (3<=a /\ b<=2+2*a /\ j<=2+2*a)%nat /\ c=muL (lamT 2)^Z.of_nat j*lin3h30_ladder.coefAt (a+b) b.
Definition deepUnit (c:Z) : Prop := exists u k, (k+3<=u /\ 3*k<=2*u+2)%nat /\ c=lin3h30_ladder.coefAt u k.
Lemma deep_unit u k : (k+3<=u)%nat -> (3*k<=2*u+2)%nat -> deepUnit (lin3h30_ladder.coefAt u k).
Proof. intros A B. exists u,k. split;[lia|reflexivity]. Qed.
Lemma lamT_two : lamT 2=(lam3*muL lam3)^2.
Proof. reflexivity. Qed.
Lemma coef_three u0 k0 u k : (k0<=u0)%nat -> (k<=u)%nat ->
 cfL (lamT 2) u k*lin3h30_ladder.coefAt u0 k0=
 muL (lamT 2)^Z.of_nat k*lin3h30_ladder.coefAt ((u0-k0+2*(u-k))+(k0+2*(u-k))) (k0+2*(u-k)).
Proof.
 intros H0 H. rewrite !lin3h32_rows.cf_coef by lia. unfold lin3h32_line.cfL.
 replace (u0-k0+2*(u-k)+(k0+2*(u-k))-(k0+2*(u-k)))%nat with (u0-k0+2*(u-k))%nat by lia.
 replace (lamT 2^Z.of_nat (u-k)) with ((lam3*muL lam3)^Z.of_nat (2*(u-k))).
 2:{ rewrite lamT_two,<-Z.pow_mul_r by lia. f_equal. lia. }
 rewrite Z.pow_mul_l. rewrite (Nat2Z.inj_add (u0-k0)),(Nat2Z.inj_add k0),!Z.pow_add_r by lia.
 generalize (muL (lamT 2)^Z.of_nat k),(lam3^Z.of_nat (2*(u-k))),(muL lam3^Z.of_nat (2*(u-k))),(muL lam3^Z.of_nat k0),(lam3^Z.of_nat (u0-k0)),(lin3h22_values.wt 0). clear. intros. ring.
Qed.
Lemma occ_cf c0 u k : deepUnit c0 -> (3*k<=2*u+2)%nat -> occThree (cfL (lamT 2) u k*c0).
Proof.
 intros (u0 & k0 & H0 & ->) H. exists (u0-k0+2*(u-k))%nat,(k0+2*(u-k))%nat,k. split;[lia|].
 apply coef_three;lia.
Qed.
Lemma mass_three ka a b j v :
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(muL (lamT 2)^Z.of_nat j*lin3h30_ladder.coefAt (a+b) b*seedO ka)) ->
 vL (lamT 2) (kapT ka 2) v=massF ka a b j.
Proof.
 intros ->. unfold lin3x34_four.massF. rewrite (lin3h32_rows.cf_coef (a+b) b) by lia. unfold lin3h32_rows.W2.
 generalize (muL (lamT 2)^Z.of_nat j),(factor (upstairs ka) lam3),(factor (upperP ka) lam2),(cfL lam3 (a+b) b),(lin3h22_values.wt 0),(seedO ka). clear. intros. ring.
Qed.
Theorem three_ok ka w c v : (6<=ka)%nat -> occThree c ->
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*seedO ka)) ->
 lin3e40_w4.lo4K ka<=v<=lin3e40_w4.M4K ka -> okG (e4 ka w) v.
Proof.
 intros K (a & b & j & H & ->) M B. split;[exact B|].
 exact (lin3x34_four.marker_four ka a b j v K ltac:(lia) (mass_three _ _ _ _ _ M) B).
Qed.
Theorem three_hit ka c0 u k b c d : (7<=ka)%nat -> deepUnit c0 -> (3*k<=2*u+2)%nat ->
 vL (lamT 2) (kapT ka 2) b=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(cfL (lamT 2) u k*c0*seedO ka)) ->
 vL (lamT 2) (kapT ka 2) c=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(cfL (lamT 2) (S u) k*c0*seedO ka)) ->
 0<=hitY (PL ka 3) b c d -> lin3e581_paid.accepts (PL ka 3) (hitY (PL ka 3) b c d).
Proof.
 intros K (u0 & k0 & H0 & ->) H Mb Mc Y. rewrite coef_three in Mb,Mc by lia. apply mass_three in Mb. apply mass_three in Mc.
 replace (u0-k0+2*(S u-k))%nat with (u0-k0+2*(u-k)+2)%nat in Mc by lia. replace (k0+2*(S u-k))%nat with (k0+2*(u-k)+2)%nat in Mc by lia.
 destruct (lin3x34_four.frozen_four ka (u0-k0+2*(u-k)) (k0+2*(u-k)) k b c d K ltac:(lia) Mb Mc Y) as [h G].
 exists h,h,0%nat. unfold lin3e580_sound.allGate,lin3e273_merge.gate. unfold lin3e575_fit.size4 in G.
 change (2*S (PL ka 3)+2)%nat with (2*S (Pnx (upstairs ka))+2)%nat. change (PL ka 3) with (Pnx (upstairs ka)). rewrite G.
 rewrite !Bool.orb_true_r. reflexivity.
Qed.
Lemma deep_cf u k : (k+3<=u)%nat -> (lamT 2^3 | cfL (lamT 2) u k).
Proof.
 intro H. unfold lin3h32_line.cfL. exists (muL (lamT 2)^Z.of_nat k*lamT 2^Z.of_nat (u-k-3)).
 replace (Z.of_nat (u-k)) with (Z.of_nat (u-k-3)+3) by lia. rewrite Z.pow_add_r by lia.
 generalize (muL (lamT 2)^Z.of_nat k),(lamT 2^Z.of_nat (u-k-3)),(lamT 2^3). clear. intros. ring.
Qed.
Theorem unit_four ka j f cf c0 : (6<=ka)%nat -> (S j<=183)%nat -> (lam2^8 | c0) -> (lamT 2^3 | cf) -> (lin3e9_inv.mZ j | 15*(f*(cf*W4 ka c0))).
Proof.
 intros K J [b B] [a A]. pose proof lin3x15_dig.lam2_deep as [q Q]. destruct lin3i31_base.lam4_div as [t T].
 unfold W4. rewrite (alg5 f cf _ _ c0 _). apply (lin3h41_class.seed_aligned ka j 160 _ K ltac:(lia)).
 rewrite B,Q,A,T. change (4^Z.of_nat 160) with (4^(32*3+64)). rewrite Z.pow_add_r,Z.pow_mul_r by lia. revert A B Q T.
 generalize (4^32),(4^64),(factor (upstairs ka) lam3),(factor (upperP ka) lam2). intros p r f1 f2 _ _ _ _. exists (f*a*t^3*f1*f2*b*q). ring.
Qed.
Lemma len_wide n : (1365+4*N.of_nat n<=lin3b1_jump.LpN (5+n))%N.
Proof. induction n as [|n IH];[vm_compute;discriminate|]. rewrite Nat.add_succ_r,lin3s7_blk.LpN_S. lia. Qed.
Lemma widths_wide ka i : (6<=ka)%nat -> (i<=200)%nat ->
 (2*S (lin3e581_range.childH ka i)<=PbK ka)%nat /\ (lin3e581_range.childH ka i<=PL ka 2)%nat.
Proof.
 intros K I. pose proof (len_wide (ka-6)) as L. replace (5+(ka-6))%nat with (ka-1)%nat in L by lia.
 unfold lin3e581_range.childH,lin3e270_range.span,PbK. cbn [PL]. unfold Pnx,PK,P0K,lK. lia.
Qed.
Theorem aligned_wide ka i cl h0 kc jc kk W x U :
 let e:=lin3e267_class.descriptor ka i cl h0 kc jc kk in
 (6<=ka)%nat -> (2<=i<=200)%nat -> (lin3e9_inv.mZ (lin3e581_range.childH ka i) | 15*W) ->
 LvD e -> RegA (dP e) -> (4<=dP e)%nat -> 4<=dlam e -> 0<=W ->
 (forall u, (u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) ->
 (forall u k v, (k<=u)%nat -> (u+k<=U)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v) ->
 lin3h40_row.rowRoute e W x U.
Proof.
 intros e K I DW HD HR H4 Hl HW Hin Htest.
 destruct (widths_wide ka i K ltac:(lia)) as (W1 & W2).
 apply (lin3h40_row.upper_row ka i e W x U K ltac:(lia) W1 W2 eq_refl HD HR H4 Hl HW Hin Htest).
 intros u k v M. exact (lin3h41_class.upper_class ka i cl h0 kc jc kk _ W _ v ltac:(lia) W1 DW M).
Qed.
Lemma tower_wide ka i a b w : (6<=ka)%nat -> (3<=i<=200)%nat -> LvD (lin3h51_adm.towerD ka i a b w).
Proof.
 intros K I. destruct (widths_wide ka i K ltac:(lia)) as (W1 & W2). unfold lin3e581_range.childH in W1,W2.
 apply lin3e267_class.valid_descriptor;[lia|lia|lia|exact (lin3e40_x.clsX_D _ (or_introl eq_refl))|].
 exact (lin3e270_complete.higher_windows ka i ltac:(lia) ltac:(lia)).
Qed.
