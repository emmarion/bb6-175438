(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import c3_to_d16_seeds c4_to_e30_gen c4_to_r14_win d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e0_to_e0_fastphi
 e12_to_e12_place e15_to_e17_bval e1b_to_e1b_sim8 e22_aend_to_aend e22_to_e57_ev e25_to_e67_next e31_cert_to_cert e35_to_e702_origin e9_to_e16_pi m3_to_s6_dd.
From L3 Require lin3e36_deb lin3e55_chk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e63_step.
Import lin3r_rules lin3d26_debris lin3d25_comp lin3e23_body lin3e23_seq lin3e0_fastphi lin3e56_memo.
Definition cstF (p : nat) : cst :=
  Build_cst (lin3s9_uo.UoQ (S p)) (lin3s9_uo.UoQ p) (lin3s13_konst.cAN13 (S p)) (lin3s13_konst.cAN13 p)
            (lin3s13_konst.TN13 (S p)) (lin3s13_konst.TN13 p) (lin3s13_konst.KdF13 p).
Lemma cstF_ok p : cstOK p (cstF p) = true.
Proof. unfold cstOK, cstF. cbn [cUA cUB cCA cCB cTA cTB cKd]. rewrite !Z.eqb_refl. reflexivity. Qed.
Section Deb.
Variables (p : nat) (c : cst) (gA gB : Z).
Local Open Scope Z_scope.
Definition tkZ (a : Z) : N := Z.to_N (WA p - cCA c - 3 * a + 2).
Definition tokA (i : nat) : N := tkZ (zA p c gA gB i).
Fixpoint deb (k : nat) : list N := match k with O => [] | S k' => 2%N :: tokA k' :: deb k' end.
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA.
Hypothesis HgB : 0 <= gB.
Hypothesis HC : cstOK p c = true.
Lemma dstk_snoc A m : dstk (A ++ [m]) = [2; 3 + m]%nat ++ dstk A.
Proof. induction A as [|a A IH]; cbn [app dstk]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Theorem deb_dstk k : affineTo p c gA gB k ->
  map N.to_nat (deb k) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 k)).
Proof.
  intro HAff.
  pose proof (z_eq p c gA gB Hp HgA HgB HC k HAff) as HZ.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  assert (G : forall j, (j <= k)%nat -> map N.to_nat (deb j) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 j))).
  { induction j as [|j IH]; intro Hj; [reflexivity|].
    rewrite seq_S, map_app. cbn [map Nat.add]. rewrite dstk_snoc. cbn [deb map app]. rewrite (IH ltac:(lia)).
    f_equal. f_equal.
    destruct (HZ j ltac:(lia)) as [E1 _].
    destruct (affOK_ok p c gA gB j (HAff j ltac:(lia))) as (_ & _ & _ & _ & A5).
    pose proof (mmem_S (S p) (eA p (Z.to_nat gA) (Z.to_nat gB) j)) as HM. rewrite E1, ECA in HM. unfold muZ in HM.
    change (2 ^ Z.of_nat (2 * S p + 3)) with (WA p) in HM. specialize (HM A5).
    rewrite <- E1 in HM at 1. unfold tokA, tkZ. fold (mA p (Z.to_nat gA) (Z.to_nat gB) j) in HM. lia. }
  exact (G k (le_n k)).
Qed.
End Deb.
(* The width p determines the number of cycles. On the table of level
   m, 3p+10 is 46 times 4^(m+1), so its binary logarithm is 2m+7.
   This counts precisely the indices with 2i+m+5 <= p. *)
Definition kOf (l : Lv) : nat := ((2 * lp l + 1 - Nat.log2 (3 * lp l + 10)) / 4)%nat.
End lin3e63_step.

Module lin3e65_lock.
Import lin3b1_jump lin3e19_cert lin3e22_chk lin3e23_seq lin3e29_m3 lin3e16_child lin3e65_child lin3e65_tp lin3s7_blk lin3e15_psi.
Local Open Scope Z_scope.
Definition KfL (p : nat) : lev :=
  let wf := blkFast (S p) (lin3e0_fastphi.LpF (S p) - 3) in
  Build_lev (Ev wf) (cellsW wf) (Z.to_N ((2 * 4 ^ Z.of_nat (S p) - 32 - 6 * Z.of_nat (p - 1)) / 3))
            (cellsW (blkFast (2 * p + 4) 0)) (N.of_nat (lin3m3_ovf.cOvN (2 * p + 4))).
End lin3e65_lock.

Module lin3e67_step.
Import lin3b1_jump lin3d16_seeds lin3d25_comp lin3d26_debris lin3e16_child lin3e19_cert lin3e17_abs lin3e17_val lin3e22_chk lin3e23_body lin3e23_seq
 lin3e29_chain lin3e29_m3 lin3e31_cert lin3e56_memo lin3e57_fun lin3e63_step lin3e65_tail lin3e65_use lin3e65_const lin3e65_child lin3e65_tp
 lin3e65_lock lin3e67_pre lin3e67_next.
Local Open Scope Z_scope.
Definition N15f p c K gA0 gB0 k : Z :=
  UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4
  + 5 * (3 * (Z.of_N (cwF K) + Z.of_N (GsL p c gA0 gB0 k) + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + 12 * Z.of_nat p + 51)
         + 3 * (Z.of_N (Fb2L p c K gA0 gB0 k) - 4) + 2 * FF (2 * p + 4) + 24 * Z.of_nat p + 103).
Lemma N15_f p c K gA0 gB0 k : (1 <= p)%nat -> kOK p K = true -> N15 p c K gA0 gB0 k = N15f p c K gA0 gB0 k.
Proof. intros Hp HK. destruct (kOK_more p K Hp HK) as [E _]. unfold N15, N15f, nEcE. rewrite E. reflexivity. Qed.
Section Table.
Variables (m : nat) (l : Lv).
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation K := (KfL (lp l)).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation Qn := (4 * lp l + 11)%nat.
Definition eAz : Z := -53 - 178 * aL m.
Definition eBz : Z := 10 - 58 * aL m.
Definition tAz : Z := N15f p c K gA gB kk / 15 + 6.
Definition roomZ (t : Z) : bool :=
  (Z.of_nat (debc (2 * p + 4)) + lin3e16_chk.U16c (2 * p + 4) 4 <=? gSZ p K (GsL p c gA gB kk) (FbE p c gA gB kk (t - 2))) &&
  (Z.of_nat (debc (2 * p + 4)) <=? gSZ p K (GsL p c gA gB kk) (FbE p c gA gB kk (t - 2))).
Definition tailO : list N := deb p c gA gB (kOf l) ++ lTkA l.
(* Both columns keep the tail K1. Their leading gaps differ by
   eBz - eAz, and the second column also records the return token. *)
Definition shifted (t : Z) := t + eBz - eAz.
Definition nextL (K1 : list N) (t : Z) : Lv :=
  mkLv (4 * p + 10) (cstF (4 * p + 10)) (lin3s9_uo.UoQ Qn + zAk m) (gBk m) (WB (4 * p + 10) - 2)
    (2%N :: Z.to_N (shifted t) :: K1)
    (2%N :: Z.to_N (tokB1Z m) :: 2%N :: Z.to_N t :: K1)
    (Z.to_N (lin3s2_train.pw2 Qn + 1200 * aL m + 676)) (Z.to_N (WB (4 * p + 10) - 2)).
End Table.
Definition NumL (l : Lv) : Prop := (1 <= lp l)%nat /\ 0 <= lgA l /\ 0 <= lgB l /\ cstOK (lp l) (lc l) = true.
End lin3e67_step.

Module lin3e67_lock.
Import lin3d16_seeds lin3e23_seq lin3e56_memo lin3e65_const.
Local Open Scope Z_scope.
Definition LockedL (m0 : nat) (l : Lv) : Prop := S (lp l) = pk (S m0) /\ lgB l = gBk m0 /\ lgA l - cUA (lc l) = zAk m0.
End lin3e67_lock.

Module lin3m1_mod4.
Import lin3k_phi lin3b1_jump lin3d14_kappa.
Local Open Scope Z_scope.
Lemma dsum_phiO_0 q : dsum (phiO q 0) = (4 + SW q)%nat.
Proof. unfold phiO, SW. cbn [Nat.eqb dsum]. rewrite dsum_app. cbn [dsum]. lia. Qed.
End lin3m1_mod4.

Module lin3e69_lci.
Import lin3b1_jump lin3d14_kappa lin3d16_seeds lin3e16_child lin3e19_cert lin3s7_blk lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e56_memo
 lin3e63_step lin3e65_child lin3e65_lock lin3e67_step lin3e67_lock lin3e35_kap lin3e35_cst lin3e36_deb.
Local Open Scope Z_scope.
Definition k1 (n : nat) : Z := Z.of_N (kapG 1 n).
Definition k3 (n : nat) : Z := Z.of_N (kapG 3 n).
Definition LN_ (n : nat) : Z := Z.of_N (LpN n).
Lemma SW13_k1 n : Z.of_nat (lin3s13_konst.SW13 n) = k1 n.
Proof. rewrite lin3s13_konst.SW13_eq, <- lin3s6_kd.SWQ_eq. unfold k1. rewrite <- SWQ_gen. lia. Qed.
Lemma SW_k1 n : Z.of_nat (lin3d14_kappa.SW n) = k1 n.
Proof. rewrite <- lin3d25_window.SWN_eq, <- lin3s13_konst.SW13_eq. apply SW13_k1. Qed.
Lemma UoQ_k n : (1 <= n)%nat -> lin3s9_uo.UoQ n = 6 * LN_ n - 4 + k1 n - k3 n.
Proof. intro H. rewrite lin3s9_uo.UoQ_eq, (UoN_gen n H). reflexivity. Qed.
Lemma KdF13_k n : (1 <= n)%nat -> lin3s13_konst.KdF13 n = 2 * LN_ n - 2 * Z.of_nat n + 2 - k1 n.
Proof. intro H. rewrite lin3s13_konst.KdF13_eq, <- lin3s6_kd.KdC_eq, (KdC_gen n H). reflexivity. Qed.
Lemma TN13_k P : lin3s13_konst.TN13 P = 2 * Z.of_nat P + 2 + k1 P.
Proof. unfold lin3s13_konst.TN13, lin3d25_window.threshold. rewrite SW13_k1. reflexivity. Qed.
Lemma cAN13_k P : lin3s13_konst.cAN13 P = 6 * Z.of_nat P + 8 + 3 * k1 P.
Proof. unfold lin3s13_konst.cAN13. rewrite TN13_k. lia. Qed.
Lemma cwF_k p : Z.of_N (cwF (KfL p)) = k3 (S p).
Proof. unfold KfL. cbn [cwF]. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma qKv_qK p : (1 <= p)%nat -> qKv (KfL p) = lin3e17_law.qK (p - 1).
Proof.
  intro Hp. unfold KfL. cbn [qKv]. pose proof (lin3e17_law.qK_closed (p - 1)) as E.
  replace (S (S (p - 1))) with (S p) in E by lia.
  replace (2 * 4 ^ Z.of_nat (S p) - 32 - 6 * Z.of_nat (p - 1)) with (Z.of_N (lin3e17_law.qK (p - 1)) * 3) by lia.
  rewrite Z.div_mul by lia. lia.
Qed.
Lemma qKv_k p : (1 <= p)%nat -> 3 * Z.of_N (qKv (KfL p)) = 6 * LN_ p - 24 - 6 * Z.of_nat p.
Proof.
  intro Hp. rewrite (qKv_qK p Hp). pose proof (lin3e17_law.qK_closed (p - 1)) as E.
  replace (S (S (p - 1))) with (S p) in E by lia. pose proof (lin3e17_law.LpN_Z p) as EL. unfold LN_. lia.
Qed.
Lemma absQ_k p : (1 <= p)%nat -> Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) = 6 * LN_ p + Z.of_N (qKv (KfL p)).
Proof.
  intro Hp. rewrite (lin3e22_aend.absQ_G p _ Hp), (qKv_qK p Hp). pose proof (lin3e9_unit.LpN_ge5 p Hp). unfold LN_. lia.
Qed.
Lemma cells0_k n : Z.of_N (lin3s7_blk.cellsW (blkFast (S n) 0)) = 2 + k1 n.
Proof. rewrite blkFast_eq. cbn [blkN N.eqb]. cbv zeta. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl]. unfold k1, kapG. lia. Qed.
Lemma cO0_k P : cO P 0 = 6 * Z.of_nat P + 13 + k1 P.
Proof.
  change 0%N with (N.of_nat 0). rewrite lin3e65_child.cO_dsum, lin3m1_mod4.dsum_phiO_0.
  rewrite Nat2Z.inj_add, SW_k1. lia.
Qed.
Lemma U16c_k n : (1 <= n)%nat -> lin3e16_chk.U16c n 4 = 8 * LN_ n - 2 * Z.of_nat n + 2 - k3 n.
Proof. intro H. rewrite <- lin3e30_gen.U16_fast, (U16_gen n H). reflexivity. Qed.
Lemma cOv_k n : Z.of_nat (lin3m3_ovf.cOvN (S n)) = 2 + k1 (S n) - k1 n.
Proof. rewrite lin3m3_ovf.cOvN_eq. pose proof (cOv_gen n). unfold k1. lia. Qed.
Lemma WA_k p : WA p = 6 * LN_ (S p) + 2.
Proof. unfold WA. apply pow_L. Qed.
Lemma WB_k p : WB p = 6 * LN_ p + 2.
Proof. unfold WB. apply pow_L. Qed.
Lemma FF_k n : FF n = 12 * LN_ n + 4.
Proof. unfold FF. pose proof (lin3e17_law.LpN_Z (S n)) as E. rewrite LpN_S in E. replace (n + 2)%nat with (S (S n)) by lia. unfold LN_. lia. Qed.
Lemma LN_S n : LN_ (S n) = 4 * LN_ n + 1.
Proof. unfold LN_. rewrite LpN_S. lia. Qed.
Local Open Scope N_scope.
Theorem stats m p : S p = pk (S m) ->
  kapG 1 (S p) = N.of_nat p /\ kapG 3 p = N.of_nat p /\ kapG 3 (2 * p + 4) = N.of_nat (2 * p + 6) /\
  kapG 1 (4 * p + 11) = N.of_nat (4 * p + 10) /\ kapG 1 (2 * p + 5) = N.of_nat (2 * p + 6) /\ debc (2 * p + 4) = 4%nat.
Proof.
  intro E. cbn [pk] in E. destruct (Nat.eq_dec m 0) as [->|M].
  - cbn in E. replace p with 58%nat by lia. vm_compute. repeat split; reflexivity.
  - pose proof (LpN_eq m) as EL. pose proof (LpN_lin m) as Hl.
    split; [|split; [|split; [|split; [|split]]]].
    + rewrite (near_P m 1 (S p) 2) by lia. lia.
    + rewrite (near_P m 3 p 1) by lia. lia.
    + rewrite (proj1 (near_B (S m) 3 (2*p+4) 0 ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(rewrite LpN_S; lia))). lia.
    + rewrite (near_P (S m) 1 (4*p+11) 2) by (try rewrite LpN_S; lia). lia.
    + rewrite (proj1 (near_B (S m) 1 (2*p+5) 1 ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(rewrite LpN_S; lia))). lia.
    + apply debc_blkN; [lia|]. exact (proj2 (near_B (S m) 2 (2*p+4) 1 ltac:(lia)
        ltac:(lia) ltac:(lia) ltac:(rewrite LpN_S; lia))).
Qed.
Local Close Scope N_scope.
(* At the width of the table, the offset is fixed by the child
   argument alone. The same calculation includes m=0. *)
Lemma table_offset m p Y : S p = pk (S m) -> Y = 80 * lin3e65_const.aL m + 28 ->
  lin3e67_pre.child_offset p Y (eAz (S m)).
Proof.
  intros E ->. destruct (stats m p E) as (_ & _ & C & D & F & G).
  unfold lin3e67_pre.child_offset, eAz. cbv zeta. rewrite lin3e65_const.aL_S.
  replace (2*p+5)%nat with (S (2*p+4)) by lia.
  rewrite cells0_k, cOv_k, cO0_k, (U16c_k (2*p+4) ltac:(lia)), FF_k.
  replace (S (2*p+4)) with (2*p+5)%nat by lia.
  unfold k1,k3. rewrite C,D,F,G. cbn [pk] in E. unfold lin3e65_const.aL. lia.
Qed.
End lin3e69_lci.

Module lin3e69_easy.
Import lin3k_phi lin3b1_jump lin3d16_seeds lin3e19_cert lin3s7_blk lin3e22_chk lin3e65_const lin3e65_lock lin3e69_lci lin3e35_kap lin3e35_cst
 lin3e36_deb.
Local Open Scope Z_scope.
Lemma Qn_pk m0 p : S p = pk (S m0) -> (4 * p + 11)%nat = pk (S (S m0)).
Proof. cbn [pk Lp]. lia. Qed.
Lemma kOK_KfL p : (1 <= p)%nat -> kOK p (KfL p) = true.
Proof.
  intro Hp. pose proof (qKv_qK p Hp) as EQ. pose proof (lin3e17_law.qK_closed (p - 1)) as E.
  replace (S (S (p - 1))) with (S p) in E by lia. rewrite <- EQ in E.
  unfold kOK. cbv zeta. unfold KfL in *. cbn [EvF cwF qKv gBv cOvv] in *.
  rewrite Z.eqb_refl, !N.eqb_refl. cbn [andb]. rewrite !andb_true_r. apply Z.eqb_eq. exact E.
Qed.
Lemma debB_lv p : debB (2 * p + 4) = true.
Proof. apply debB_all. lia. Qed.
Lemma lvU m0 p : S p = pk (S m0) -> (0 <=? lin3s9_uo.UoQ (4 * p + 11) + zAk (S m0)) = true.
Proof.
  intro E. rewrite (Qn_pk m0 p E). cbn [pk]. apply Z.leb_le.
  set (Q := (46 * Lp (S m0) + 13)%nat). rewrite (UoQ_k Q ltac:(unfold Q; lia)).
  pose proof (kapG_le 3 Q) as H3. pose proof (LpN_lin Q) as HL. unfold k1, k3, LN_, zAk, aL.
  set (x := kapG 1 Q) in *. set (y := kapG 3 Q) in *. set (L := LpN Q) in *. clearbody x y L. lia.
Qed.
Lemma lvK m0 p : S p = pk (S m0) ->
  (lin3s9_uo.UoQ (4 * p + 11 - 1) - lin3s13_konst.KturnF13 (4 * p + 11 - 1) =? -4) = true.
Proof.
  intro E. replace (4 * p + 11 - 1)%nat with (4 * p + 10)%nat by lia. apply Z.eqb_eq.
  assert (E' : S (4 * p + 10) = pk (S (S m0))) by (rewrite <- (Qn_pk m0 p E); lia).
  destruct (stats (S m0) (4 * p + 10) E') as (A & B & _).
  rewrite (UoQ_k (4 * p + 10) ltac:(lia)). unfold lin3s13_konst.KturnF13, lin3m2_rcfg.turn_cost.
  rewrite !TN13_k, Z.shiftl_1_l, pow_L.
  unfold k1, k3, LN_. rewrite A, B. lia.
Qed.
Lemma LpN_16 n : (3 <= n)%nat -> (16 * N.of_nat n <= LpN n)%N.
Proof.
  intro H. induction n as [|n IH]; [lia|]. destruct (Nat.eq_dec n 2) as [->|Hn]; [cbn; lia|].
  rewrite LpN_S. specialize (IH ltac:(lia)). lia.
Qed.
Lemma lvG m0 p : S p = pk (S m0) -> (gBk (S m0) <=? lin3s2_train.pw2 (4 * p + 11)) = true.
Proof.
  intro E. rewrite (Qn_pk m0 p E). cbn [pk]. apply Z.leb_le.
  set (Q := (46 * Lp (S m0) + 13)%nat). unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l, pow_L.
  pose proof (LpN_16 Q ltac:(unfold Q; lia)) as HL. unfold gBk, aL.
  set (L := LpN Q) in *. clearbody L. lia.
Qed.
End lin3e69_easy.

Module lin3e69_seq.
Import lin3k_phi lin3b1_jump lin3d16_epk lin3d16_seeds lin3s7_blk lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step
 lin3e67_lock lin3e69_lci lin3e69_easy lin3e35_kap.
Local Open Scope N_scope.
(* After the common A...ACDB prefix, the low digits are D's up to
   the zero block. Only the length of that last block varies. *)
Lemma fresh_stats k n t :
  (2 <= k)%nat -> (length t <= k)%nat -> blkN (length t) 0 = t ->
  N.of_nat n + 2 = 46 * LpN k + 14 + N.of_nat (length t) ->
  kapG 3 n + N.of_nat (length t) = N.of_nat n + cellsW t /\
  (Ev (blkN n (LpN n - 3)) = 4 ^ Z.of_nat (S n) - 46 * 4 ^ Z.of_nat (S k) + Ev t)%Z.
Proof.
  intros Hk Ht Zero E. pose proof (LpN_lin k) as Hl.
  set (r := (n - (k + 3))%nat). set (j := (k - length t)%nat).
  assert (En : n = (r + S (S (S k)))%nat) by (unfold r; lia).
  assert (Ek : k = (j + length t)%nat) by (unfold j; lia).
  assert (W : blkN n (LpN n - 3) = (repeat pA r ++ [pC; pD; pB] ++ repeat pD j) ++ t).
  { rewrite (top_CDB k 3 n (N.of_nat j)) by lia.
    destruct (pad_digits k (length t) 0 (N.of_nat j) Ht
      ltac:(pose proof (LpN_pos (length t)); lia) ltac:(lia)) as [_ D].
    rewrite D, Zero, <- !app_assoc. reflexivity. }
  unfold kapG. rewrite W. split.
  - rewrite !cellsW_app, !cellsW_rep. cbn [cellsW ccl]. lia.
  - rewrite Ev_app by (apply NF_app; split; [apply NF_repA|]; apply NF_app; split; [repeat constructor | apply lin3e19_can.NF_repD]).
    pose proof (Tv_runA r ([pC; pD; pB] ++ repeat pD j)) as D.
    rewrite length_app, repeat_length, (Tv_app [pC; pD; pB]), repeat_length, lin3e19_can.Tv_repD in D.
    change (Tv [pC; pD; pB]) with 72 in D. change (length [pC; pD; pB]) with 3%nat in D.
    assert (V : Tv (repeat pA r ++ [pC; pD; pB] ++ repeat pD j) + 46 * 4 ^ N.of_nat (S j) =
                4 ^ N.of_nat (S (r + (3 + j)))).
    { change (3+j)%nat with (S (S (S j))) in D |- *. rewrite !pow4_S in D. rewrite !pow4_S. clear - D. lia. }
    apply (f_equal Z.of_N) in V. rewrite N2Z.inj_add, N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z in V.
    change (Z.of_N 46) with 46%Z in V. change (Z.of_N 4) with 4%Z in V.
    replace (Z.of_nat (S n)) with (Z.of_nat (length t) + Z.of_nat (S (r + (3+j))))%Z by lia.
    replace (Z.of_nat (S k)) with (Z.of_nat (length t) + Z.of_nat (S j))%Z by lia.
    rewrite !Z.pow_add_r by lia. rewrite <- V. ring.
Qed.
Local Open Scope Z_scope.
Lemma double_power p n : 4 ^ Z.of_nat (2 * p + n) =
  4 ^ Z.of_nat n * (4 ^ Z.of_nat p * 4 ^ Z.of_nat p).
Proof.
  replace (Z.of_nat (2 * p + n)) with (Z.of_nat n + (Z.of_nat p + Z.of_nat p)) by lia.
  rewrite !Z.pow_add_r by lia. reflexivity.
Qed.
Theorem stats2 m0 p : (1 <= m0)%nat -> S p = pk (S m0) ->
  kapG 1 p = (N.of_nat p + 2)%N /\ kapG 3 (S p) = (N.of_nat p + 2)%N /\
  Ev (blkN (S p) (LpN (S p) - 3)) = 4 ^ Z.of_nat (S (S p)) - 46 * 4 ^ Z.of_nat (S m0) - 4.
Proof.
  intros Hm E. cbn [pk] in E. destruct (Nat.eq_dec m0 1) as [->|Hm1].
  - cbn in E. replace p with 242%nat by lia. split; [|split]; [apply N.eqb_eq|apply N.eqb_eq|apply Z.eqb_eq]; vm_cast_no_check (eq_refl true).
  - pose proof (LpN_eq m0) as EL. pose proof (LpN_lin m0) as Hl.
    destruct (fresh_stats m0 (S p) [pDp] ltac:(lia) ltac:(cbn;lia)
      eq_refl ltac:(change (N.of_nat (length [pDp])) with 1%N;lia)) as [C V].
    cbn [length cellsW ccl] in C. change (Ev [pDp]) with (-4) in V.
    split; [rewrite (regular_width m0 0 p 1 0) by (try change (LpN 0) with 1%N; lia); lia|].
    split; lia.
Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Lemma lev_p : S p = pk (S m0). Proof. destruct HL as (E & _). exact E. Qed.
Lemma lev_pa : Z.of_nat p = 46 * a + 12.
Proof. pose proof lev_p as E. cbn [pk] in E. unfold aL. lia. Qed.
Lemma lev_a4 : 3 * a + 1 = 4 ^ Z.of_nat (S m0).
Proof. pose proof (lin3k_phi.Lp_Z m0). unfold aL. lia. Qed.
Lemma lev_L4 : 3 * L + 1 = 4 ^ Z.of_nat (S p).
Proof. pose proof (lin3e17_law.LpN_Z p). unfold LN_. lia. Qed.
Lemma lev_am : 4 * Z.of_nat m0 + 1 <= a.
Proof. pose proof (lin3d16_epk.Lp_ge4 m0). unfold aL. lia. Qed.
Lemma lev_Lp : 16 * Z.of_nat p <= L.
Proof. pose proof lev_pa. pose proof lev_am. pose proof (LpN_16 p ltac:(lia)). unfold LN_. lia. Qed.
Theorem levC : cUA c = 24 * L /\ cUB c = 6 * L - 2 /\ cCA c = 9 * Z.of_nat p + 14 /\ cCB c = 9 * Z.of_nat p + 14 /\
  cTA c = 3 * Z.of_nat p + 4 /\ cTB c = 3 * Z.of_nat p + 4 /\ cKd c = 2 * L - 3 * Z.of_nat p /\
  WA p = 24 * L + 8 /\ WB p = 6 * L + 2.
Proof.
  destruct HN as (Hp & _ & _ & HC). pose proof lev_p as E.
  destruct (stats m0 p E) as (A & B & _). destruct (stats2 m0 p Hm E) as (A2 & B2 & _).
  unfold cstOK in HC. repeat (apply andb_prop in HC as [HC ?]).
  repeat match goal with Hx : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in Hx end.
  repeat match goal with Hx : _ = _ ?f |- _ => rewrite <- Hx; clear Hx end.
  rewrite (UoQ_k (S p) ltac:(lia)), (UoQ_k p Hp), !cAN13_k, !TN13_k, (KdF13_k p Hp), WA_k, WB_k, LN_S.
  unfold k1, k3. rewrite A, B, A2, B2. repeat split; lia.
Qed.
Theorem z_closed i : 15 * zA p c gA gB i = - (3312 + 5760 * a) * 16 ^ Z.of_nat i - 678 - 2310 * a /\
  zB p c gA gB i = - 228 - 770 * a - 6 * L - 4 * zA p c gA gB i.
Proof.
  destruct levC as (EUA & EUB & ECA & ECB & _ & _ & _ & EWA & EWB).
  destruct HL as (_ & EgB & EgA). unfold gBk, zAk in *.
  induction i as [|i [IH1 IH2]].
  - change (zA p c gA gB 0) with (gA - cUA c). change (zB p c gA gB 0) with (gB - cUB c).
    change (16 ^ Z.of_nat 0) with 1. lia.
  - rewrite zB_S, zA_S. unfold stA, stB. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite ECA, ECB, EWA, EWB. set (E := 16 ^ Z.of_nat i) in *. set (za := zA p c gA gB i) in *. set (zb := zB p c gA gB i) in *.
    clearbody E za zb. split; lia.
Qed.
Lemma z_even i : Z.even (zA p c gA gB i) = true /\ Z.even (zB p c gA gB i) = true.
Proof.
  assert (HA : Z.even (zA p c gA gB i) = true).
  { induction i as [|i IH].
    - destruct HL as (_ & _ & EgA). change (zA p c gA gB 0) with (gA - cUA c). rewrite EgA. unfold zAk.
      replace (-266 - 538 * a) with (2 * (-133 - 269 * a)) by lia. rewrite Z.even_mul. reflexivity.
    - destruct (z_closed i) as [E1 _]. destruct (z_closed (S i)) as [E2 _].
      rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia.
      replace (zA p c gA gB (S i)) with (2 * (8 * zA p c gA gB i + 339 + 1155 * a)) by lia. rewrite Z.even_mul. reflexivity. }
  split; [exact HA|]. destruct (z_closed i) as [_ E2]. rewrite E2.
  replace (-228 - 770 * a - 6 * L - 4 * zA p c gA gB i) with (2 * (-114 - 385 * a - 3 * L - 2 * zA p c gA gB i)) by lia.
  rewrite Z.even_mul. reflexivity.
Qed.
Lemma pw_i i : (3 * a + 1) * 16 ^ Z.of_nat i = 4 ^ Z.of_nat (m0 + 1 + 2 * i).
Proof.
  rewrite lev_a4. replace (Z.of_nat (m0 + 1 + 2 * i)) with (Z.of_nat (S m0) + 2 * Z.of_nat i) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma step_true i : (2 * i + m0 + 5 <= p)%nat -> affOK p c gA gB i = true.
Proof.
  intro Hi. destruct levC as (EUA & EUB & ECA & ECB & ETA & ETB & _ & EWA & EWB).
  unfold affOK.
  destruct (z_closed i) as [A1 B1]. destruct (z_closed (S i)) as [A2 B2].
  destruct (z_even i) as [VA VB].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in A2 by lia.
  pose proof (pw_i i) as PW. pose proof lev_L4 as L4. pose proof lev_pa as Pa. pose proof lev_am as Am. pose proof lev_Lp as Lp16.
  assert (PB : 1024 * ((3 * a + 1) * 16 ^ Z.of_nat i) <= 3 * L + 1).
  { rewrite PW, L4. change 1024 with (4 ^ 5). rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; (clear - Hi;lia). }
  assert (E1 : 1 <= 16 ^ Z.of_nat i) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (AE : a <= a * 16 ^ Z.of_nat i) by (clear - Am E1 Hi Hm L4 Lp16 Pa;nia).
  unfold mok. rewrite VA, VB, EUA, EUB, ECA, ECB, ETA, ETB, EWA, EWB.
  set (E := 16 ^ Z.of_nat i) in *. set (ae := a * E) in *.
  set (za := zA p c gA gB i) in *. set (zb := zB p c gA gB i) in *. set (za' := zA p c gA gB (S i)) in *. set (zb' := zB p c gA gB (S i)) in *.
  replace ((3 * a + 1) * E) with (3 * ae + E) in PB by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * (16 * E)) with (- 52992 * E - 92160 * ae) in A2 by (unfold ae; ring).
  clearbody E ae za zb za' zb'. clear PW VA VB.
  repeat (apply andb_true_intro; split); try reflexivity; apply Z.leb_le; lia.
Qed.
Theorem kOf_val : kOf l = ((p - m0 - 5) / 2 + 1)%nat.
Proof.
  pose proof lev_pa as Pa. pose proof lev_am as Am.
  assert (Width : (3 * p + 10 = 46 * 2 ^ (2 * S m0))%nat).
  { apply Nat2Z.inj. rewrite (Nat2Z.inj_mul 46), Nat2Z.inj_pow, (Nat2Z.inj_mul 2), Z.pow_mul_r by lia.
    change (Z.of_nat 2 ^ Z.of_nat 2) with 4. rewrite <- lev_a4. lia. }
  unfold kOf. rewrite Width, Nat.log2_mul_pow2 by lia.
  change (Nat.log2 46) with 5%nat.
  pose proof (Nat.div_mod_eq (p-m0-5) 2). pose proof (Nat.mod_upper_bound (p-m0-5) 2 ltac:(lia)).
  pose proof (Nat.div_mod_eq (2*p+1-(2*S m0+5)) 4).
  pose proof (Nat.mod_upper_bound (2*p+1-(2*S m0+5)) 4 ltac:(lia)). lia.
Qed.
Theorem kOf_aff : affineTo p c gA gB (kOf l).
Proof.
  intros i Hi. apply step_true. rewrite kOf_val in Hi. pose proof lev_pa. pose proof lev_am.
  pose proof (Nat.div_mod_eq (p-m0-5) 2). lia.
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e69_seq.

Module lin3e69_stop.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e22_chk lin3e23_seq lin3e29_chain lin3e56_memo lin3e63_step lin3e65_const lin3e65_tp lin3e65_lock
 lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq lin3r14_win.
Local Open Scope Z_scope.
Definition rp (x y : ps) := lin3e35_wok.alt x y [].
Lemma rp_len x y t : length (rp x y t) = (2 * t)%nat.
Proof. unfold rp. rewrite lin3e35_wok.alt_len, Nat.add_0_r. reflexivity. Qed.
Lemma p4_2 t : (4 ^ N.of_nat (2 * t) = 16 ^ N.of_nat t)%N.
Proof. replace (N.of_nat (2 * t)) with (2 * N.of_nat t)%N by lia. rewrite N.pow_mul_r. reflexivity. Qed.
Local Open Scope N_scope.
(* Each repeated pair multiplies the adjusted value by 16.
   The prefix and tail determine the two constants. *)
Lemma pair_Tv u x y m t a b c :
  let d := 4 * tdg x + tdg y in
  a = 4 ^ N.of_nat (length t) * (15 * Tv u + 4 * d) ->
  15 * Tv t + c = b + d * 4 ^ N.of_nat (S (length t)) ->
  15 * Tv (u ++ rp x y m ++ t) + c = a * 16 ^ N.of_nat m + b.
Proof.
  unfold rp. rewrite lin3e35_wok.alt_app, <- p4_2. apply lin3e35_wok.alt_Tv.
Qed.
Definition Vw (r : nat) : list ps := [pD; pA; pC] ++ rp pD pB r ++ [pD].
Definition Uw (t : nat) : list ps := [pC; pC] ++ rp pA pD t ++ [pA].
Lemma Tv_Uw t : 15 * Tv (Uw t) + 12 = 1392 * 16 ^ N.of_nat t.
Proof. rewrite <- (N.add_0_r (1392 * _)). apply pair_Tv; reflexivity. Qed.
Lemma Tv_UV t r : 15 * Tv (Uw t ++ Vw r) + 32 =
  1392 * 16 ^ N.of_nat (t + r + 2) + 80 * 16 ^ N.of_nat r.
Proof.
  assert (E : 15 * Tv (Vw r) + 32 = 3152 * 16 ^ N.of_nat r).
  { rewrite <- (N.add_0_r (3152 * _)). apply pair_Tv; reflexivity. }
  assert (L : length (Vw r) = (2 * r + 4)%nat).
  { unfold Vw. rewrite !length_app, rp_len. cbn [length]. lia. }
  rewrite Tv_app, L, !Nat2N.inj_add, !N.pow_add_r, p4_2.
  change (4 ^ N.of_nat 4) with 256. change (16 ^ N.of_nat 2) with 256.
  pose proof (Tv_Uw t). nia.
Qed.


Lemma gdb_pair x y n v : gdb [x; y] = true -> gdb v = true -> gdb (rp x y n ++ v) = true.
Proof. unfold rp. rewrite lin3e35_wok.alt_app. apply lin3e35_wok.gdb_alt. Qed.
Lemma win_low u x v : NF (x :: v) -> x <> pA ->
  lowW (Tv (u ++ x :: v)) (S (length v)) = x :: v /\
  negb ((Tv (u ++ x :: v) / 4 ^ N.of_nat (S (length v))) mod 4 =? 3) = true.
Proof.
  intros H Hx. split; [exact (lowW_eq (S (length v)) u (x :: v) H eq_refl)|].
  rewrite Tv_digit. destruct x; try congruence; reflexivity.
Qed.
Lemma window_Vw t r w : gdb w = true ->
  winOK (Tv ((Uw t ++ Vw r) ++ w)) (2 * r + 4 + length w) = true.
Proof.
  intro H. unfold Vw. rewrite <- !app_assoc. cbn [app].
  set (v := pA :: pC :: rp pD pB r ++ pD :: w).
  assert (G : gdb (pD :: v) = true).
  { unfold v. cbn [gdb]. rewrite (gdb_pair pD pB r (pD :: w) eq_refl); [reflexivity|].
    apply gdb_cons; [tauto|exact H]. }
  destruct (gdb_ok _ G) as (F & _ & O).
  destruct (win_low (Uw t) pD v F ltac:(discriminate)) as [W D]. unfold winOK.
  replace (2 * r + 4 + length w)%nat with (S (length v))
    by (unfold v; cbn [length]; rewrite length_app, rp_len; cbn [length]; lia).
  rewrite W, D, O. reflexivity.
Qed.
Local Open Scope Z_scope.
Lemma mul_ge5 a E : 5 <= a -> 0 <= E -> 5 * E <= a * E.
Proof. intros. nia. Qed.
Lemma mul_ge1 a E : 0 <= a -> 1 <= E -> a <= a * E.
Proof. intros. nia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation K := (KfL (lp l)).
Local Notation G := (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))).
Local Notation T := (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l)))).
Lemma kOf_par : (Nat.odd m0 = true -> (2 * k + m0 + 3 = p)%nat) /\ (Nat.even m0 = true -> (2 * k + m0 + 4 = p)%nat).
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. rewrite (kOf_val m0 l Hm HN HL).
  pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. pose proof (Nat.mod_upper_bound (p - m0 - 5) 2 ltac:(lia)) as D2.
  split; intro H.
  - apply Nat.odd_spec in H. destruct H as [j Ej]. lia.
  - apply Nat.even_spec in H. destruct H as [j Ej]. lia.
Qed.
Lemma kOf_ge2 : (2 <= k)%nat.
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. rewrite (kOf_val m0 l Hm HN HL).
  pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. pose proof (Nat.mod_upper_bound (p - m0 - 5) 2 ltac:(lia)) as D2. lia.
Qed.
Lemma Skk : S kk = k. Proof. pose proof kOf_ge2. lia. Qed.
Lemma pw_k : (Nat.odd m0 = true -> 64 * ((3 * a + 1) * 16 ^ Z.of_nat k) = 3 * L + 1) /\
             (Nat.even m0 = true -> 256 * ((3 * a + 1) * 16 ^ Z.of_nat k) = 3 * L + 1).
Proof.
  destruct kOf_par as [Po Pe]. rewrite (pw_i m0 l Hm HN HL k), (lev_L4 m0 l Hm HN HL).
  split; intro H; [specialize (Po H); change 64 with (4 ^ 3) | specialize (Pe H); change 256 with (4 ^ 4)];
    rewrite <- Z.pow_add_r by lia; f_equal; lia.
Qed.
Lemma EvF_lv : EvF K = 4 * (3 * L + 1) - 46 * (3 * a + 1) - 4 /\ Z.of_N (cwF K) = Z.of_nat p + 2.
Proof.
  destruct (stats2 m0 p Hm (lev_p m0 l Hm HN HL)) as (_ & B & C). split.
  - unfold KfL. cbn [EvF]. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq, C, (lev_a4 m0 l Hm HN HL).
    pose proof (lev_L4 m0 l Hm HN HL) as L4. rewrite (Nat2Z.inj_succ (S p)), Z.pow_succ_r by lia. lia.
  - rewrite cwF_k. unfold k3. rewrite B. lia.
Qed.
Lemma G_val : 0 < 24 * L + zA p c gA gB k /\ Z.of_N G = 24 * L + zA p c gA gB k.
Proof.
  destruct (levC m0 l Hm HN HL) as (EUA & _). destruct (z_closed m0 l Hm HN HL k) as [A1 _].
  destruct pw_k as [Po Pe]. pose proof (lev_am m0 l Hm HN HL) as Am.
  assert (E1 : 1 <= 16 ^ Z.of_nat k) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (HP : 64 * ((3 * a + 1) * 16 ^ Z.of_nat k) <= 3 * L + 1).
  { destruct (Nat.odd m0) eqn:Ho; [rewrite (Po eq_refl); lia|].
    assert (He : Nat.even m0 = true) by (rewrite <- Nat.negb_odd, Ho; reflexivity). specialize (Pe He).
    assert (0 <= (3 * a + 1) * 16 ^ Z.of_nat k) by (apply Z.mul_nonneg_nonneg; lia). lia. }
  assert (H0 : 0 < 24 * L + zA p c gA gB k).
  { set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
    replace ((3 * a + 1) * E) with (3 * ae + E) in HP by (unfold ae; ring).
    replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
    assert (AE : a <= ae) by (unfold ae; apply mul_ge1; lia).
    set (za := zA p c gA gB k) in *. clearbody E ae za. lia. }
  split; [exact H0|]. unfold GsL. rewrite Skk, EUA. lia.
Qed.
Theorem T_val : T = - zA p c gA gB k - 138 * a - 42.
Proof.
  destruct G_val as [_ EG]. destruct EvF_lv as [EE _]. unfold TsZ. rewrite EG, EE.
  pose proof (lev_L4 m0 l Hm HN HL) as L4. rewrite (Nat2Z.inj_succ (S p)), Z.pow_succ_r by lia. lia.
Qed.
Theorem y_odd : Nat.odd m0 = true -> 15 * (T - 2 * 4 ^ Z.of_nat (S p)) = 1392 * 16 ^ Z.of_nat k + 48 + 240 * a.
Proof.
  intro Ho. rewrite T_val. destruct (z_closed m0 l Hm HN HL k) as [A1 _]. destruct pw_k as [Po _]. specialize (Po Ho).
  rewrite <- (lev_L4 m0 l Hm HN HL).
  set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
  replace ((3 * a + 1) * E) with (3 * ae + E) in Po by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  set (za := zA p c gA gB k) in *. clearbody E ae za. lia.
Qed.
Lemma leading_units y n j (b : N) : (j < n)%nat ->
  winOK (y + b * 4 ^ N.of_nat n) j = winOK y j.
Proof.
  intro H. rewrite <- (winOK_mod _ j n H), N.Div0.mod_add. apply winOK_mod, H.
Qed.
Theorem stopB_odd g : Nat.odd m0 = true -> (4100 <= g)%N ->
  lin3e29_chain.stopB p (m0 + 5) (m0 + 5) K G g = true.
Proof.
  intros Ho Hg. pose proof (y_odd Ho) as EY. destruct kOf_par as [Po _]. specialize (Po Ho).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. pose proof (lev_a4 m0 l Hm HN HL) as A4.
  pose proof (lev_L4 m0 l Hm HN HL) as L4. destruct pw_k as [PK _]. specialize (PK Ho). destruct G_val as [G0 EG].
  apply Nat.odd_spec in Ho. destruct Ho as [j Ej].
  set (r := S j). set (t := (k - r - 2)%nat).
  assert (Ek : (t + r + 2 = k)%nat) by (unfold t, r; (clear - Am EY Ej Hm L4 PK Pa Po r;lia)).
  set (W := Uw t ++ Vw r).
  assert (ER : 16 ^ Z.of_nat r = 3 * a + 1).
  { rewrite A4. replace 16 with (4 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia. f_equal. unfold r. lia. }
  assert (EW : Z.of_N (Tv W) = TsZ p K G - 2 * 4 ^ Z.of_nat (S p)).
  { pose proof (Tv_UV t r) as E. fold W in E. rewrite Ek in E. apply (f_equal Z.of_N) in E.
    rewrite !N2Z.inj_add, !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z in E.
    change (Z.of_N 15) with 15 in E. change (Z.of_N 32) with 32 in E. change (Z.of_N 1392) with 1392 in E.
    change (Z.of_N 80) with 80 in E. change (Z.of_N 16) with 16 in E. rewrite ER in E. clear - E EY Ek Hm L4 W r t;lia. }
  assert (EYN : Z.to_N (TsZ p K G) = (Tv W + 2 * 4 ^ N.of_nat (S p))%N).
  { pose proof (lin3e29_chain.p4_Z (S p)) as P4. (clear - EW W r t; lia). }
  assert (Q7 : (0 <=? TsZ p K G) = true) by (apply Z.leb_le; lia).
  set (Y := Z.to_N (TsZ p K G)) in *.
  assert (Q8 : (8 * 4 ^ N.of_nat (S p) <=? 15 * Y)%N = true) by (apply N.leb_le; lia).
  assert (Q9 : (Y mod 4 =? 0)%N = true).
  { apply N.eqb_eq. rewrite EYN, pow4_S.
    replace (2 * (4 * 4 ^ N.of_nat p))%N with (2 * 4 ^ N.of_nat p * 4)%N by lia.
    rewrite N.Div0.mod_add. apply Tv_mod4. }
  assert (Q10 : (Y + 2 <? 4 * 4 ^ N.of_nat (S p))%N = true).
  { apply N.ltb_lt. pose proof (lin3e29_chain.p4_Z (S p)) as P4.
    set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
    replace ((3 * a + 1) * E) with (3 * ae + E) in PK by (unfold ae; ring).
    assert (AE1 : a <= ae) by (unfold ae; apply mul_ge1; (first [clear - E Pa r; lia | clear - E r; lia | lia])).
    clearbody E ae. lia. }
  pose proof (window_Vw t r [] eq_refl) as Q12.
  fold W in Q12. rewrite app_nil_r in Q12.
  replace (2 * r + 4 + length (@nil ps))%nat with (m0 + 5)%nat in Q12 by (cbn [length]; unfold r; lia).
  assert (Q15 : (1 <=? G)%N = true) by (apply N.leb_le; clear - G0 EG;lia).
  assert (Q6 : (4 * N.of_nat (S (S p) + p) + 7 <=? 4 ^ N.of_nat (m0 + 5))%N = true).
  { apply N.leb_le. pose proof (lin3e29_chain.p4_Z (m0 + 5)) as P4.
    replace (Z.of_nat (m0 + 5)) with (Z.of_nat (S m0) + 4) in P4 by lia. rewrite Z.pow_add_r, <- A4 in P4 by (clear - Hm;lia). change (4 ^ 4) with 256 in P4. (clear - Pa P4;lia). }
  unfold lin3e29_chain.stopB, lin3e55_off.markerB. cbv zeta. fold Y.
  rewrite (pow4_S (S p)), Q6, Q7, Q8, Q9, Q10, Q15, EYN, leading_units by lia. rewrite Q12.
  replace (4100 <=? g)%N with true by (symmetry; apply N.leb_le; exact Hg).
  rewrite !andb_true_r. repeat (apply andb_true_intro; split); apply Nat.leb_le; (first [clear - Am Ek Pa Po r t; lia | clear - r; lia | clear - Am Pa r; lia | clear - Ek Po r t; lia | lia]).
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e69_stop.

Module lin3e69_size.
Import lin3b1_jump lin3e16_child lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e29_first lin3e29_chain lin3e29_m3 lin3e29_p4 lin3e56_memo
 lin3e63_step lin3e65_const lin3e65_child lin3e65_tp lin3e65_lock lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq lin3e69_stop.
Local Open Scope Z_scope.
Lemma pow16_15 n : exists q, 0 <= q /\ 16 ^ Z.of_nat n = 15 * q + 1.
Proof.
  induction n as [|n [q [Hq IH]]]; [exists 0; split; [lia|reflexivity]|].
  exists (16 * q + 1). rewrite Nat2Z.inj_succ, Z.pow_succ_r, IH by lia. lia.
Qed.
Lemma FF_16 n : FF (2 * n) = 16 ^ Z.of_nat (n + 1).
Proof. unfold FF. replace (Z.of_nat (2 * n + 2)) with (2 * Z.of_nat (n + 1)) by lia. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Lemma sq_lb F Q : F = 4096 * Q -> 1 <= Q -> 16000 * Q <= F * F.
Proof. intros -> H. nia. Qed.
Lemma pow4_sq n : 16 ^ Z.of_nat n = 4 ^ Z.of_nat n * 4 ^ Z.of_nat n.
Proof. change 16 with (4 * 4). apply Z.pow_mul_l. Qed.
Lemma mul_le_bd x y b : 0 <= x -> 0 <= y -> y <= b -> 0 <= x * y /\ x * y <= x * b.
Proof. intros. split; nia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation K := (KfL (lp l)).
Local Notation G := (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))).
Local Notation T := (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l)))).
Local Notation Sv := (EvES (lp l) (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))) + 2)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Lemma zk_rel : zA p c gA gB k = 16 * zA p c gA gB kk + 678 + 2310 * a /\ zB p c gA gB kk = - 228 - 770 * a - 6 * L - 4 * zA p c gA gB kk.
Proof.
  destruct (z_closed m0 l Hm HN HL kk) as [A1 B1]. destruct (z_closed m0 l Hm HN HL (S kk)) as [A2 _].
  rewrite (Skk m0 l Hm HN HL) in A2. split; [|exact B1].
  rewrite <- (Skk m0 l Hm HN HL) in A2 at 2. rewrite Nat2Z.inj_succ, Z.pow_succ_r in A2 by lia.
  set (X := - (3312 + 5760 * a) * 16 ^ Z.of_nat kk) in *.
  replace (- (3312 + 5760 * a) * (16 * 16 ^ Z.of_nat kk)) with (16 * X) in A2 by (unfold X; ring).
  clearbody X. lia.
Qed.
Lemma T_bd : 0 <= T /\ T + 2 <= 8 * (3 * L + 1).
Proof.
  rewrite (T_val m0 l Hm HN HL). destruct (G_val m0 l Hm HN HL) as [G0 _].
  destruct (z_closed m0 l Hm HN HL k) as [A1 _]. pose proof (lev_am m0 l Hm HN HL) as Am.
  assert (E1 : 1 <= 16 ^ Z.of_nat k) by (apply (Z.pow_le_mono_r 16 0); lia).
  set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  assert (AE1 : a <= ae) by (unfold ae; apply mul_ge1; lia).
  set (za := zA p c gA gB k) in *. clearbody E ae za. lia.
Qed.
Lemma Q_bd : 3 * L + 1 <= Q /\ 2208 * a + 577 <= Q /\ 4 ^ Z.of_nat p * 4 = 3 * L + 1.
Proof.
  pose proof (lev_L4 m0 l Hm HN HL) as L4. pose proof (lev_Lp m0 l Hm HN HL) as Lp16. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in L4 by lia. rewrite pow4_sq.
  set (P4 := 4 ^ Z.of_nat p) in *. clearbody P4.
  assert (P4 * 4 <= P4 * P4) by nia. lia.
Qed.
Lemma Sv_bd : 273 * Q - 6 <= Sv /\ Sv <= 4370 * Q.
Proof.
  destruct T_bd as [T0 T1]. destruct Q_bd as (_ & _ & E4). unfold EvES.
  rewrite pow4_sq in *. set (P4 := 4 ^ Z.of_nat p) in *.
  destruct (mul_le_bd P4 (T + 2) (8 * (3 * L + 1)) ltac:(unfold P4; apply Z.pow_nonneg; lia) ltac:(lia) T1) as [U0 U1].
  replace (1920 * P4 * (T + 2)) with (1920 * (P4 * (T + 2))) by ring.
  replace (P4 * (8 * (3 * L + 1))) with (32 * (P4 * P4)) in U1 by (rewrite <- E4; ring).
  set (U := P4 * (T + 2)) in *. set (QQ := P4 * P4) in *. clearbody U QQ. lia.
Qed.
Lemma eEnd_val h : eEnd p c gA gB kk h = h + T - 30 * L - 218 * a - 72.
Proof.
  destruct (levC m0 l Hm HN HL) as (_ & _ & _ & ECB & _ & _ & _ & _ & EWB). destruct zk_rel as [R1 R2].
  pose proof (lev_pa m0 l Hm HN HL) as Pa.
  unfold eEnd. rewrite (T_val m0 l Hm HN HL), EWB, ECB, R2, R1. lia.
Qed.
Lemma aSZ_val : aSZ p K G = Sv + 32 * L - T + 16.
Proof.
  destruct (G_val m0 l Hm HN HL) as [_ EG]. destruct (EvF_lv m0 l Hm HN HL) as [_ Ecw]. destruct HN as (Hp & _).
  pose proof (qKv_k p Hp) as Eq. pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (T_val m0 l Hm HN HL) as ET.
  unfold aSZ. rewrite Ecw, EG, N2Z.inj_add, N2Z.inj_mul. fold L. change (Z.of_N 6) with 6.
  set (q := Z.of_N (qKv K)) in *. set (za := zA p c gA gB k) in *. set (tt := T) in *. set (ss := Sv). clearbody q za tt ss. lia.
Qed.
Lemma Fb2_val : Z.of_N (Fb2L p c K gA gB kk) = Sv - 80 * a - 22 /\ 4100 <= Sv - 80 * a - 22.
Proof.
  destruct (levC m0 l Hm HN HL) as (_ & _ & _ & _ & _ & _ & EKd & _). destruct Sv_bd as [S0 _]. destruct Q_bd as (_ & Q1 & _).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  unfold Fb2L, FbE. rewrite eEnd_val, aSZ_val, EKd.
  set (ss := Sv) in *. set (qq := Q) in *. set (tt := T). clearbody ss qq tt. lia.
Qed.
Theorem Yg_val : YgL p c K gA gB kk = 80 * a + 28.
Proof. destruct Fb2_val as [E _]. unfold YgL, lin3e29_p4.YgZ. fold (Fb2L p c K gA gB kk). rewrite E. change (Z.of_nat 2) with 2. lia. Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e69_size.

Module lin3e72_lev.
Import lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_comp lin3d16_seeds lin3d25_window lin3e16_child lin3e19_cert lin3s7_blk lin3e15_psi lin3e69_lci
 lin3e69_seq lin3e35_kap lin3e35_cst lin3m3_reent.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Theorem statsE m0 p : (2 <= m0)%nat -> S p = pk (S m0) ->
  k1 (p - 1) = Z.of_nat p /\ k3 (p - 1) = Z.of_nat p - 2 /\ k1 p = Z.of_nat p + 2 /\ k3 p = Z.of_nat p /\
  k1 (S p) = Z.of_nat p /\ k3 (S p) = Z.of_nat p + 2 /\ k1 (S (S p)) = Z.of_nat p + 2 /\ k3 (S (S p)) = Z.of_nat p + 4 /\
  k1 (2 * p + 4) = 2 * Z.of_nat p + 4 /\ k3 (2 * p + 4) = 2 * Z.of_nat p + 6 /\ k1 (2 * p + 5) = 2 * Z.of_nat p + 6 /\
  debc (2 * p + 4) = 4%nat /\
  Ev (blkN (S (S p)) (LpN (S (S p)) - 3)) = 4 ^ Z.of_nat (p + 3) - 46 * 4 ^ Z.of_nat (S m0) - 8.
Proof.
  intros Hm E. destruct (stats m0 p E) as (A & B & C & _ & F & G). destruct (stats2 m0 p ltac:(clear - Hm;lia) E) as (A2 & B2 & _).
  cbn [pk] in E. pose proof (LpN_eq m0) as EL. pose proof (LpN_lin m0) as Hl.
  unfold k1, k3. rewrite A, B, C, F, A2, B2.
  rewrite (regular_width m0 0 (p - 1) 1 1) by (try change (LpN 0) with 1%N; lia).
  rewrite (near_P m0 3 (p - 1) 2) by lia.
  rewrite (near_P m0 1 (S (S p)) 1) by lia.
  destruct (fresh_stats m0 (S (S p)) [pDp;pB] Hm ltac:(cbn;lia)
    eq_refl ltac:(change (N.of_nat (length [pDp;pB])) with 2%N;lia)) as [C3 V].
  cbn [length cellsW ccl] in C3. change (Ev [pDp;pB]) with (-8) in V.
  rewrite (proj1 (near_B (S m0) 1 (2*p+4) 2 ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(rewrite LpN_S; lia))), V.
  replace (Z.of_nat (S (S (S p)))) with (Z.of_nat (p + 3)) by lia.
  repeat split; (clear - E EL G Hl Hm C3;lia).
Qed.
Lemma UoN_k n : (1 <= n)%nat -> UoN n = 6 * LN_ n - 4 + k1 n - k3 n.
Proof. intro H. exact (UoN_gen n H). Qed.
Lemma TN_k P : TN P = 2 * Z.of_nat P + 2 + k1 P.
Proof. rewrite <- lin3s13_konst.TN13_eq. apply TN13_k. Qed.
Lemma c1N_k P : lin3d39_inst.c1N P = 2 * Z.of_nat P + k1 P + 4.
Proof. unfold lin3d39_inst.c1N. rewrite TN_k. lia. Qed.
Lemma betaN_k P : lin3d39_inst.betaN P = k1 (S P) - 4 * k1 P - 6 * Z.of_nat P - 6.
Proof. unfold lin3d39_inst.betaN. rewrite !c1N_k. lia. Qed.
Lemma cAN_k P : lin3d39_inst.cAN P = 6 * Z.of_nat P + 8 + 3 * k1 P.
Proof. unfold lin3d39_inst.cAN. rewrite TN_k. lia. Qed.
Lemma pw2_k n : lin3s2_train.pw2 n = 6 * LN_ n + 2.
Proof. unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. apply pow_L. Qed.
Lemma KturnF_k n : lin3m2_rcfg.KturnF n = 6 * LN_ n - k1 (S n) + k1 n.
Proof. unfold lin3m2_rcfg.KturnF, lin3m2_rcfg.turn_cost. rewrite Z.shiftl_1_l, pow_L, !TN_k. unfold LN_. lia. Qed.
Lemma KdC_k n : (1 <= n)%nat -> lin3s6_kd.KdC n = 2 * LN_ n - 2 * Z.of_nat n + 2 - k1 n.
Proof. intro H. exact (KdC_gen n H). Qed.
Lemma FcN_k Q : (1 <= Q)%nat -> FcN Q = - 12 * Z.of_nat Q - 17 - 4 * k1 Q.
Proof. intro H. rewrite (FcN_eq Q H), F_closed. unfold e. rewrite SW_k1. lia. Qed.
Lemma LpF_Z n : Z.of_N (lin3e0_fastphi.LpF n) = LN_ n.
Proof. rewrite lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma rlFresh_k Q : (1 <= Q)%nat ->
  Z.of_nat (lin3b1_jump.rl (enc (lin3e1b_fastphi2.phiONW2 Q (2 * lin3e0_fastphi.LpF Q - 2)))) = 6 * Z.of_nat Q + 11 + k3 Q.
Proof.
  intro H. rewrite (phiONW2_fresh Q H). pose proof (cO_gen Q H) as E. unfold lin3e16_child.cO in E.
  rewrite lin3d23_casc.s0N_eq, lin3d23_casc.phiON_eq in E. exact E.
Qed.
Lemma mRzF_k p e : (1 <= p)%nat ->
  lin3e55_chk.mRzF p e = 6 * LN_ p - 30 * Z.of_nat p - 61 - 15 * k1 (S p) - 15 * e.
Proof.
  intro Hp. unfold lin3e55_chk.mRzF, mReN, cstepN.
  rewrite (rlFresh_k (S p) ltac:(lia)), (UoN_k (S p) ltac:(lia)), betaN_k, (FcN_k (S (S p)) ltac:(lia)).
  rewrite N2Z.inj_mul, LpF_Z, tlen_t1, LN_S. change (Z.of_N 6) with 6. change (Z.of_nat 1) with 1.
  rewrite !Nat2Z.inj_succ. lia.
Qed.
End lin3e72_lev.
