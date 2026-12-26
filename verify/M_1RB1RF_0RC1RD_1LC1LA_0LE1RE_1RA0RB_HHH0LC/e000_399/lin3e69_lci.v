From L3 Require lin3e0_fastphi lin3e16_chk lin3e17_law lin3e22_aend lin3e30_gen lin3e9_unit lin3m1_mod4 lin3m2_rcfg lin3m3_ovf lin3s13_konst lin3s6_kd lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3d14_kappa lin3d16_seeds lin3e16_child lin3e19_cert lin3s7_blk lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e56_memo lin3e63_step lin3e65_child lin3e65_lock lin3e67_step lin3e67_lock lin3e35_kap lin3e35_cst lin3e36_deb.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition k1 (n : nat) : Z := Z.of_N (kapG 1 n).
Definition k3 (n : nat) : Z := Z.of_N (kapG 3 n).
Definition LN_ (n : nat) : Z := Z.of_N (LpN n).
Lemma SW13_k1 n : Z.of_nat (lin3s13_konst.SW13 n) = k1 n.
Proof. rewrite lin3s13_konst.SW13_eq, <- lin3s6_kd.SWQ_eq. unfold k1. rewrite <- SWQ_gen. lia. Qed.
Lemma SW_k1 n : Z.of_nat (lin3d14_kappa.SW n) = k1 n.
Proof. rewrite <- lin3m2_rcfg.SWF_eq, <- lin3s13_konst.SW13_eq. apply SW13_k1. Qed.
Lemma UoQ_k n : (1 <= n)%nat -> lin3s9_uo.UoQ n = 6 * LN_ n - 4 + k1 n - k3 n.
Proof. intro H. rewrite lin3s9_uo.UoQ_eq, (UoN_gen n H). reflexivity. Qed.
Lemma KdF13_k n : (1 <= n)%nat -> lin3s13_konst.KdF13 n = 2 * LN_ n - 2 * Z.of_nat n + 2 - k1 n.
Proof. intro H. rewrite lin3s13_konst.KdF13_eq, <- lin3s6_kd.KdC_eq, (KdC_gen n H). reflexivity. Qed.
Lemma cAN13_k P : lin3s13_konst.cAN13 P = 6 * Z.of_nat P + 8 + 3 * k1 P.
Proof. unfold lin3s13_konst.cAN13, lin3s13_konst.c1N13. rewrite !SW13_k1. lia. Qed.
Lemma TN13_k P : lin3s13_konst.TN13 P = 2 * Z.of_nat P + 2 + k1 P.
Proof. unfold lin3s13_konst.TN13. rewrite SW13_k1. lia. Qed.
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
Theorem LkCf_gen p : (1 <= p)%nat ->
  LkCf p (cstF p) (KfL p) - (54 * Z.of_nat p + 21 + 6 * lin3s9_uo.UoQ p)
  = 3 * (8 * k1 (S p) + 2 * k3 p + k3 (2 * p + 4)
         - (6 * Z.of_nat p - 14 + k1 (4 * p + 11) + k1 (2 * p + 5) + Z.of_nat (debc (2 * p + 4)))).
Proof.
  intro Hp. unfold LkCf, cstF. cbn [cUA cCA cKd].
  rewrite cwF_k, (absQ_k p Hp), WA_k, cAN13_k, (KdF13_k p Hp), (UoQ_k (S p) ltac:(lia)), (UoQ_k p Hp).
  replace (2 * p + 5)%nat with (S (2 * p + 4)) by lia.
  rewrite cells0_k, cOv_k, cO0_k, (U16c_k (2 * p + 4) ltac:(lia)), FF_k.
  rewrite N2Z.inj_add, N2Z.inj_mul. fold (LN_ p). change (Z.of_N 6) with 6.
  pose proof (qKv_k p Hp) as EQ. rewrite LN_S.
  replace (S (2 * p + 4)) with (2 * p + 5)%nat by lia.
  set (q := Z.of_N (qKv (KfL p))) in *. set (L := LN_ p) in *. set (L2 := LN_ (2 * p + 4)).
  set (a := k1 (S p)). set (b := k3 (S p)). set (cc := k1 p). set (d := k3 p). set (e1 := k1 (2 * p + 4)). set (e3 := k3 (2 * p + 4)).
  set (f := k1 (2 * p + 5)). set (g := k1 (4 * p + 11)). set (db := Z.of_nat (debc (2 * p + 4))).
  replace (Z.of_nat (S p)) with (Z.of_nat p + 1) by lia.
  replace (Z.of_nat (4 * p + 11)) with (4 * Z.of_nat p + 11) by lia.
  replace (Z.of_nat (2 * p + 4)) with (2 * Z.of_nat p + 4) by lia.
  clearbody q L L2 a b cc d e1 e3 f g db. lia.
Qed.
Definition lciD (p : nat) : Z :=
  8 * k1 (S p) + 2 * k3 p + k3 (2 * p + 4) - (6 * Z.of_nat p - 14 + k1 (4 * p + 11) + k1 (2 * p + 5) + Z.of_nat (debc (2 * p + 4))).
Lemma LkCf_c p c K : cstOK p c = true -> LkCf p c K = LkCf p (cstF p) K /\ cUB c = lin3s9_uo.UoQ p.
Proof.
  intro H. unfold cstOK in H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with Hx : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in Hx end.
  split; [|symmetry; assumption]. unfold LkCf, cstF. cbn [cUA cCA cKd].
  repeat match goal with Hx : _ = _ |- _ => rewrite Hx; clear Hx end. reflexivity.
Qed.
Theorem LCI_iff l : (1 <= lp l)%nat -> cstOK (lp l) (lc l) = true -> (LCI l = true <-> lciD (lp l) = 0).
Proof.
  intros Hp HC. destruct (LkCf_c (lp l) (lc l) (KfL (lp l)) HC) as [E1 E2].
  pose proof (LkCf_gen (lp l) Hp) as E. fold (lciD (lp l)) in E.
  unfold LCI. rewrite E1, E2, Z.eqb_eq. lia.
Qed.
Local Open Scope N_scope.
Lemma tailm1 k : lin3s7_blk.cellsW (blkN (S k) (N.of_nat k)) = N.of_nat k + 2.
Proof.
  induction k as [|k IH]; [reflexivity|]. pose proof (LpN_lin (S k)).
  rewrite blkN_D by lia. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl].
  replace (N.of_nat (S k) - 1) with (N.of_nat k) by lia. rewrite IH. lia.
Qed.
Lemma kapE_m1 k n : (2 <= k)%nat -> N.of_nat n + 2 = 92 * LpN k + 30 -> kapG 3 n = N.of_nat n + 2.
Proof.
  intros Hk E. pose proof (LpN_lin k) as Hl.
  replace n with ((n - (k + 4)) + S (S (S (S k))))%nat by lia.
  rewrite kapG_split by (try rewrite !LpN_S; lia).
  rewrite (blkN_B (S (S (S k)))) by (rewrite !LpN_S; lia).
  rewrite (blkN_B (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_C (S k)) by (rewrite !LpN_S; lia).
  cbn [lin3s7_blk.cellsW lin3s7_blk.ccl]. rewrite !LpN_S.
  match goal with |- context [blkN (S k) ?r] => replace r with (N.of_nat k) by lia end.
  rewrite tailm1. lia.
Qed.
Definition statB (p : nat) : bool :=
  (kapG 1 (S p) =? N.of_nat p) && (kapG 3 p =? N.of_nat p) && (kapG 3 (2 * p + 4) =? N.of_nat (2 * p + 6)) &&
  (kapG 1 (4 * p + 11) =? N.of_nat (4 * p + 10)) && (kapG 1 (2 * p + 5) =? N.of_nat (2 * p + 6)) && Nat.eqb (debc (2 * p + 4)) 4.
Lemma stat58 : statB 58 = true. Proof. vm_compute. reflexivity. Qed.
Lemma stat242 : statB 242 = true. Proof. vm_compute. reflexivity. Qed.
Theorem stats m p : S p = pk (S m) ->
  kapG 1 (S p) = N.of_nat p /\ kapG 3 p = N.of_nat p /\ kapG 3 (2 * p + 4) = N.of_nat (2 * p + 6) /\
  kapG 1 (4 * p + 11) = N.of_nat (4 * p + 10) /\ kapG 1 (2 * p + 5) = N.of_nat (2 * p + 6) /\ debc (2 * p + 4) = 4%nat.
Proof.
  intro E. cbn [pk] in E.
  assert (HB : (m < 2)%nat -> statB p = true).
  { intro Hm. destruct m as [|[|m]]; [| |lia]; cbn in E.
    - replace p with 58%nat by lia. exact stat58.
    - replace p with 242%nat by lia. exact stat242. }
  destruct (Nat.lt_ge_cases m 2) as [Hm|Hm].
  - specialize (HB Hm). unfold statB in HB. repeat (apply andb_prop in HB as [HB ?]).
    repeat match goal with Hx : N.eqb _ _ = true |- _ => apply N.eqb_eq in Hx end.
    match goal with Hx : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in Hx end.
    repeat split; assumption.
  - clear HB. pose proof (LpN_eq m) as EL. pose proof (LpN_lin m) as Hl.
    assert (Ep : N.of_nat p = 46 * LpN m + 12) by lia.
    split; [|split; [|split; [|split; [|split]]]].
    + rewrite (kapP_fam m 1 (S p) 1) by lia. rewrite tail1 by lia. lia.
    + rewrite (kapP_fam m 3 p 0) by lia. rewrite tail0. lia.
    + rewrite (kapE_m1 m (2 * p + 4)) by lia. lia.
    + rewrite (kapP_fam (S m) 1 (4 * p + 11) 1) by (try rewrite LpN_S; lia). rewrite tail1 by lia. lia.
    + rewrite (kapE_fam m 1 (2 * p + 5) 0) by lia. rewrite tail0. lia.
    + apply debc_blkN; [lia|]. apply (nbE_fam m 2 (2 * p + 4) 0); lia.
Qed.
Local Close Scope N_scope.
Theorem lciD_all m p : S p = pk (S m) -> lciD p = 0.
Proof.
  intro E. destruct (stats m p E) as (A & B & C & D & F & G). unfold lciD, k1, k3. rewrite A, B, C, D, F, G. lia.
Qed.
Theorem LCI_all m l : S (lp l) = pk (S m) -> cstOK (lp l) (lc l) = true -> LCI l = true.
Proof.
  intros E HC. apply (LCI_iff l); [cbn [pk] in E; lia | exact HC | exact (lciD_all m (lp l) E)].
Qed.
Theorem stepL_all m0 w l : lvSt l -> NumL l -> LockedL m0 l -> oddC (S m0) w l = true ->
  lvSt (nextO (S m0) l) /\ NumL (nextO (S m0) l) /\ LockedL (S m0) (nextO (S m0) l).
Proof.
  intros HS HN HLk HB. apply (stepL m0 w l HS HN HLk HB).
  destruct HN as (_ & _ & _ & HC). destruct HLk as (E & _). exact (LCI_all m0 l E HC).
Qed.
