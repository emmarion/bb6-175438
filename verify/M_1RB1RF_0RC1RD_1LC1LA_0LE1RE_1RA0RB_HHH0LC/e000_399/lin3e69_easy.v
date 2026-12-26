From L3 Require lin3e17_law lin3s13_konst lin3s2_train lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3d16_seeds lin3e19_cert lin3s7_blk lin3e22_chk lin3e65_const lin3e65_lock lin3e69_lci lin3e35_kap lin3e35_cst lin3e36_deb.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  assert (EQ : Z.of_nat Q = 46 * Z.of_nat (Lp (S m0)) + 13) by (unfold Q; lia).
  set (x := kapG 1 Q) in *. set (y := kapG 3 Q) in *. set (L := LpN Q) in *. clearbody x y L. lia.
Qed.
Lemma lvK m0 p : S p = pk (S m0) ->
  (lin3s9_uo.UoQ (4 * p + 11 - 1) - lin3s13_konst.KturnF13 (4 * p + 11 - 1) =? -4) = true.
Proof.
  intro E. replace (4 * p + 11 - 1)%nat with (4 * p + 10)%nat by lia. apply Z.eqb_eq.
  assert (E' : S (4 * p + 10) = pk (S (S m0))) by (rewrite <- (Qn_pk m0 p E); lia).
  destruct (stats (S m0) (4 * p + 10) E') as (A & B & _).
  rewrite (UoQ_k (4 * p + 10) ltac:(lia)). unfold lin3s13_konst.KturnF13. rewrite !SW13_k1, Z.shiftl_1_l, pow_L.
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
  assert (EQ : Z.of_nat Q = 46 * Z.of_nat (Lp (S m0)) + 13) by (unfold Q; lia).
  set (L := LpN Q) in *. clearbody L. lia.
Qed.
