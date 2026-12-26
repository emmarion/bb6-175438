From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e107_cons.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst lin3e93_sweep lin3e107_cfold lin3m2_ahalf lin3s7_blk.
Import ListNotations.
From L3 Require Import lin3e19_land lin3e19_can lin3r20_jumpc lin3e36_ar lin3e21_reg lin3e196_spill.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma value_lower p (y:N) :
  (y mod 4 = 0 -> y < 2 * 4 ^ N.of_nat (S p) ->
  y <= 3*(valW (lowW y p) + offO p (hOf p y)))%N.
Proof.
  intros M H. destruct (dec_val p y M H) as [D V].
  pose proof (T_rel (lowW y p)) as T.
  pose proof (Lp_Z p) as L. rewrite <- p4_Zr in L.
  unfold offO, offR. cbn [isOdd levF].
  unfold hvO in V. destruct D as [D|D]; rewrite D in V |- *;
   rewrite ?LpN_eq; cbn [N.eqb]; lia.
Qed.
Lemma token_bound ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  2*Z.of_nat (token ka i) <= strength ka i + 18.
Proof.
  intros H I. pose proof (value_lower _ _ (divisible ka i H I) (o_lt ka i H I)) as T.
  pose proof (Lp_Z (P0K ka)) as L. rewrite (WWZ ka H) in L.
  pose proof (o_YZ ka i H I) as Y. pose proof (fresh_bounds ka i H I) as B.
  unfold token, lin3e78_old.chk; cbn [fst]. unfold nk, wk, Yk, s0N.
  rewrite (gk_GK ka H 0 i), LpN_eq. cbn [Nat.add].
  unfold strength in *. lia.
Qed.
Lemma growth ka i : (3 <= ka)%nat -> (S i <= i0K ka)%nat ->
  16 * strength ka i <= strength ka (S i).
Proof.
  intros H J. assert (I : (i <= i0K ka)%nat) by lia.
  pose proof (lZ ka H). pose proof (WuZ ka H).
  unfold strength. rewrite (o_sZ ka i H), (o_sZ ka (S i) H), Nat2N.inj_succ, N.pow_succ_r'.
  change (Ai (S i)) with (16*Ai i+3)%N.
  rewrite !N2Z.inj_add, !N2Z.inj_mul. unfold cz. lia.
Qed.
Theorem gap_range ka i : (3 <= ka)%nat -> (S i <= i0K ka)%nat ->
  12 * Z.of_nat (PbK ka) + 4 <= bridgeGap ka i /\
  4 * bridgeGap ka i + 12 * Z.of_nat (PbK ka) < strength ka (S i).
Proof.
  intros H J. assert (I : (i <= i0K ka)%nat) by lia.
  pose proof (token_bound ka i H I) as T.
  pose proof (growth ka i H J) as G.
  pose proof (fresh_bounds ka i H I) as F.
  pose proof (lin3e35_cst.cellsW_le (fresh ka i)) as L.
  rewrite (proj1 (fresh_E ka i H I)) in L.
  pose proof (Pb_val ka H). unfold bridgeGap,sent. lia.
Qed.
From L3 Require Import lin3e106_ea lin3e15_psi lin3e190_merge.
Local Open Scope nat_scope.
Definition stopped q (V:Z) B X n h :=
  okG X /\ length X = q /\ ~ In pBp X /\
  (Ew X - Z.of_nat h = V)%Z /\ full KE [] X n h = B /\ h < 4.
Theorem stop_at q V B W n g :
  data KE [] q V B W n g -> (0 <= V)%Z ->
  exists X m h, stopped q V B X m h /\
  forall l r, packet KE [] W l n g r -[tm]->* packet KE [] X l m h r.
Proof.
  intros (Nw & H & L & D & E & F) A.
  destruct (settle KE [] W n g H Nw D) as (Y & t & b & O & _ & M & T & U & R).
  destruct (jumpK [] (Forall_nil _) tE (or_introl eq_refl) Y (N.of_nat b)
    (ne_len W Y Nw M) ltac:(lia)) as (X & j & P & I & Q & C & J).
  rewrite Nat2N.id in J.
  set (h := N.to_nat (N.of_nat b mod 4)) in *.
  pose proof (N.mod_lt (N.of_nat b) 4 ltac:(lia)) as Ib.
  assert (Rx : forall l r, packet KE [] Y l t b r -[tm]->* packet KE [] X l (3*j+t) h r).
  { intros l r. exact (J l t r). }
  exists X,(3*j+t),h. split.
  - pose proof (conserve_K KE [] Y t ([S0]^^b) KE [] X (3*j+t) ([S0]^^h) Rx) as CX.
    rewrite !lin3e107_cons.len_p1 in CX.
    unfold stopped, full in *. split; [exact (C O)|]. unfold h in *. repeat split; auto; lia.
  - intros. eapply evstep_trans; [apply R|apply Rx].
Qed.
Definition atV ka i := (strength ka (S i) - bridgeGap ka i)%Z.
Definition atB ka i := full KE [] (fresh ka (S i)) (3+token ka (S i)) (Z.to_nat (bridgeGap ka i)).
Definition rest ka i r :=
  WOv (PbK ka) *> [S0]^^(Z.to_nat (farGap ka i)) *> trainD (P0K ka - 1) r.
Definition contact ka i X n h l r :=
  packet KE [] X l n h (rest ka i r).
Theorem reaches_contact ka i : 3 <= ka -> S i <= i0K ka ->
  exists X n h, stopped (PbK ka) (atV ka i) (atB ka i) X n h /\
  (12*Z.of_nat (PbK ka) < atV ka i)%Z /\
  forall l r, second ka i l r -[tm]->* contact ka i X n h l r.
Proof.
  intros H I. destruct (fresh_E ka (S i) H I) as [L E].
  destruct (gap_range ka i H I) as [A C].
  assert (D : data KE [] (PbK ka) (atV ka i) (atB ka i) (fresh ka (S i))
          (3+token ka (S i)) (Z.to_nat (bridgeGap ka i))).
  { split; [intro J; rewrite J in L; cbn in L; unfold PbK in L; lia|].
    split; [reflexivity|]. split; [exact L|]. split; [unfold room; lia|].
    split; [unfold atV; lia|reflexivity]. }
  destruct (stop_at _ _ _ _ _ _ D ltac:(unfold atV; lia)) as (X & n & h & Sx & R).
  exists X,n,h. split; [exact Sx|]. split; [unfold atV; lia|].
  intros. exact (R l (rest ka i r)).
Qed.
