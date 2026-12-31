(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d20_to_d32_climb.
From L3 Require Import e9_to_e16_pi c3_to_d16_seeds d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late e15_to_e17_bval e22_to_e57_ev e25_to_e67_next
 e35_to_e702_origin.
From L3 Require lin3e36_deb lin3e55_chk.
From L3 Require lin3e82_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e63_step.
Import lin3d26_debris lin3d25_comp lin3e23_body lin3e23_seq lin3e56_memo.
Section Deb.
Variables (p : nat) (gA gB : Z).
Local Open Scope Z_scope.
Definition tkZ (a : Z) : N := Z.to_N (WA p - cAC (S p) - 3 * a + 2).
Definition tokA (i : nat) : N := tkZ (zA p gA gB i).
Fixpoint deb (k : nat) : list N := match k with O => [] | S k' => 2%N :: tokA k' :: deb k' end.
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA.
Hypothesis HgB : 0 <= gB.
Theorem deb_dstk k : affineTo p gA gB k ->
  map N.to_nat (deb k) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 k)).
Proof.
  intro HAff.
  pose proof (z_eq p gA gB Hp HgA HgB k HAff) as HZ.
  destruct (consts (S p) ltac:(lia)) as (_ & ECA & _).
  assert (G : forall j, (j <= k)%nat -> map N.to_nat (deb j) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 j))).
  { induction j as [|j IH]; intro Hj; [reflexivity|].
    rewrite seq_S, map_app. cbn [map Nat.add]. rewrite lin3e25_stop.dstk_snoc'. cbn [deb map app]. rewrite (IH ltac:(lia)).
    f_equal. f_equal.
    destruct (HZ j ltac:(lia)) as [E1 _].
    destruct (HAff j ltac:(lia)) as (_ & _ & _ & _ & A5).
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

Module lin3e67_step.
Import lin3e23_seq lin3e56_memo lin3e63_step lin3e65_use lin3e65_const.
Local Open Scope Z_scope.
Section Table.
Variables (m : nat) (l : Lv).
Local Notation p := (lp l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Definition eAz : Z := -53 - 178 * aL m.
Definition eBz : Z := 10 - 58 * aL m.
Definition tailO : list N := deb p gA gB (kOf l) ++ lTkA l.
(* Both columns keep the tail K1. Their leading gaps differ by
   eBz - eAz, and the second column also records the return token. *)
Definition shifted (t : Z) := t + eBz - eAz.
End Table.
(* A level is given by its number m, the tail K that both columns keep and one time t. *)
Definition levelOf (m : nat) (K : list N) (t : Z) : Lv :=
  let p := (46 * lin3k_phi.Lp m + 12)%nat in
  mkLv p (UoutC (S p) + zAk m) (gBk m) (WB p - 2)
    (2%N :: Z.to_N (shifted m t) :: K)
    (2%N :: Z.to_N (tokB1Z m) :: 2%N :: Z.to_N t :: K).
Definition Level (m : nat) (l : Lv) : Prop := exists K t, l = levelOf m K t.
Lemma is_level m K t : Level m (levelOf m K t).
Proof. exists K, t. reflexivity. Qed.
End lin3e67_step.

Module lin3e69_lci.
Import lin3e82_word lin3b1_jump lin3d16_seeds lin3e16_child lin3s7_blk lin3e17_law lin3e23_seq lin3e67_step lin3e35_kap lin3e35_cst lin3e36_deb.
Local Open Scope Z_scope.
Definition k1 (n : nat) : Z := Z.of_N (kapG 1 n).
Definition k3 (n : nat) : Z := Z.of_N (kapG 3 n).
Definition LN_ (n : nat) : Z := Z.of_N (LpN n).
Lemma SW_k1 n : Z.of_nat (lin3d14_kappa.SW n) = k1 n.
Proof. unfold k1. rewrite <- SW_gen. lia. Qed.
Lemma Uout_k n : (1 <= n)%nat -> lin3d25_comp.Uout n = 6 * LN_ n - 4 + k1 n - k3 n.
Proof. exact (Uout_gen n). Qed.
Lemma Kd_k n : lin3d27_death.Kd n = 2 * LN_ n - 2 * Z.of_nat n + 2 - k1 n.
Proof. exact (Kd_gen n). Qed.
Lemma Tthr_k P : lin3d16_comp.Tthr P = 2 * Z.of_nat P + 2 + k1 P.
Proof. unfold lin3d16_comp.Tthr, lin3d14_kappa.e. rewrite SW_k1. lia. Qed.
Lemma cA_k P : lin3d25_comp.cA P = 6 * Z.of_nat P + 8 + 3 * k1 P.
Proof. exact (cA_gen P). Qed.
Lemma Kturn_k n : lin3d25_train.Kturn n = 6 * LN_ n - k1 (S n) + k1 n.
Proof. rewrite lin3d25_window.Kturn_Tthr, !Tthr_k. unfold lin3d25_comp.muZ. rewrite pow_L. unfold LN_. lia. Qed.
Lemma cwF_k p : Z.of_N (cellsW (wFresh (S p))) = k3 (S p).
Proof. reflexivity. Qed.
Lemma qK_k p : (1 <= p)%nat -> 3 * Z.of_N (qK (p - 1)) = 6 * LN_ p - 24 - 6 * Z.of_nat p.
Proof.
  intro Hp. pose proof (lin3e17_law.qK_closed (p - 1)) as E.
  replace (S (S (p - 1))) with (S p) in E by lia. pose proof (lin3e17_law.LpN_Z p) as EL. unfold LN_. lia.
Qed.
Lemma train_k p : 3 * lin3e55_off.qKz (S p - 1) = 24 * LN_ p - 24 - 6 * Z.of_nat p.
Proof. rewrite <- lin3e55_off.qKz_eq, (qK_k (S p)) by lia. unfold LN_. rewrite lin3s7_blk.LpN_S. lia. Qed.
Lemma cells0_k n : Z.of_N (lin3r20_round.gB (S n) 0) = 2 + k1 n.
Proof. unfold lin3r20_round.gB. cbn [blkN N.eqb]. cbv zeta. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl]. unfold k1, kapG. lia. Qed.
Lemma cO0_k P : cO P 0 = 6 * Z.of_nat P + 13 + k1 P.
Proof.
  change 0%N with (N.of_nat 0). rewrite one_marker.cO_dsum, lin3d14_kappa.dsum_phiO0.
  rewrite Nat2Z.inj_add, SW_k1. lia.
Qed.
Lemma U16_k n : (1 <= n)%nat -> U16 n = 8 * LN_ n - 2 * Z.of_nat n + 2 - k3 n.
Proof. exact (U16_gen n). Qed.
Lemma cOv_k n : Z.of_nat (lin3m2_ahalf.cOv (S n)) = 2 + k1 (S n) - k1 n.
Proof. pose proof (cOv_gen n). unfold k1. lia. Qed.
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
  rewrite cells0_k, cOv_k, cO0_k, (U16_k (2*p+4) ltac:(lia)), FF_k.
  replace (S (2*p+4)) with (2*p+5)%nat by lia.
  unfold k1,k3. rewrite C,D,F,G. cbn [pk] in E. unfold lin3e65_const.aL. lia.
Qed.
End lin3e69_lci.

Module lin3e69_easy.
Import lin3k_phi lin3b1_jump lin3d16_seeds lin3s7_blk lin3e65_const lin3e69_lci lin3e35_kap lin3e35_cst.
Local Open Scope Z_scope.
Lemma Qn_pk m0 p : S p = pk (S m0) -> (4 * p + 11)%nat = pk (S (S m0)).
Proof. cbn [pk Lp]. lia. Qed.
Lemma lvU m0 p : S p = pk (S m0) -> 0 <= lin3d25_comp.Uout (4 * p + 11) + zAk (S m0).
Proof.
  intro E. rewrite (Qn_pk m0 p E). cbn [pk].
  set (Q := (46 * Lp (S m0) + 13)%nat). rewrite (Uout_k Q ltac:(unfold Q; lia)).
  pose proof (kapG_le 3 Q) as H3. pose proof (LpN_lin Q) as HL. unfold k1, k3, LN_, zAk, aL.
  set (x := kapG 1 Q) in *. set (y := kapG 3 Q) in *. set (L := LpN Q) in *. clearbody x y L. lia.
Qed.
Lemma lvK m0 p : S p = pk (S m0) ->
  lin3d25_comp.Uout (4 * p + 11 - 1) - lin3d25_train.Kturn (4 * p + 11 - 1) = -4.
Proof.
  intro E. replace (4 * p + 11 - 1)%nat with (4 * p + 10)%nat by lia.
  assert (E' : S (4 * p + 10) = pk (S (S m0))) by (rewrite <- (Qn_pk m0 p E); lia).
  destruct (stats (S m0) (4 * p + 10) E') as (A & B & _).
  rewrite (Uout_k (4 * p + 10) ltac:(lia)), Kturn_k.
  unfold k1, k3, LN_. rewrite A, B. lia.
Qed.
Lemma LpN_16 n : (3 <= n)%nat -> (16 * N.of_nat n <= LpN n)%N.
Proof.
  intro H. induction n as [|n IH]; [lia|]. destruct (Nat.eq_dec n 2) as [->|Hn]; [cbn; lia|].
  rewrite LpN_S. specialize (IH ltac:(lia)). lia.
Qed.
End lin3e69_easy.

Module lin3e67_lock.
Import lin3d16_seeds lin3e23_seq lin3e56_memo lin3e65_const lin3e67_step lin3e69_easy.
Local Open Scope Z_scope.
(* The numbers of a level depend on m alone. *)
Lemma level_lock m l : Level m l -> S (lp l) = pk (S m) /\ lgB l = gBk m /\ lgA l - UoutC (S (lp l)) = zAk m.
Proof. intros (K & t & ->). cbn [levelOf lp lgA lgB pk]. repeat split; lia. Qed.
Lemma level_num m l : Level m l -> (1 <= lp l)%nat /\ 0 <= lgA l /\ 0 <= lgB l.
Proof.
  intros (K & t & ->). cbn [levelOf lp lgA lgB]. split; [lia|]. split.
  - destruct m as [|m]; [vm_compute; discriminate|].
    pose proof (lvU m (46 * lin3k_phi.Lp m + 12) ltac:(cbn [pk]; lia)) as A. rewrite (proj1 (consts (4 * (46 * lin3k_phi.Lp m + 12) + 11) ltac:(lia))) in A.
    replace (4 * (46 * lin3k_phi.Lp m + 12) + 11)%nat with (S (46 * lin3k_phi.Lp (S m) + 12)) in A by (cbn [lin3k_phi.Lp]; lia).
    exact A.
  - unfold gBk, aL; lia.
Qed.
Lemma level_na m l : Level m l -> lNA l = WB (lp l) - 2.
Proof. intros (K & t & ->). reflexivity. Qed.
End lin3e67_lock.

Module lin3e69_seq.
Import lin3k_phi lin3b1_jump lin3d16_seeds lin3s7_blk lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock
 lin3e69_lci lin3e69_easy lin3e35_kap.
Local Open Scope N_scope.
(* After the common A...ACDB prefix, the low digits are D's up to
   the zero block. Only the length of that last block varies. *)
Lemma fresh_stats k n t :
  (2 <= k)%nat -> (length t <= k)%nat -> blkN (length t) 0 = t ->
  N.of_nat n + 2 = 46 * LpN k + 14 + N.of_nat (length t) ->
  kapG 3 n + N.of_nat (length t) = N.of_nat n + cellsW t /\
  (Ew (blkN n (LpN n - 3)) = 4 ^ Z.of_nat (S n) - 46 * 4 ^ Z.of_nat (S k) + Ew t)%Z.
Proof.
  intros Hk Ht Zero E. pose proof (LpN_lin k) as Hl.
  set (r := (n - (k + 3))%nat). set (j := (k - length t)%nat).
  assert (W : blkN n (LpN n - 3) = (repeat pA r ++ [pC; pD; pB] ++ repeat pD j) ++ t).
  { rewrite (top_CDB k 3 n (N.of_nat j)) by lia.
    destruct (pad_digits k (length t) 0 (N.of_nat j) Ht
      ltac:(pose proof (LpN_pos (length t)); lia) ltac:(lia)) as [_ D].
    rewrite D, Zero, <- !app_assoc. reflexivity. }
  unfold kapG. rewrite W. split.
  - rewrite !cellsW_app, !cellsW_rep. cbn [cellsW ccl]. lia.
  - rewrite Ew_free by (apply NF_app; split; [apply NF_rep; reflexivity|]; apply NF_app; split; [repeat constructor | apply NF_rep; reflexivity]).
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
  Ew (blkN (S p) (LpN (S p) - 3)) = 4 ^ Z.of_nat (S (S p)) - 46 * 4 ^ Z.of_nat (S m0) - 4.
Proof.
  intros Hm E. cbn [pk] in E. destruct (Nat.eq_dec m0 1) as [->|Hm1].
  - cbn in E. replace p with 242%nat by lia. split; [|split]; [apply N.eqb_eq|apply N.eqb_eq|apply Z.eqb_eq]; vm_cast_no_check (eq_refl true).
  - pose proof (LpN_eq m0) as EL. pose proof (LpN_lin m0) as Hl.
    destruct (fresh_stats m0 (S p) [pDp] ltac:(lia) ltac:(cbn;lia)
      eq_refl ltac:(change (N.of_nat (length [pDp])) with 1%N;lia)) as [C V].
    cbn [length cellsW ccl] in C. change (Ew [pDp]) with (-4) in V.
    split; [rewrite (regular_width m0 0 p 1 0) by (try change (LpN 0) with 1%N; lia); lia|].
    split; lia.
Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Lemma lev_p : S p = pk (S m0). Proof. destruct (level_lock _ _ HL) as (E & _). exact E. Qed.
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
Theorem levC : UoutC (S p) = 24 * L /\ UoutC p = 6 * L - 2 /\ cAC (S p) = 9 * Z.of_nat p + 14 /\ cAC p = 9 * Z.of_nat p + 14 /\
  KdC p = 2 * L - 3 * Z.of_nat p /\
  WA p = 24 * L + 8 /\ WB p = 6 * L + 2.
Proof.
  destruct (level_num _ _ HL) as (Hp & _). pose proof lev_p as E.
  destruct (stats m0 p E) as (A & B & _). destruct (stats2 m0 p Hm E) as (A2 & B2 & _).
  rewrite WA_k, WB_k. unfold UoutC, cAC, KdC. rewrite !topCells_eq. fold (LN_ (S p)) (LN_ p). rewrite LN_S.
  rewrite A, B, A2, B2. repeat split; lia.
Qed.
Theorem z_closed i : 15 * zA p gA gB i = - (3312 + 5760 * a) * 16 ^ Z.of_nat i - 678 - 2310 * a /\
  zB p gA gB i = - 228 - 770 * a - 6 * L - 4 * zA p gA gB i.
Proof.
  destruct levC as (EUA & EUB & ECA & ECB & _ & EWA & EWB).
  destruct (level_lock _ _ HL) as (_ & EgB & EgA). unfold gBk, zAk in *.
  induction i as [|i [IH1 IH2]].
  - change (zA p gA gB 0) with (gA - UoutC (S p)). change (zB p gA gB 0) with (gB - UoutC p).
    change (16 ^ Z.of_nat 0) with 1. lia.
  - destruct (zAB_S p gA gB i) as [SA SB]. rewrite SB, SA. unfold stA, stB. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite ECA, ECB, EWA, EWB. set (E := 16 ^ Z.of_nat i) in *. set (za := zA p gA gB i) in *. set (zb := zB p gA gB i) in *.
    clearbody E za zb. split; lia.
Qed.
Lemma z_even i : Z.even (zA p gA gB i) = true /\ Z.even (zB p gA gB i) = true.
Proof.
  assert (HA : Z.even (zA p gA gB i) = true).
  { induction i as [|i IH].
    - destruct (level_lock _ _ HL) as (_ & _ & EgA). change (zA p gA gB 0) with (gA - UoutC (S p)). rewrite EgA. unfold zAk.
      replace (-266 - 538 * a) with (2 * (-133 - 269 * a)) by lia. rewrite Z.even_mul. reflexivity.
    - destruct (z_closed i) as [E1 _]. destruct (z_closed (S i)) as [E2 _].
      rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia.
      replace (zA p gA gB (S i)) with (2 * (8 * zA p gA gB i + 339 + 1155 * a)) by lia. rewrite Z.even_mul. reflexivity. }
  split; [exact HA|]. destruct (z_closed i) as [_ E2]. rewrite E2.
  replace (-228 - 770 * a - 6 * L - 4 * zA p gA gB i) with (2 * (-114 - 385 * a - 3 * L - 2 * zA p gA gB i)) by lia.
  rewrite Z.even_mul. reflexivity.
Qed.
Lemma pw_i i : (3 * a + 1) * 16 ^ Z.of_nat i = 4 ^ Z.of_nat (m0 + 1 + 2 * i).
Proof.
  rewrite lev_a4. replace (Z.of_nat (m0 + 1 + 2 * i)) with (Z.of_nat (S m0) + 2 * Z.of_nat i) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma step_true i : (2 * i + m0 + 5 <= p)%nat -> affOK p gA gB i.
Proof.
  intro Hi. destruct levC as (EUA & EUB & ECA & ECB & _ & EWA & EWB).
  unfold affOK.
  destruct (z_closed i) as [A1 B1]. destruct (z_closed (S i)) as [A2 B2].
  destruct (z_even i) as [VA VB].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in A2 by lia.
  pose proof (pw_i i) as PW. pose proof lev_L4 as L4. pose proof lev_pa as Pa. pose proof lev_am as Am. pose proof lev_Lp as Lp16.
  assert (PB : 1024 * ((3 * a + 1) * 16 ^ Z.of_nat i) <= 3 * L + 1).
  { rewrite PW, L4. change 1024 with (4 ^ 5). rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; (clear - Hi;lia). }
  assert (E1 : 1 <= 16 ^ Z.of_nat i) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (AE : a <= a * 16 ^ Z.of_nat i) by (clear - Am E1 Hi Hm L4 Lp16 Pa;nia).
  rewrite VA, VB, EUA, EUB, ECA, ECB, EWA, EWB.
  set (E := 16 ^ Z.of_nat i) in *. set (ae := a * E) in *.
  set (za := zA p gA gB i) in *. set (zb := zB p gA gB i) in *. set (za' := zA p gA gB (S i)) in *. set (zb' := zB p gA gB (S i)) in *.
  replace ((3 * a + 1) * E) with (3 * ae + E) in PB by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * (16 * E)) with (- 52992 * E - 92160 * ae) in A2 by (unfold ae; ring).
  clearbody E ae za zb za' zb'. clear PW VA VB.
  repeat split; lia.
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
Theorem kOf_aff : affineTo p gA gB (kOf l).
Proof.
  intros i Hi. apply step_true. rewrite kOf_val in Hi. pose proof lev_pa. pose proof lev_am.
  pose proof (Nat.div_mod_eq (p-m0-5) 2). lia.
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e69_seq.

Module lin3e69_stop.
Import lin3e82_word lin3s7_blk lin3e15_psi lin3e22_fam lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e69_lci lin3e69_seq.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Lemma mul_ge1 a E : 0 <= a -> 1 <= E -> a <= a * E.
Proof. intros. nia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation G := (GsF (lp l) (kOf l) (lgA l) (lgB l)).
Local Notation T := (freshPrice (S (lp l)) (GsF (lp l) (kOf l) (lgA l) (lgB l))).
Lemma kOf_par : (Nat.odd m0 = true -> (2 * k + m0 + 3 = p)%nat) /\ (Nat.even m0 = true -> (2 * k + m0 + 4 = p)%nat).
Proof.
  pose proof (lev_pa m0 l Hm HL) as Pa. pose proof (lev_am m0 l Hm HL) as Am. rewrite (kOf_val m0 l Hm HL).
  pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. pose proof (Nat.mod_upper_bound (p - m0 - 5) 2 ltac:(lia)) as D2.
  split; intro H.
  - apply Nat.odd_spec in H. destruct H as [j Ej]. lia.
  - apply Nat.even_spec in H. destruct H as [j Ej]. lia.
Qed.
Lemma kOf_ge2 : (2 <= k)%nat.
Proof.
  pose proof (lev_pa m0 l Hm HL) as Pa. pose proof (lev_am m0 l Hm HL) as Am. rewrite (kOf_val m0 l Hm HL).
  pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. pose proof (Nat.mod_upper_bound (p - m0 - 5) 2 ltac:(lia)) as D2. lia.
Qed.
Lemma Skk : S kk = k. Proof. pose proof kOf_ge2. lia. Qed.
Lemma pw_k : (Nat.odd m0 = true -> 64 * ((3 * a + 1) * 16 ^ Z.of_nat k) = 3 * L + 1) /\
             (Nat.even m0 = true -> 256 * ((3 * a + 1) * 16 ^ Z.of_nat k) = 3 * L + 1).
Proof.
  destruct kOf_par as [Po Pe]. rewrite (pw_i m0 l Hm HL k), (lev_L4 m0 l Hm HL).
  split; intro H; [specialize (Po H); change 64 with (4 ^ 3) | specialize (Pe H); change 256 with (4 ^ 4)];
    rewrite <- Z.pow_add_r by lia; f_equal; lia.
Qed.
Lemma EvF_lv : Ew (wFresh (S p)) = 4 * (3 * L + 1) - 46 * (3 * a + 1) - 4 /\ Z.of_N (cellsW (wFresh (S p))) = Z.of_nat p + 2.
Proof.
  destruct (stats2 m0 p Hm (lev_p m0 l Hm HL)) as (_ & B & C). split.
  - unfold wFresh. rewrite C, (lev_a4 m0 l Hm HL).
    pose proof (lev_L4 m0 l Hm HL) as L4. rewrite (Nat2Z.inj_succ (S p)), Z.pow_succ_r by lia. lia.
  - rewrite cwF_k. unfold k3. rewrite B. lia.
Qed.
Lemma G_val : 2 <= 24 * L + zA p gA gB k /\ Z.of_N G = 24 * L + zA p gA gB k.
Proof.
  destruct (levC m0 l Hm HL) as (EUA & _). destruct (z_closed m0 l Hm HL k) as [A1 _].
  destruct pw_k as [Po Pe]. pose proof (lev_am m0 l Hm HL) as Am.
  assert (E1 : 1 <= 16 ^ Z.of_nat k) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (HP : 64 * ((3 * a + 1) * 16 ^ Z.of_nat k) <= 3 * L + 1).
  { destruct (Nat.odd m0) eqn:Ho; [rewrite (Po eq_refl); lia|].
    assert (He : Nat.even m0 = true) by (rewrite <- Nat.negb_odd, Ho; reflexivity). specialize (Pe He).
    assert (0 <= (3 * a + 1) * 16 ^ Z.of_nat k) by (apply Z.mul_nonneg_nonneg; lia). lia. }
  assert (H0 : 2 <= 24 * L + zA p gA gB k).
  { set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
    replace ((3 * a + 1) * E) with (3 * ae + E) in HP by (unfold ae; ring).
    replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
    assert (AE : a <= ae) by (unfold ae; apply mul_ge1; lia).
    set (za := zA p gA gB k) in *. clearbody E ae za. lia. }
  split; [exact H0|]. unfold GsF. rewrite EUA. lia.
Qed.
Theorem T_val : T = - zA p gA gB k - 138 * a - 40.
Proof.
  destruct G_val as [G2 EG]. destruct EvF_lv as [EE _]. unfold freshPrice. rewrite N2Z.inj_sub, EG, EE by lia.
  pose proof (lev_L4 m0 l Hm HL) as L4. rewrite (Nat2Z.inj_succ (S p)), Z.pow_succ_r by lia. lia.
Qed.
Theorem y_odd : Nat.odd m0 = true -> 15 * (T - 2 * 4 ^ Z.of_nat (S p)) = 1392 * 16 ^ Z.of_nat k + 78 + 240 * a.
Proof.
  intro Ho. rewrite T_val. destruct (z_closed m0 l Hm HL k) as [A1 _]. destruct pw_k as [Po _]. specialize (Po Ho).
  rewrite <- (lev_L4 m0 l Hm HL).
  set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
  replace ((3 * a + 1) * E) with (3 * ae + E) in Po by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  set (za := zA p gA gB k) in *. clearbody E ae za. lia.
Qed.
(* The stop: its price is even and the train is not too long for it. *)
Theorem stop_crosses : Nat.odd m0 = true -> crosses (S p) (S p) G.
Proof.
  intro Ho. pose proof (y_odd Ho) as EY. pose proof T_val as ET. destruct pw_k as [PK _]. specialize (PK Ho). destruct G_val as [_ EG].
  pose proof (lev_pa m0 l Hm HL) as Pa. pose proof (lev_am m0 l Hm HL) as Am. pose proof (lev_Lp m0 l Hm HL) as LP.
  rewrite <- (lev_L4 m0 l Hm HL) in EY. set (e := 16 ^ Z.of_nat k) in *. assert (E0 : 0 <= e) by (apply Z.pow_nonneg; lia).
  assert (E1 : 256 * e <= 3 * L + 1).
  { pose proof (Z.mul_le_mono_nonneg_r 4 (3 * a + 1) e E0 ltac:(lia)). lia. }
  clear PK. assert (G6 : (6 <= G)%N) by lia.
  split; [lia|]. split; [lia|]. split; [exact G6|]. rewrite <- (lev_L4 m0 l Hm HL). split; [|lia].
  replace T with (0 + 2 * (T / 2)) by lia. rewrite Z.even_add_mul_2. reflexivity.
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e69_stop.

Module lin3e69_size.
Import lin3e16_child lin3e23_seq lin3e29_first lin3e29_m3 lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock lin3e69_lci
 lin3e69_seq lin3e69_stop.
Local Open Scope Z_scope.
Lemma pow16_15 n : exists q, 16 ^ Z.of_nat n = 15 * q + 1.
Proof.
  induction n as [|n [q IH]]; [exists 0; reflexivity|].
  exists (16 * q + 1). rewrite Nat2Z.inj_succ, Z.pow_succ_r, IH by lia. lia.
Qed.
Lemma FF_16 n : FF (2 * n) = 16 ^ Z.of_nat (n + 1).
Proof. unfold FF. replace (Z.of_nat (2 * n + 2)) with (2 * Z.of_nat (n + 1)) by lia. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Lemma pow4_sq n : 16 ^ Z.of_nat n = 4 ^ Z.of_nat n * 4 ^ Z.of_nat n.
Proof. change 16 with (4 * 4). apply Z.pow_mul_l. Qed.
Lemma mul_le_bd x y b : 0 <= x -> 0 <= y -> y <= b -> 0 <= x * y /\ x * y <= x * b.
Proof. intros. split; nia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation G := (GsF (lp l) (kOf l) (lgA l) (lgB l)).
Local Notation T := (lin3e22_fam.freshPrice (S (lp l)) (GsF (lp l) (kOf l) (lgA l) (lgB l))).
Local Notation Sv := (lin3e55_off.EvEF (S (lp l)) (S (lp l)) (GsF (lp l) (kOf l) (lgA l) (lgB l))).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Lemma zk_rel : zA p gA gB k = 16 * zA p gA gB kk + 678 + 2310 * a /\ zB p gA gB kk = - 228 - 770 * a - 6 * L - 4 * zA p gA gB kk.
Proof.
  destruct (z_closed m0 l Hm HL kk) as [A1 B1]. destruct (z_closed m0 l Hm HL (S kk)) as [A2 _].
  rewrite (Skk m0 l Hm HL) in A2. split; [|exact B1].
  rewrite <- (Skk m0 l Hm HL) in A2 at 2. rewrite Nat2Z.inj_succ, Z.pow_succ_r in A2 by lia.
  set (X := - (3312 + 5760 * a) * 16 ^ Z.of_nat kk) in *.
  replace (- (3312 + 5760 * a) * (16 * 16 ^ Z.of_nat kk)) with (16 * X) in A2 by (unfold X; ring).
  clearbody X. lia.
Qed.
Lemma T_bd : 2 <= T /\ T <= 8 * (3 * L + 1).
Proof.
  rewrite (T_val m0 l Hm HL). destruct (G_val m0 l Hm HL) as [G0 _].
  destruct (z_closed m0 l Hm HL k) as [A1 _]. pose proof (lev_am m0 l Hm HL) as Am.
  assert (E1 : 1 <= 16 ^ Z.of_nat k) by (apply (Z.pow_le_mono_r 16 0); lia).
  set (E := 16 ^ Z.of_nat k) in *. set (ae := a * E) in *.
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  assert (AE1 : a <= ae) by (unfold ae; apply mul_ge1; lia).
  set (za := zA p gA gB k) in *. clearbody E ae za. lia.
Qed.
Lemma Q_bd : 3 * L + 1 <= Q /\ 2208 * a + 577 <= Q /\ 4 ^ Z.of_nat p * 4 = 3 * L + 1.
Proof.
  pose proof (lev_L4 m0 l Hm HL) as L4. pose proof (lev_Lp m0 l Hm HL) as Lp16. pose proof (lev_pa m0 l Hm HL) as Pa.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in L4 by lia. rewrite pow4_sq.
  set (P4 := 4 ^ Z.of_nat p) in *. clearbody P4.
  assert (P4 * 4 <= P4 * P4) by nia. lia.
Qed.
Lemma Sv_bd : 273 * Q - 6 <= Sv /\ Sv <= 4370 * Q.
Proof.
  destruct T_bd as [T0 T1]. destruct Q_bd as (_ & _ & E4). pose proof (EvEF_sq p G) as V.
  rewrite pow4_sq in *. set (P4 := 4 ^ Z.of_nat p) in *.
  destruct (mul_le_bd P4 T (8 * (3 * L + 1)) ltac:(unfold P4; apply Z.pow_nonneg; lia) ltac:(lia) T1) as [U0 U1].
  replace (1920 * P4 * T) with (1920 * (P4 * T)) in V by ring.
  replace (P4 * (8 * (3 * L + 1))) with (32 * (P4 * P4)) in U1 by (rewrite <- E4; ring).
  set (U := P4 * T) in *. set (QQ := P4 * P4) in *. clearbody U QQ. lia.
Qed.
Lemma eEnd_val h : eEnd p gA gB kk h = h + T - 30 * L - 218 * a - 74.
Proof.
  destruct (levC m0 l Hm HL) as (_ & _ & _ & ECB & _ & _ & EWB). destruct zk_rel as [R1 R2].
  pose proof (lev_pa m0 l Hm HL) as Pa.
  unfold eEnd. rewrite (T_val m0 l Hm HL), EWB, ECB, R2, R1. lia.
Qed.
Lemma aS_val : lin3e55_off.aF (S p) (S p) G = Sv + 32 * L - T + 18.
Proof.
  destruct (G_val m0 l Hm HL) as [_ EG]. destruct (EvF_lv m0 l Hm HL) as [_ Ecw]. destruct (level_num _ _ HL) as (Hp & _).
  pose proof (train_k p) as Eq. pose proof (lev_pa m0 l Hm HL) as Pa. pose proof (T_val m0 l Hm HL) as ET.
  unfold lin3e55_off.aF, lin3e55_off.cntE. rewrite Ecw, EG.
  set (q := lin3e55_off.qKz (S p - 1)) in *. set (za := zA p gA gB k) in *. set (tt := T) in *. set (ss := Sv). clearbody q za tt ss. lia.
Qed.
(* The gap that a row of h - 2 blanks leaves at the stop. *)
Lemma odd_gap h : eEnd p gA gB kk (h - 2) - KdC p = Sv - (80 * a + 28) + 6 + (h - lin3e55_off.aF (S p) (S p) G).
Proof.
  destruct (levC m0 l Hm HL) as (_ & _ & _ & _ & EKd & _). pose proof (lev_pa m0 l Hm HL) as Pa.
  rewrite eEnd_val, aS_val, EKd. lia.
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e69_size.

Module lin3e72_lev.
Import lin3m2_reent lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_comp lin3d16_seeds lin3e16_child lin3s7_blk lin3e15_psi lin3e69_lci lin3e69_seq
 lin3e35_kap lin3e35_cst.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Theorem statsE m0 p : (2 <= m0)%nat -> S p = pk (S m0) ->
  k1 (p - 1) = Z.of_nat p /\ k3 (p - 1) = Z.of_nat p - 2 /\ k1 p = Z.of_nat p + 2 /\ k3 p = Z.of_nat p /\
  k1 (S p) = Z.of_nat p /\ k3 (S p) = Z.of_nat p + 2 /\ k1 (S (S p)) = Z.of_nat p + 2 /\ k3 (S (S p)) = Z.of_nat p + 4 /\
  k1 (2 * p + 4) = 2 * Z.of_nat p + 4 /\ k3 (2 * p + 4) = 2 * Z.of_nat p + 6 /\ k1 (2 * p + 5) = 2 * Z.of_nat p + 6 /\
  debc (2 * p + 4) = 4%nat /\
  Ew (blkN (S (S p)) (LpN (S (S p)) - 3)) = 4 ^ Z.of_nat (p + 3) - 46 * 4 ^ Z.of_nat (S m0) - 8.
Proof.
  intros Hm E. destruct (stats m0 p E) as (A & B & C & _ & F & G). destruct (stats2 m0 p ltac:(clear - Hm;lia) E) as (A2 & B2 & _).
  cbn [pk] in E. pose proof (LpN_eq m0) as EL. pose proof (LpN_lin m0) as Hl.
  unfold k1, k3. rewrite A, B, C, F, A2, B2.
  rewrite (regular_width m0 0 (p - 1) 1 1) by (try change (LpN 0) with 1%N; lia).
  rewrite (near_P m0 3 (p - 1) 2) by lia.
  rewrite (near_P m0 1 (S (S p)) 1) by lia.
  destruct (fresh_stats m0 (S (S p)) [pDp;pB] Hm ltac:(cbn;lia)
    eq_refl ltac:(change (N.of_nat (length [pDp;pB])) with 2%N;lia)) as [C3 V].
  cbn [length cellsW ccl] in C3. change (Ew [pDp;pB]) with (-8) in V.
  rewrite (proj1 (near_B (S m0) 1 (2*p+4) 2 ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(rewrite LpN_S; lia))), V.
  replace (Z.of_nat (S (S (S p)))) with (Z.of_nat (p + 3)) by lia.
  repeat split; (clear - E EL G Hl Hm C3;lia).
Qed.
Lemma beta_k P : beta P = k1 (S P) - 4 * k1 P - 6 * Z.of_nat P - 6.
Proof. unfold beta. rewrite !SW_k1. lia. Qed.
Lemma pw2_k n : lin3s2_train.pw2 n = 6 * LN_ n + 2.
Proof. unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. apply pow_L. Qed.
Lemma Fc_k Q : Fc Q = - 12 * Z.of_nat Q - 17 - 4 * k1 Q.
Proof. rewrite F_closed. unfold e. rewrite SW_k1. lia. Qed.
Lemma LpN_LN n : Z.of_N (lin3b1_jump.LpN n) = LN_ n.
Proof. reflexivity. Qed.
Lemma Lp6_Z n : Z.of_nat (6 * Lp n) = 6 * LN_ n.
Proof. unfold LN_. rewrite LpN_eq. lia. Qed.
Lemma rlFresh_k Q : (1 <= Q)%nat ->
  Z.of_nat (lin3b1_jump.rl (enc (phiO Q (2 * Lp Q - 2)))) = 6 * Z.of_nat Q + 11 + k3 Q.
Proof.
  intro H. pose proof (cO_gen Q H) as E. unfold lin3e16_child.cO in E.
  change (2 * lin3b1_jump.LpN Q - 2)%N with (lin3d23_casc.s0N Q) in E. rewrite lin3d23_casc.s0N_eq, phiON_eq in E. exact E.
Qed.
Lemma mRzF_k p e : (1 <= p)%nat ->
  lin3e55_chk.mRzF p e = 6 * LN_ p - 30 * Z.of_nat p - 61 - 15 * k1 (S p) - 15 * e.
Proof.
  intro Hp. unfold lin3e55_chk.mRzF, mReZ, lin3d28_climb.cstep, lin3d44_partial.fresh.
  rewrite (rlFresh_k (S p) ltac:(lia)), (Uout_k (S p) ltac:(lia)), beta_k, Fc_k.
  rewrite Lp6_Z, tlen_t1, LN_S. change (Z.of_nat 1) with 1.
  rewrite !Nat2Z.inj_succ. lia.
Qed.
End lin3e72_lev.
