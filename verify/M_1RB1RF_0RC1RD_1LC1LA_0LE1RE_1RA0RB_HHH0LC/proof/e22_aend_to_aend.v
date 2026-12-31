(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e17_word lin3e19_can.
From L3 Require Import d25_to_s5_absorb e0_to_e0_fastphi e15_to_e17_bval e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e22_climb.
Import lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3e15_psi lin3e17_word.
Notation p4 k := (4 ^ N.of_nat k).
Definition exitW (X : list ps) : list ps := removelast X ++ [pinc (lastP X); pB].
(* At a marker the tail t1 adds one to the last digit and starts a digit B. *)
Lemma exit_ok v : NF v -> okW v -> (1 <= length v)%nat -> let W := exitW v in
  okG W /\ length W = S (length v) /\ Ew W = (4 * Z.of_N (Tv v) - 8)%Z /\ cellsW W = cellsW v + 3.
Proof.
  intros N0 K L W. pose proof (last_split v ltac:(intros ->; cbn in L; lia)) as S1. pose proof (Ew_plain v N0) as E. apply okW_okG in K.
  unfold W, exitW. set (u := removelast v) in *. set (y := lastP v) in *. clearbody u y. subst v. apply NF_app in N0 as [Nu Ny]. apply Forall_inv in Ny.
  destruct (landing_suffix u [y] [pinc y; pB] Nu K eq_refl) as (K' & L' & E').
  1, 2: destruct y; try discriminate; vm_compute; repeat split; congruence.
  split; [exact K'|]. split; [exact L'|]. split; [rewrite E', E; reflexivity|].
  rewrite !cellsW_app. destruct y; try discriminate; cbn; lia.
Qed.
Lemma six_LpN n : 6 * LpN n + 2 = 2 * p4 (S n).
Proof. pose proof (lin3e0_fastphi.LpN_q n). lia. Qed.
End lin3e22_climb.

Module lin3e22_aend.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r19_jump lin3r20_round lin3s7_blk lin3r13_psi lin3e15_psi lin3e17_word
 lin3e17_law lin3m2_ahalf.
Lemma p16 p : (16 ^ Z.of_nat p = 4 ^ Z.of_nat p * 4 ^ Z.of_nat p)%Z.
Proof. change 16%Z with (4 * 4)%Z. rewrite Z.pow_mul_l. reflexivity. Qed.
(* The price Y in front of a train of p markers goes on to 4^p Y - 8 (16^p - 1) / 15 behind it. *)
Definition afterValue p (Y : Z) : Z := (4 ^ Z.of_nat p * (Y + 6 * Z.of_N (LpN p) - 6) - cK p)%Z.
Lemma fall_price p Y : (15 * afterValue p Y = 15 * (4 ^ Z.of_nat p * Y) - 8 * (4 ^ Z.of_nat p * 4 ^ Z.of_nat p) + 8)%Z.
Proof.
  unfold afterValue. pose proof (cK_closed p) as EK. pose proof (LpN_Z p) as EL. rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia. rewrite (p16 p) in *.
  set (a := (4 ^ Z.of_nat p)%Z) in *. set (L := Z.of_N (LpN p)) in *. clearbody a L. nia.
Qed.
(* The value of the shorter register that a register of M letters leaves behind q markers, from the price Y in front of them. *)
Definition exitV (q M : nat) (Y : Z) : Z := (64 * 4 ^ Z.of_nat (S (M + q)) + 12 - 32 * afterValue q Y)%Z.
Lemma exitV_15 q M Y : (15 * exitV q M Y = 960 * 4 ^ Z.of_nat (S (M + q)) - 480 * 4 ^ Z.of_nat q * Y + 256 * 16 ^ Z.of_nat q - 76)%Z.
Proof. unfold exitV. pose proof (fall_price q Y). rewrite p16. lia. Qed.
(* The three climbs finish with the same register. Besides its value V,
   only the sum of the counter and the cells in its word is needed.
   Forming the ending adds seven to this sum. *)
Definition atRegisterE PE g V B l rr X :=
  exists w n c, okG w /\ length w = PE /\ c <= 24 * N.of_nat PE /\ (Ew w + Z.of_N c = V + 4)%Z /\
    (Z.of_nat n + Z.of_N (cellsW w) = B + 3 + Z.of_N c)%Z /\
    (c <= g -> X -[tm]->* cfgR l n (enc (fst (phiFN (FE PE tE) (idx w)))) (tc tE *> [S0]^^(N.to_nat (g - c)) *> rr)).
Theorem psiE_life PE rho : rho < LpN PE ->
  Z.of_N (usedFN (FE PE tE) rho rho) = (Ew (blkN PE rho) + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z.
Proof.
  intro Hr.
  assert (HF : famOK (FE PE tE)) by (left; reflexivity).
  rewrite (used_psi (FE PE tE) rho rho HF ltac:(cbn [maxSN]; lia) ltac:(lia)), N.sub_diag.
  unfold psi. rewrite <- !nat_N_Z, !(cells_fam (FE PE tE)) by (try exact HF; cbn [maxSN]; lia).
  cbn [levF rrF isOdd hdF baseF]. unfold gB.
  pose proof (idx3 (blkN PE rho) ltac:(pose proof (valW_blkN PE rho Hr); lia)) as I3.
  rewrite (idx_blkN PE rho Hr), blkN_length in I3. lia.
Qed.
Lemma registerE_ovf PE g V B l K rr X :
  atRegisterE PE g V B (ls l K) rr X ->
  let life := (V + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z in
  (life + Z.of_nat (cOv PE) + 4 <= Z.of_N g)%Z ->
  exists rho n, (5 + 3 * Z.of_nat rho + Z.of_nat n = V + 2 * Z.of_nat PE + B + 12)%Z /\
    X -[tm]->+ lin3t_round.CHr l K (repeat Tp (S (3 + (3 * rho + n))))
         (WOv PE *> [S0]^^(Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (cOv PE))) *> rr).
Proof.
  intros (w & n & c & Hw & L & _ & EV & C & R) life Room.
  destruct (okG_blk _ Hw) as (_ & Hlt & Hb). rewrite L in Hlt, Hb.
  pose proof (idx3 _ (okG_fex _ Hw)) as I. rewrite L in I.
  pose proof (psiE_life _ _ Hlt) as U. rewrite Hb in U. unfold life in *. clear life.
  exists (N.to_nat (idx w)), n. split; [lia|].
  eapply evstep_progress_trans; [apply R; lia|].
  rewrite <- Z_N_nat. refine (ovf_N PE (idx w) l K n _ _ rr Hlt _). lia.
Qed.
End lin3e22_aend.
