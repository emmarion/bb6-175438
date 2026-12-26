From L3 Require lin3e702_origin lin3e772_res lin3x10_even lin3x10_merge.
From Coq Require Import Lia List Arith NArith ZArith Bool.
Import ListNotations.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e15_ucls.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3r20_round lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_val lin3e17_valb lin3e27_merge lin3e28_merge lin3m2_ahalf lin3e20_zone.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cells_max w : (cellsW w <= 3 * N.of_nat (length w))%N.
Proof. exact (lin3e15_ucls.cellsW_le' w). Qed.
Lemma Ev_floor w : okG w -> - (5 * Z.of_nat (length w)) <= Ev w.
Proof.
  intro H. destruct (okG_blk w H) as (F & _). pose proof (idx3 w F) as E. pose proof (cells_max w) as C. lia.
Qed.
Lemma offset_false K z : lin3e772_res.offset K true (KR K) z = lin3e772_res.offset K false (KR K) z + 16 * 4 ^ Z.of_nat K.
Proof.
  unfold lin3e772_res.offset. rewrite lin3e702_origin.origin_shift. rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia. lia.
Qed.
Theorem even_merge_at K r ent k0 jw :
  let z := r + 6 in let D := lin3e772_res.offset K false (KR K) z in
  (2 <= K)%nat -> 0 <= r -> lin3x10_even.EvLand K (Z.to_N r) ->
  8 * (Z.of_nat K + 2) <= D -> 15 * D <= 112 * 4 ^ Z.of_nat K ->
  mwin ent K k0 jw (Z.to_N (D mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists s n rho nE, lin3x10_even.EvenOut K (Z.to_N r) s n /\
    mergeB (S K) s n (6 * LpN K - 4)%N (dtsN K) = Some (PEof K, rho, nE) /\
    3 * Z.of_N rho + Z.of_N nE + 3 = (128 * 4 ^ Z.of_nat K + 1) * z + OGc (S K) (KR K) false + (KU K - KR K) - 6 /\
    psi (FE (PEof K) tE) rho = 128 * 4 ^ Z.of_nat K * z + PEc (S K) (KR K) false.
Proof.
  intros z D HK Hr L Lo Hi W.
  destruct (lin3x10_even.even_child K (Z.to_N r) HK L) as (s & n & O). exists s, n.
  pose proof O as (A & R & _ & U & B & _). rewrite Z2N.id in U, B by exact Hr. fold z in U, B.
  assert (HL : (5 <= LpN K)%N) by (apply LpN_ge5; lia).
  assert (Eh : (LpN (S K) <? s)%N = false).
  { destruct (LpN (S K) <? s)%N eqn:Eh; [exfalso|reflexivity]. unfold lin3x10_even.inReg in R. rewrite Eh in R.
    pose proof (lin3e772_res.hit_offset K s (6 * LpN K - 4)%N (KR K) z) as H0. cbv zeta in H0. rewrite Eh in H0.
    specialize (H0 R ltac:(lia) ltac:(rewrite B; lia)). rewrite offset_false in H0. fold D in H0.
    pose proof (Ev_floor _ (blk_okG (S K) _ (proj2 R))) as F. rewrite blkN_length in F.
    pose proof (pow4_Lp K) as E4. apply (f_equal Z.of_N) in E4. rewrite N2Z.inj_pow, nat_N_Z in E4. change (Z.of_N 4) with 4 in E4.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in E4 by lia. lia. }
  pose proof (lin3x10_merge.merge_even_ex ent K k0 jw s n z) as EX. cbv zeta in EX. rewrite Eh in EX. fold D in EX.
  unfold lin3x10_even.inReg in R. rewrite Eh in R.
  destruct (EX R ltac:(lia) B ltac:(pose proof (Z.pow_pos_nonneg 4 (Z.of_nat K)); lia) Hi W) as (PE & rho & nE & EM).
  destruct (lin3x10_merge.merge_even K s n z ltac:(lia) A ltac:(lia) B U PE rho nE EM) as (EP & V1 & V2). rewrite Eh in V1, V2. subst PE.
  exists rho, nE. split; [exact O|]. split; [exact EM|]. split; assumption.
Qed.
Theorem fee_room K s n rho nE g V :
  mergeB (S K) s n (6 * LpN K - 4)%N (dtsN K) = Some (PEof K, rho, nE) -> psi (FE (PEof K) tE) rho = V ->
  4100 <= Z.of_N g -> V - psi (FE (PEof K) tE) 0 + Z.of_nat (cOv (PEof K)) <= Z.of_N g - 4 ->
  (usedFN (FE (PEof K) tE) rho rho + N.of_nat (cOv (PEof K)) <= g - 4)%N /\
  Z.of_N (lin3x10_merge.restE K g rho) = Z.of_N g - 4 - (V - psi (FE (PEof K) tE) 0) - Z.of_nat (cOv (PEof K)).
Proof.
  intros EM EV Hg Room.
  destruct (mergeB_ok (S K) s n _ _ _ _ _ g 0inf 0inf EM ltac:(lia)) as (_ & Hr & _).
  pose proof (used_psi (FE (PEof K) tE) rho rho (or_introl eq_refl) ltac:(cbn [maxSN isOdd levF]; lia) (N.le_refl _)) as E.
  rewrite N.sub_diag, EV in E. unfold lin3x10_merge.restE. split; lia.
Qed.
