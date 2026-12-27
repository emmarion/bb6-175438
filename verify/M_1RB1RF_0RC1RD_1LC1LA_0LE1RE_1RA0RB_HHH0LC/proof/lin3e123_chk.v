From L3 Require Import e105_to_e107_skel e111_to_e612_bound e48_to_e88_norm e51_to_e111_item e51_to_e93_frz.
From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require lin3e51_wakef lin3e93_sweep.
Import lin3e51_wakef lin3e51_vbf lin3e51_sweepv lin3e51_vseg lin3e93_sweep lin3e105_skel lin3e107_skel lin3e111_conv lin3e111_marg lin3e123_tg.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cst : Type := (kd * nat * nat * N * Z)%type.
Definition toT (t : cst) : tst := let '(k, hl, bp, q, c) := t in ((k, hl, N.to_nat q, bp), c).
Definition zex (hl : nat) (q : N) : Z := (2 * Z.of_N q + (if Nat.eqb hl 0 then 1 else 2))%Z.
Definition cost (e z : Z) : Z := (2 ^ Z.max (e + 32 - z) 0 + 1)%Z.
Definition bqe (q : N) : Z := (11 + 4 * Z.of_N (N.size (q + 2)))%Z.
Lemma p4_pow q : p4 (N.to_nat q) = (2 ^ (2 * Z.of_N q))%Z.
Proof. rewrite p4_eq, N_nat_Z. change 4%Z with (2 ^ 2)%Z. rewrite <- Z.pow_mul_r by lia. reflexivity. Qed.
Lemma p4_powz q : p4 q = (2 ^ (2 * Z.of_nat q))%Z.
Proof. rewrite p4_eq. change 4%Z with (2 ^ 2)%Z. rewrite <- Z.pow_mul_r by lia. reflexivity. Qed.
Lemma zlK_zex k hl q bp : zlK (k, hl, N.to_nat q, bp) = (2 ^ zex hl q)%Z.
Proof.
  unfold zlK, zex. rewrite p4_pow. destruct (Nat.eqb hl 0).
  - rewrite Z.pow_add_r by lia. change (2 ^ 1)%Z with 2%Z. ring.
  - rewrite Z.pow_add_r by lia. change (2 ^ 2)%Z with 4%Z. ring.
Qed.
Lemma cost_ok e z X sm : (0 <= e)%Z -> (0 <= z)%Z -> (X <= 2 ^ e + sm)%Z -> (UU * sm <= 2 ^ z)%Z -> (UU * X <= cost e z * 2 ^ z)%Z.
Proof.
  intros He Hz HX Hs. unfold cost. pose proof UU_pos as UP.
  assert (A : (UU * 2 ^ e <= 2 ^ Z.max (e + 32 - z) 0 * 2 ^ z)%Z).
  { rewrite <- Z.pow_add_r by lia. unfold UU. rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  assert (B : (UU * X <= UU * (2 ^ e + sm))%Z) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (UU * (2 ^ e + sm))%Z with (UU * 2 ^ e + UU * sm)%Z in B by ring.
  replace ((2 ^ Z.max (e + 32 - z) 0 + 1) * 2 ^ z)%Z with (2 ^ Z.max (e + 32 - z) 0 * 2 ^ z + 2 ^ z)%Z by ring. lia.
Qed.
Lemma bqe_ok q : (BQ (N.to_nat q) <= 2 ^ bqe q)%Z.
Proof.
  pose proof (BQ_poly (N.to_nat q)) as B. rewrite N_nat_Z in B. unfold bqe.
  pose proof (N.size_gt (q + 2)) as SG.
  assert (S0 : (Z.of_N (q + 2) < Z.of_N (2 ^ N.size (q + 2)))%Z) by lia. rewrite N2Z.inj_pow in S0.
  assert (S1 : (Z.of_N q + 2 <= 2 ^ Z.of_N (N.size (q + 2)))%Z) by lia.
  assert (S2 : ((Z.of_N q + 2) ^ 4 <= (2 ^ Z.of_N (N.size (q + 2))) ^ 4)%Z) by (apply Z.pow_le_mono_l; lia).
  rewrite <- Z.pow_mul_r in S2 by lia. rewrite Z.pow_add_r by lia. change (2 ^ 11)%Z with 2048%Z.
  replace (4 * Z.of_N (N.size (q + 2)))%Z with (Z.of_N (N.size (q + 2)) * 4)%Z by ring. lia.
Qed.
Lemma pow2_le a b : (0 <= a <= b)%Z -> (2 ^ a <= 2 ^ b)%Z.
Proof. intro H. apply Z.pow_le_mono_r; lia. Qed.
Ltac sh := match goal with |- Some (_, _, ?x, _) = Some (_, _, ?y, _) => replace y with x by lia; reflexivity end.
Lemma kmk_shift k hl q bp rho : 1 <= q ->
  kmk (k, hl, q, bp) rho = match kmk (k, hl, 1, bp) rho with Some (k', hl', q1, bp') => Some (k', hl', q + q1 - 1, bp') | None => None end.
Proof.
  intro H. unfold kmk. destruct k; cbv beta iota; [sh|sh|].
  destruct bp as [|[|[|[|bp]]]]; cbv beta iota; try reflexivity; try (sh).
  destruct (Nat.eqb hl 1); cbv beta iota; sh.
Qed.
Lemma kend_shift k hl q bp o rho : 1 <= q ->
  kend (k, hl, q, bp) o rho = match kend (k, hl, 1, bp) o rho with Some (k', hl', q1, bp') => Some (k', hl', q + q1 - 1, bp') | None => None end.
Proof.
  intro H. unfold kend. destruct k.
  - destruct ((bp <? 3) || (bp =? 4)); [|reflexivity]. destruct o; cbv beta iota; sh.
  - destruct ((bp =? 0) || (bp =? 2) || (bp =? 4)); [|reflexivity]. destruct o; [destruct (Nat.eqb hl 1)|]; cbv beta iota; sh.
  - destruct o; destruct bp as [|[|[|[|bp]]]]; cbv beta iota; try reflexivity; sh.
Qed.
Lemma kfrzX_shift k hl q bp : 1 <= q ->
  kfrzX (k, hl, q, bp) = match kfrzX (k, hl, 1, bp) with Some (k', hl', q1, bp') => Some (k', hl', q + q1 - 1, bp') | None => None end.
Proof.
  intro H. unfold kfrzX, kfrz. destruct k.
  - destruct ((bp =? 1) || (bp =? 3) || (bp =? 5)); [|reflexivity]. destruct (Nat.eqb hl 1); cbv beta iota; sh.
  - destruct (bp =? 3); [|reflexivity]. destruct (Nat.eqb hl 1); cbv beta iota; sh.
  - destruct (bp =? 1); [|reflexivity]. destruct (Nat.eqb hl 1); cbv beta iota; sh.
Qed.
Definition gneed (k : kd) (bp : nat) : nat :=
  match k with
  | KE => match bp with 0 | 1 | 2 | 4 => 0 | _ => 2 end
  | K1 => match bp with 0 => 0 | 2 | 4 => 1 | _ => 2 end
  | KV => match bp with 0 => 0 | _ => 2 end
  end.
Lemma mkGc_gneed k bp q : mkGc k bp q = match gneed k bp with 0 => 0%Z | 1 => 4%Z | _ => BQ q end.
Proof. destruct k; destruct bp as [|[|[|[|[|bp]]]]]; reflexivity. Qed.
Definition cmk (t : cst) (rho : nat) (blo bhi : Z) : option cst :=
  let '(k, hl, bp, q, c) := t in
  match kmk (k, hl, 1, bp) rho with
  | Some (k', hl', q1, bp') =>
      let q' := (q + N.of_nat q1 - 1)%N in
      if ((64 <=? q)%N && (1 <=? c)%Z && (0 <=? blo)%Z && (blo <=? bhi)%Z &&
          (match gneed k bp with 0 => true | 1 => (2 <=? blo)%Z | _ => (bqe q <=? blo)%Z end))%bool
      then Some (k', hl', bp', q', (c - cost bhi (zex hl' q'))%Z) else None
  | None => None
  end.
Ltac bz := repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _)%N = true |- _ => apply N.leb_le in H
  | H : (_ =? _) = true |- _ => apply Nat.eqb_eq in H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  end.
Lemma zex_ge hl q : (63 <= q)%N -> (127 <= zex hl q)%Z.
Proof. unfold zex. destruct (Nat.eqb hl 0); lia. Qed.
Lemma UU_small sm z : (sm <= 256)%Z -> (127 <= z)%Z -> (UU * sm <= 2 ^ z)%Z.
Proof.
  intros Hs Hz. pose proof (pow2_le 127 z ltac:(lia)) as P. unfold UU.
  assert (2 ^ 32 * sm <= 2 ^ 32 * 256)%Z by (apply Z.mul_le_mono_nonneg_l; [vm_compute; discriminate|lia]).
  assert (2 ^ 32 * 256 <= 2 ^ 127)%Z by (vm_compute; discriminate). lia.
Qed.
Theorem cmk_ok t rho blo bhi t' : cmk t rho blo bhi = Some t' -> Tmk (toT t) (rho, 2 ^ blo, 2 ^ bhi)%Z (toT t').
Proof.
  destruct t as [[[[k hl] bp] q] c]. unfold cmk.
  destruct (kmk (k, hl, 1, bp) rho) as [[[[k' hl'] q1] bp']|] eqn:EK; [|discriminate].
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:C; [|discriminate] end.
  intro H. apply Some_inj in H. subst t'. bz. cbn [toT]. unfold Tmk.
  assert (Eq' : N.to_nat (q + N.of_nat q1 - 1) = N.to_nat q + q1 - 1) by lia.
  split; [lia|]. split; [assumption|]. split; [rewrite kmk_shift, EK, Eq' by lia; reflexivity|].
  split.
  - rewrite mkGc_gneed. pose proof (Z.pow_pos_nonneg 2 blo ltac:(lia) ltac:(lia)) as PB.
    destruct (gneed k bp) as [|[|g]]; [lia| |].
    + bz. pose proof (pow2_le 2 blo ltac:(lia)). change (2 ^ 2)%Z with 4%Z in *. lia.
    + bz. pose proof (bqe_ok q). pose proof (pow2_le (bqe q) blo ltac:(unfold bqe in *; lia)). lia.
  - rewrite zlK_zex. replace (c - (c - cost bhi (zex hl' (q + N.of_nat q1 - 1))))%Z with (cost bhi (zex hl' (q + N.of_nat q1 - 1))) by ring.
    pose proof (zex_ge hl' (q + N.of_nat q1 - 1) ltac:(lia)) as ZG.
    apply (cost_ok bhi _ _ 28); [lia|lia|lia|apply UU_small; lia].
Qed.
Definition cend (t : cst) (o : bool) (rho : nat) (blo bhi : Z) : option cst :=
  let '(k, hl, bp, q, c) := t in
  match kend (k, hl, 1, bp) o rho with
  | Some (k', hl', q1, bp') =>
      let q' := (q + N.of_nat q1 - 1)%N in
      if ((64 <=? q)%N && (1 <=? c)%Z && (0 <=? blo)%Z && (blo <=? bhi)%Z && (bqe q <=? blo)%Z)%bool
      then Some (k', hl', bp', q', (c - cost bhi (zex hl' q'))%Z) else None
  | None => None
  end.
Theorem cend_ok t o rho blo bhi t' : cend t o rho blo bhi = Some t' -> Tend (toT t) o (rho, 2 ^ blo, 2 ^ bhi)%Z (toT t').
Proof.
  destruct t as [[[[k hl] bp] q] c]. unfold cend.
  destruct (kend (k, hl, 1, bp) o rho) as [[[[k' hl'] q1] bp']|] eqn:EK; [|discriminate].
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:C; [|discriminate] end.
  intro H. apply Some_inj in H. subst t'. bz. cbn [toT]. unfold Tend. cbn [qK].
  assert (Eq' : N.to_nat (q + N.of_nat q1 - 1) = N.to_nat q + q1 - 1) by lia.
  split; [lia|]. split; [assumption|]. split; [rewrite kend_shift, EK, Eq' by lia; reflexivity|].
  split.
  - pose proof (bqe_ok q). pose proof (pow2_le (bqe q) blo ltac:(unfold bqe in *; lia)). lia.
  - rewrite zlK_zex. replace (c - (c - cost bhi (zex hl' (q + N.of_nat q1 - 1))))%Z with (cost bhi (zex hl' (q + N.of_nat q1 - 1))) by ring.
    pose proof (zex_ge hl' (q + N.of_nat q1 - 1) ltac:(lia)) as ZG.
    apply (cost_ok bhi _ _ 256); [lia|lia|lia|apply UU_small; lia].
Qed.
Lemma Tmk_weak t rho glo ghi t' glo' ghi' : Tmk t (rho, glo, ghi) t' -> (glo <= glo')%Z -> (ghi' <= ghi)%Z -> Tmk t (rho, glo', ghi') t'.
Proof.
  destruct t as [K c], t' as [K' c']. destruct K as [[[k hl] q] bp]. unfold Tmk. intros (A & B & C & D & E) H1 H2.
  pose proof UU_pos. repeat split; try assumption; try lia.
  assert (UU * (ghi' + 28) <= UU * (ghi + 28))%Z by (apply Z.mul_le_mono_nonneg_l; lia). lia.
Qed.
Lemma Tend_weak t o rho glo ghi t' glo' ghi' : Tend t o (rho, glo, ghi) t' -> (glo <= glo')%Z -> (ghi' <= ghi)%Z -> Tend t o (rho, glo', ghi') t'.
Proof.
  destruct t as [K c], t' as [K' c']. unfold Tend. intros (A & B & C & D & E) H1 H2.
  pose proof UU_pos. repeat split; try assumption; try lia.
  assert (UU * (ghi' + 256) <= UU * (ghi + 256))%Z by (apply Z.mul_le_mono_nonneg_l; lia). lia.
Qed.
Lemma pow4_lin j : (3 * Z.of_nat j + 1 <= 4 ^ Z.of_nat j)%Z.
Proof.
  induction j as [|j IH]; [vm_compute; discriminate|]. replace (Z.of_nat (S j)) with (Z.succ (Z.of_nat j)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma LpF_Z j : (6 * Z.of_N (lin3e0_fastphi.LpF j) = 8 * 4 ^ Z.of_nat j - 2)%Z.
Proof. pose proof (six_LZ j). lia. Qed.
Lemma room_bd k p : let p' := (if isV k then p - 1 else p) in
  (2 ^ (2 * Z.of_nat p' + 2) <= frzroom k p <= 2 ^ (2 * Z.of_nat p' + 3) - 2)%Z.
Proof.
  cbv zeta. unfold frzroom. set (p' := if isV k then p - 1 else p).
  rewrite <- lin3e0_fastphi.LpF_eq. pose proof (LpF_Z p') as E. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. rewrite E.
  rewrite !Z.pow_add_r by lia. rewrite <- p4_powz, p4_eq. change (2 ^ 2)%Z with 4%Z. change (2 ^ 3)%Z with 8%Z.
  assert (0 < 4 ^ Z.of_nat p')%Z by (apply Z.pow_pos_nonneg; lia). lia.
Qed.
Lemma bneed_Z p : (Z.of_N (bneed p) = 8 * Z.of_N (lin3e0_fastphi.LpF p) + 1 - 3 * Z.of_nat p)%Z.
Proof. unfold bneed. pose proof (LpF_Z p) as E. pose proof (pow4_lin p) as L. lia. Qed.
Lemma bneedV_Z p : 1 <= p -> (Z.of_N (bneedV p) = 8 * Z.of_N (lin3e0_fastphi.LpF (p - 1)) + 1 - 3 * Z.of_nat p)%Z.
Proof. intro H. unfold bneedV. pose proof (LpF_Z (p - 1)) as E. pose proof (pow4_lin (p - 1)) as L. lia. Qed.
Lemma bn_le k p : (if isV k then 1 <= p else True) -> let p' := (if isV k then p - 1 else p) in
  (Z.of_N (if isV k then bneedV p else bneed p) <= 2 ^ (2 * Z.of_nat p' + 4))%Z.
Proof.
  intros H. cbv zeta. rewrite Z.pow_add_r by lia. rewrite <- p4_powz, p4_eq. change (2 ^ 4)%Z with 16%Z.
  destruct (isV k).
  - rewrite (bneedV_Z p H). pose proof (LpF_Z (p - 1)) as E. assert (0 < 4 ^ Z.of_nat (p - 1))%Z by (apply Z.pow_pos_nonneg; lia). lia.
  - rewrite (bneed_Z p). pose proof (LpF_Z p) as E. assert (0 < 4 ^ Z.of_nat p)%Z by (apply Z.pow_pos_nonneg; lia). lia.
Qed.
Lemma bn_m4 k p : (if isV k then 1 <= p else True) ->
  ((if isV k then bneedV p else bneed p) mod 4 = (1 + N.of_nat p) mod 4)%N.
Proof.
  intro H. destruct (isV k).
  - pose proof (bneedV_Z p H) as E. pose proof (LpF_Z (p - 1)). pose proof (pow4_lin (p - 1)). lia.
  - pose proof (bneed_Z p) as E. pose proof (LpF_Z p). pose proof (pow4_lin p). lia.
Qed.
Definition cfrz (t : cst) (p : N) (blo : Z) : option cst :=
  let '(k, hl, bp, q, c) := t in
  match kfrzX (k, hl, 1, bp) with
  | Some (k', hl', q1, bp') =>
      let q' := (q + N.of_nat q1 - 1)%N in let p' := (if isV k then p - 1 else p)%N in
      if ((64 <=? q)%N && (1 <=? c)%Z && (if isV k then 3 <=? p else 1 <=? p)%N && (2 * Z.of_N p' + 4 <=? blo)%Z && (bqe q <=? 2 * Z.of_N p' + 2)%Z)%bool
      then Some (k', hl', bp', q', (c - cost (2 * Z.of_N p' + 3) (zex hl' q'))%Z) else None
  | None => None
  end.
Theorem cfrz_ok t p blo t' : cfrz t p blo = Some t' -> fzOK (N.to_nat p) -> Tfrz (toT t) (N.to_nat p) (2 ^ blo)%Z (toT t').
Proof.
  destruct t as [[[[k hl] bp] q] c]. unfold cfrz.
  destruct (kfrzX (k, hl, 1, bp)) as [[[[k' hl'] q1] bp']|] eqn:EK; [|discriminate].
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:C; [|discriminate] end.
  intros H HO. apply Some_inj in H. subst t'. bz. cbn [toT]. unfold Tfrz. cbn [qK kK].
  assert (Eq' : N.to_nat (q + N.of_nat q1 - 1) = N.to_nat q + q1 - 1) by lia.
  set (pn := N.to_nat p). set (p' := if isV k then pn - 1 else pn).
  assert (Ep : Z.of_N (if isV k then p - 1 else p)%N = Z.of_nat p') by (unfold p', pn; destruct (isV k); lia).
  rewrite Ep in *.
  assert (Hp1 : if isV k then 3 <= pn else 1 <= pn) by (unfold pn; destruct (isV k); bz; lia).
  pose proof (room_bd k pn) as RB. cbv zeta in RB. fold p' in RB.
  pose proof (bn_le k pn ltac:(destruct (isV k); [lia|exact I])) as BL. cbv zeta in BL. fold p' in BL.
  split; [lia|]. split; [assumption|]. split; [rewrite kfrzX_shift, EK, Eq' by lia; reflexivity|]. split; [exact HO|]. split; [exact Hp1|].
  split; [pose proof (pow2_le (2 * Z.of_nat p' + 4) blo ltac:(lia)); lia|].
  split.
  - pose proof (bqe_ok q). pose proof (pow2_le (bqe q) (2 * Z.of_nat p' + 2) ltac:(unfold bqe in *; lia)). lia.
  - rewrite zlK_zex. match goal with |- (_ <= (c - (c - ?d)) * _)%Z => replace (c - (c - d))%Z with d by ring end.
    pose proof (zex_ge hl' (q + N.of_nat q1 - 1) ltac:(lia)) as ZG.
    apply (cost_ok (2 * Z.of_nat p' + 3) _ _ 40); [lia|lia|lia|apply UU_small; lia].
Qed.
Definition ctr2 (t : cst) (q0 n : N) : option cst :=
  let '(k, hl, bp, q, c) := t in
  let c' := (c - cost (2 * Z.of_N (q0 + n)) (zex hl q))%Z in
  if (negb (isV k) && (bp =? 2) && (0 <=? c')%Z)%bool then Some (k, hl, 2, (q + n)%N, c') else None.
Theorem ctr2_ok t q0 n t' : ctr2 t q0 n = Some t' -> Ttr2 (toT t) (N.to_nat q0) (N.to_nat n) (toT t').
Proof.
  destruct t as [[[[k hl] bp] q] c]. unfold ctr2. cbv zeta.
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:C; [|discriminate] end.
  intro H. apply Some_inj in H. subst t'. bz. cbn [toT]. unfold Ttr2.
  split; [destruct k; cbn in *; congruence|]. split; [assumption|]. split; [assumption|].
  split; [replace (N.to_nat (q + n)) with (N.to_nat q + N.to_nat n) by lia; reflexivity|].
  rewrite zlK_zex. match goal with |- (_ <= (c - (c - ?d)) * _)%Z => replace (c - (c - d))%Z with d by ring end.
  replace (N.to_nat q0 + N.to_nat n) with (N.to_nat (q0 + n)) by lia. rewrite p4_pow.
  apply (cost_ok (2 * Z.of_N (q0 + n)) _ _ 0); [lia|unfold zex; destruct (Nat.eqb hl 0); lia|lia|].
  assert (0 < 2 ^ zex hl q)%Z by (apply Z.pow_pos_nonneg; [lia|unfold zex; destruct (Nat.eqb hl 0); lia]). lia.
Qed.
Lemma Tsegs_app t a t1 : Tsegs t a t1 -> forall b t', Tsegs t1 b t' -> Tsegs t (a ++ b) t'.
Proof.
  induction 1 as [t|t g t1 r t2 HT HR IH|t q0 r t2 HR IH|t q0 n t1 r t2 HT HR IH|t q0 n t1 r t2 HT HR IH]; intros b t' H2; cbn [app].
  - exact H2.
  - exact (Ts_mk _ _ _ _ _ HT (IH b t' H2)).
  - exact (Ts_d0 _ _ _ _ (IH b t' H2)).
  - exact (Ts_d1 _ _ _ _ _ _ HT (IH b t' H2)).
  - exact (Ts_d2 _ _ _ _ _ _ HT (IH b t' H2)).
Qed.
Fixpoint ctrain (fuel : nat) (t : cst) (q0 n : N) : option cst :=
  if (n =? 0)%N then Some t else
  let '(k, hl, bp, q, c) := t in
  if (negb (isV k) && (bp =? 2))%bool then ctr2 t q0 n
  else match fuel with
       | O => None
       | S f => let j := Z.of_N (q0 + n - 1) in
                match cmk t 2 (2 * j + 2) (2 * j + 3) with Some t1 => ctrain f t1 q0 (n - 1) | None => None end
       end.
Theorem ctrain_ok fuel : forall t q0 n t', ctrain fuel t q0 n = Some t' -> Tsegs (toT t) [SDt (N.to_nat q0) (N.to_nat n)] (toT t').
Proof.
  induction fuel as [|f IH]; intros t q0 n t' H; cbn [ctrain] in H.
  - destruct (n =? 0)%N eqn:E0.
    + apply N.eqb_eq in E0. subst n. apply Some_inj in H. subst t'. apply Ts_d0, Ts_nil.
    + destruct t as [[[[k hl] bp] q] c]. destruct (negb (isV k) && (bp =? 2))%bool; [|discriminate].
      exact (Ts_d2 _ _ _ _ _ _ (ctr2_ok _ _ _ _ H) (Ts_nil _)).
  - destruct (n =? 0)%N eqn:E0.
    + apply N.eqb_eq in E0. subst n. apply Some_inj in H. subst t'. apply Ts_d0, Ts_nil.
    + apply N.eqb_neq in E0. destruct t as [[[[k hl] bp] q] c]. destruct (negb (isV k) && (bp =? 2))%bool.
      * exact (Ts_d2 _ _ _ _ _ _ (ctr2_ok _ _ _ _ H) (Ts_nil _)).
      * destruct (cmk (k, hl, bp, q, c) 2 (2 * Z.of_N (q0 + n - 1) + 2) (2 * Z.of_N (q0 + n - 1) + 3)) as [t1|] eqn:E1; [|discriminate].
        replace (N.to_nat n) with (S (N.to_nat (n - 1))) by lia.
        apply (Ts_d1 _ _ _ (toT t1)); [|exact (IH t1 q0 (n - 1)%N t' H)].
        pose proof (cmk_ok _ _ _ _ _ E1) as HM.
        replace (N.to_nat q0 + N.to_nat (n - 1)) with (N.to_nat (q0 + n - 1)) by lia. unfold sixG.
        pose proof (LpF_Z (N.to_nat (q0 + n - 1))) as E6. rewrite N_nat_Z in E6.
        assert (EP : (4 ^ Z.of_N (q0 + n - 1) = 2 ^ (2 * Z.of_N (q0 + n - 1)))%Z) by (change 4%Z with (2 ^ 2)%Z; rewrite <- Z.pow_mul_r by lia; reflexivity).
        assert (0 < 2 ^ (2 * Z.of_N (q0 + n - 1)))%Z by (apply Z.pow_pos_nonneg; lia).
        apply (Tmk_weak _ _ _ _ _ _ _ HM); rewrite N2Z.inj_mul; change (Z.of_N 6) with 6%Z; rewrite E6, EP, !Z.pow_add_r by lia;
          change (2 ^ 2)%Z with 4%Z; change (2 ^ 3)%Z with 8%Z; lia.
Qed.
Inductive sgb := GBm (rho : nat) (blo bhi : Z) | DBt (q0 n : N).
Definition toSeg (x : sgb) : segB := match x with GBm rho blo bhi => SGm (rho, 2 ^ blo, 2 ^ bhi)%Z | DBt q0 n => SDt (N.to_nat q0) (N.to_nat n) end.
Fixpoint csegs (t : cst) (ss : list sgb) : option cst :=
  match ss with
  | [] => Some t
  | GBm rho blo bhi :: r => match cmk t rho blo bhi with Some t1 => csegs t1 r | None => None end
  | DBt q0 n :: r => match ctrain 3 t q0 n with Some t1 => csegs t1 r | None => None end
  end.
Theorem csegs_ok ss : forall t t', csegs t ss = Some t' -> Tsegs (toT t) (map toSeg ss) (toT t').
Proof.
  induction ss as [|x r IH]; intros t t' H; cbn [csegs] in H.
  - apply Some_inj in H. subst t'. apply Ts_nil.
  - destruct x as [rho blo bhi|q0 n]; cbn [map toSeg].
    + destruct (cmk t rho blo bhi) as [t1|] eqn:E1; [|discriminate]. exact (Ts_mk _ _ _ _ _ (cmk_ok _ _ _ _ _ E1) (IH t1 t' H)).
    + destruct (ctrain 3 t q0 n) as [t1|] eqn:E1; [|discriminate].
      exact (Tsegs_app _ _ _ (ctrain_ok 3 _ _ _ _ E1) _ _ (IH t1 t' H)).
Qed.
Inductive obb := OAb (ss : list sgb) (rho : nat) (blo bhi : Z) | OBb (p : N) (rho : nat) (blo bhi : Z) | OTb (ss : list sgb) (rho : nat) (blo bhi : Z).
Definition toOb (x : obb) : objB :=
  match x with
  | OAb ss rho blo bhi => BA (map toSeg ss) (rho, 2 ^ blo, 2 ^ bhi)%Z
  | OBb p rho blo bhi => BB (N.to_nat p) (rho, 2 ^ blo, 2 ^ bhi)%Z
  | OTb ss rho blo bhi => BT (map toSeg ss) (rho, 2 ^ blo, 2 ^ bhi)%Z
  end.
Definition kC (t : cst) : kd := let '(k, _, _, _, _) := t in k.
Definition cobj (t : cst) (x : obb) : option cst :=
  match x with
  | OAb ss rho blo bhi => match csegs t ss with Some t1 => cend t1 true rho blo bhi | None => None end
  | OTb ss rho blo bhi => match csegs t ss with Some t1 => cend t1 false rho blo bhi | None => None end
  | OBb p rho blo bhi =>
      let p' := (if isV (kC t) then p - 1 else p)%N in
      let rho' := N.to_nat ((N.of_nat rho + 4 - (1 + p) mod 4) mod 4) in
      if (2 * Z.of_N p' + 5 <=? blo)%Z then
        match cfrz t p blo with
        | Some t1 => match ctrain 3 t1 0 p' with Some t2 => cend t2 false rho' (blo - 1) bhi | None => None end
        | None => None
        end
      else None
  end.
Definition fzX (x : obb) : Prop := match x with OBb p _ _ _ => fzOK (N.to_nat p) | _ => True end.
Theorem cobj_ok t x t' : cobj t x = Some t' -> fzX x -> Tobj (toT t) (toOb x) (toT t').
Proof.
  destruct x as [ss rho blo bhi|p rho blo bhi|ss rho blo bhi]; cbn [cobj toOb fzX]; intros H HO.
  - destruct (csegs t ss) as [t1|] eqn:E1; [|discriminate]. exact (To_A _ _ _ _ _ (csegs_ok _ _ _ E1) (cend_ok _ _ _ _ _ _ H)).
  - cbv zeta in H. destruct (2 * Z.of_N (if isV (kC t) then p - 1 else p) + 5 <=? blo)%Z eqn:C; [|discriminate]. apply Z.leb_le in C.
    destruct (cfrz t p blo) as [t1|] eqn:E1; [|discriminate].
    destruct (ctrain 3 t1 0 (if isV (kC t) then p - 1 else p)%N) as [t2|] eqn:E2; [|discriminate].
    assert (EkK : kK (fst (toT t)) = kC t) by (destruct t as [[[[k hl] bp] q] c]; reflexivity).
    pose proof (cfrz_ok _ _ _ _ E1 HO) as HF.
    assert (Hp1 : if isV (kC t) then 3 <= N.to_nat p else 1 <= N.to_nat p).
    { destruct t as [[[[k hl] bp] q] c], t1 as [[[[k1 hl1] bp1] q1] c1]. cbn [toT] in HF. destruct HF as (_ & _ & _ & _ & HH & _). exact HH. }
    apply (To_B _ _ _ (toT t1) (toT t2)).
    + exact HF.
    + rewrite EkK. pose proof (ctrain_ok 3 _ _ _ _ E2) as HT. change (N.to_nat 0) with 0 in HT.
      replace (N.to_nat (if isV (kC t) then (p - 1)%N else p)) with (if isV (kC t) then N.to_nat p - 1 else N.to_nat p) in HT by (destruct (isV (kC t)); lia).
      exact HT.
    + rewrite EkK. pose proof (cend_ok _ _ _ _ _ _ H) as HE. unfold subGZ.
      set (pn := N.to_nat p) in *. set (bn := if isV (kC t) then bneedV pn else bneed pn).
      pose proof (bn_m4 (kC t) pn ltac:(destruct (isV (kC t)); [lia|exact I])) as BM. fold bn in BM.
      pose proof (bn_le (kC t) pn ltac:(destruct (isV (kC t)); [lia|exact I])) as BL. cbv zeta in BL. fold bn in BL.
      assert (Ep : Z.of_N (if isV (kC t) then p - 1 else p)%N = Z.of_nat (if isV (kC t) then pn - 1 else pn)) by (unfold pn; destruct (isV (kC t)); lia).
      rewrite Ep in C. set (p' := if isV (kC t) then pn - 1 else pn) in *.
      assert (ER : N.to_nat ((N.of_nat rho + 4 - bn mod 4) mod 4) = N.to_nat ((N.of_nat rho + 4 - (1 + p) mod 4) mod 4)).
      { rewrite BM. unfold pn. rewrite N2Nat.id. reflexivity. }
      rewrite ER.
      pose proof (pow2_le (2 * Z.of_nat p' + 4) (blo - 1) ltac:((clear - BM C bn p' pn; lia))) as P1.
      assert (P2 : (2 ^ blo = 2 * 2 ^ (blo - 1))%Z) by (replace blo with (Z.succ (blo - 1)) at 1 by (clear; lia); rewrite Z.pow_succ_r by (clear - BM C bn p' pn; lia); reflexivity).
      apply (Tend_weak _ _ _ _ _ _ _ _ HE); (first [clear - BL C P1 P2 bn p' pn; lia | clear - C bn pn; lia | lia]).
  - destruct (csegs t ss) as [t1|] eqn:E1; [|discriminate]. exact (To_T _ _ _ _ _ (csegs_ok _ _ _ E1) (cend_ok _ _ _ _ _ _ H)).
Qed.
Inductive itb := JOc (x : obb) | JMc (rho : nat) (blo bhi : Z).
Definition toIt (x : itb) : itB := match x with JOc o => JOb (toOb o) | JMc rho blo bhi => JMb (rho, 2 ^ blo, 2 ^ bhi)%Z end.
Definition fzI (x : itb) : Prop := match x with JOc o => fzX o | _ => True end.
Fixpoint cchk (t : cst) (xs : list itb) : option cst :=
  match xs with
  | [] => Some t
  | JOc o :: r => match cobj t o with Some t1 => cchk t1 r | None => None end
  | JMc rho blo bhi :: r => match cmk t rho blo bhi with Some t1 => cchk t1 r | None => None end
  end.
Theorem cchk_ok xs : forall t t', cchk t xs = Some t' -> Forall fzI xs -> TG (toT t) (map toIt xs) (toT t').
Proof.
  induction xs as [|x r IH]; intros t t' H HF; cbn [cchk] in H.
  - apply Some_inj in H. subst t'. apply TG_nil.
  - inversion HF as [|x0 r0 HX HR]; subst. destruct x as [o|rho blo bhi]; cbn [map toIt].
    + destruct (cobj t o) as [t1|] eqn:E1; [|discriminate]. exact (TG_obj _ _ _ _ _ (cobj_ok _ _ _ E1 HX) (IH t1 t' H HR)).
    + destruct (cmk t rho blo bhi) as [t1|] eqn:E1; [|discriminate]. exact (TG_mk _ _ _ _ _ (cmk_ok _ _ _ _ _ E1) (IH t1 t' H HR)).
Qed.
Definition cendF (t : cst) (o : bool) : option (kd * nat * N * Z) :=
  let '(k, hl, bp, q, c) := t in
  match kend (k, hl, 1, bp) o 0 with
  | Some (k', hl', q1, _) => if ((64 <=? q)%N && (2 <=? c)%Z)%bool then Some (k', hl', (q + N.of_nat q1 - 1)%N, (c - 1)%Z) else None
  | None => None
  end.
Lemma kend_rho K o rho k' hl' q' x rho' : kend K o rho = Some (k', hl', q', x) -> kend K o rho' = Some (k', hl', q', rho').
Proof.
  destruct K as [[[k hl] q] bp]. unfold kend. destruct k.
  - destruct ((bp <? 3) || (bp =? 4)); [|discriminate]. destruct o; intro H; apply Some_inj in H; injection H as <- <- <- _; reflexivity.
  - destruct ((bp =? 0) || (bp =? 2) || (bp =? 4)); [|discriminate]. destruct o; intro H; apply Some_inj in H; injection H as <- <- <- _; reflexivity.
  - destruct o; destruct bp as [|[|[|[|bp]]]]; try discriminate; intro H; apply Some_inj in H; injection H as <- <- <- _; reflexivity.
Qed.
Lemma kend_q1 k hl bp o rho k' hl' q1 bp' : kend (k, hl, 1, bp) o rho = Some (k', hl', q1, bp') -> 2 <= q1.
Proof.
  unfold kend. destruct k.
  - destruct ((bp <? 3) || (bp =? 4)); [|discriminate]. destruct o; intro H; apply Some_inj in H; injection H as _ _ <- _; lia.
  - destruct ((bp =? 0) || (bp =? 2) || (bp =? 4)); [|discriminate]. destruct o; [destruct (Nat.eqb hl 1)|]; intro H; apply Some_inj in H; injection H as _ _ <- _; lia.
  - destruct o; destruct bp as [|[|[|[|bp]]]]; try discriminate; intro H; apply Some_inj in H; injection H as _ _ <- _; lia.
Qed.
Theorem cendF_ok t o k' hl' q' c' : cendF t o = Some (k', hl', q', c') -> TendF (toT t) o k' hl' (N.to_nat q') c'.
Proof.
  destruct t as [[[[k hl] bp] q] c]. unfold cendF.
  destruct (kend (k, hl, 1, bp) o 0) as [[[[k1 hl1] q1] bp1]|] eqn:EK; [|discriminate].
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:C; [|discriminate] end.
  intro H. apply Some_inj in H. injection H as <- <- <- <-. bz. intros rho Hr. cbn [toT fst qK]. unfold Tend. cbn [qK].
  assert (Eq' : N.to_nat (q + N.of_nat q1 - 1) = N.to_nat q + q1 - 1) by lia.
  split; [lia|]. split; [lia|].
  split; [rewrite kend_shift, (kend_rho _ _ _ _ _ _ _ rho EK), Eq' by lia; reflexivity|]. split; [lia|].
  replace (c - (c - 1))%Z with 1%Z by ring.
  pose proof (zlK_ge (k1, hl1, N.to_nat (q + N.of_nat q1 - 1), rho)) as ZG. cbn [qK] in ZG.
  pose proof (BQ_UU (N.to_nat q) ltac:(lia)) as BU. pose proof (p4_pos (N.to_nat q)) as PP.
  assert (EQ : (p4 (N.to_nat q) = p4 63 * p4 (N.to_nat q - 63))%Z) by (rewrite <- p4_addZ; f_equal; lia).
  pose proof (p4_pos (N.to_nat q - 63)) as P6.
  assert (LQ : (p4 63 <= p4 (N.to_nat q))%Z) by (rewrite EQ; assert (0 < p4 63)%Z by reflexivity; nia).
  assert (Mono : (4 * p4 (N.to_nat q) <= p4 (N.to_nat (q + N.of_nat q1 - 1)))%Z).
  { rewrite Eq'. pose proof (kend_q1 _ _ _ _ _ _ _ _ _ EK) as Q1. destruct q1 as [|[|q1]]; [lia|lia|].
    replace (N.to_nat q + S (S q1) - 1) with (S (N.to_nat q + q1)) by lia. rewrite p4S', p4_addZ. pose proof (p4_pos q1). nia. }
  unfold UU in *. change (2 ^ 32)%Z with 4294967296%Z in *.
  assert (4294967296 * 256 <= p4 63)%Z by (vm_compute; discriminate). lia.
Qed.
Definition cfull (t : cst) (xs : list itb) (ss : list sgb) : option (kd * nat * N * Z) :=
  match cchk t xs with
  | Some t1 => match csegs t1 ss with Some t2 => cendF t2 true | None => None end
  | None => None
  end.
Definition cfull1 (t : cst) (xs : list itb) (ss : list sgb) (r : kd * nat * N * Z) : bool :=
  match cfull t xs ss with
  | Some (k', hl', q', c') => let '(k0, hl0, q0, c0) := r in
      (match k', k0 with KE, KE | K1, K1 | KV, KV => true | _, _ => false end) && (hl' =? hl0) && (q' =? q0)%N && (c0 <=? c')%Z
  | None => false end.
Definition cfull4 (k : kd) (hl : nat) (q : N) (c : Z) (xs : list itb) (ss : list sgb) (r : kd * nat * N * Z) : bool :=
  forallb (fun bp => cfull1 (k, hl, bp, q, c) xs ss r) [0; 1; 2; 3].
Lemma cfull1_ok t xs ss k0 hl0 q0 c0 : cfull1 t xs ss (k0, hl0, q0, c0) = true -> exists c', (c0 <= c')%Z /\ cfull t xs ss = Some (k0, hl0, q0, c').
Proof.
  unfold cfull1. destruct (cfull t xs ss) as [[[[k' hl'] q'] c']|]; [|discriminate]. intro H. bz. apply N.eqb_eq in H1. subst.
  exists c'. split; [exact H0|]. destruct k', k0; try discriminate; reflexivity.
Qed.
Definition gapb (h : N) (rho : nat) (blo bhi : Z) : bool :=
  ((N.to_nat (h mod 4) =? rho) && (0 <? h)%N && (0 <=? blo)%Z && (blo <=? Z.of_N (N.log2 h))%Z && (Z.of_N (N.size h) <=? bhi)%Z)%bool.
Lemma gapb_ok h rho blo bhi : gapb h rho blo bhi = true -> inGZ h (rho, 2 ^ blo, 2 ^ bhi)%Z.
Proof.
  unfold gapb. intro H. bz. apply N.ltb_lt in H3. unfold inGZ, rN. split; [exact H|].
  pose proof (N.log2_spec h H3) as [L1 _]. pose proof (N.size_gt h) as L2.
  assert (A1 : (2 ^ Z.of_N (N.log2 h) <= Z.of_N h)%Z) by (rewrite <- (N2Z.inj_pow 2); lia).
  assert (A2 : (Z.of_N h < 2 ^ Z.of_N (N.size h))%Z) by (rewrite <- (N2Z.inj_pow 2); lia).
  pose proof (pow2_le blo (Z.of_N (N.log2 h)) ltac:(lia)). pose proof (pow2_le (Z.of_N (N.size h)) bhi ltac:(lia)). lia.
Qed.
Lemma dseg_split q0 k m : dsegN q0 (m + k) = dsegN (q0 + k) m ++ dsegN q0 k.
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [Nat.add dsegN app]. rewrite IH. do 2 f_equal. f_equal. lia.
Qed.
Fixpoint segsS (fuel : nat) (ss0 : list seg) (ss : list sgb) : bool :=
  match fuel with
  | O => false
  | S f =>
    match ss with
    | [] => match ss0 with [] => true | _ => false end
    | GBm rho blo bhi :: r => match ss0 with SG h :: t => gapb h rho blo bhi && segsS f t r | _ => false end
    | DBt q0 n :: r =>
        if (n =? 0)%N then segsS f ss0 r else
        match ss0 with
        | SG h :: t => (h =? 6 * lin3e0_fastphi.LpF (N.to_nat (q0 + n - 1)))%N && segsS f t (DBt q0 (n - 1) :: r)
        | SD a m :: t => (N.of_nat m <=? n)%N && (N.of_nat a =? q0 + (n - N.of_nat m))%N && segsS f t (DBt q0 (n - N.of_nat m) :: r)
        | [] => false
        end
    end
  end.
Lemma segsS_ok fuel : forall ss0 ss, segsS fuel ss0 ss = true -> segsOK (expand ss0) (map toSeg ss).
Proof.
  induction fuel as [|f IH]; intros ss0 ss H; [discriminate|]. cbn [segsS] in H.
  destruct ss as [|[rho blo bhi|q0 n] r].
  - destruct ss0; [reflexivity|discriminate].
  - destruct ss0 as [|[h|a m] t]; try discriminate. bz. cbn [map toSeg segsOK expand exps app].
    exists h, (expand t). split; [reflexivity|]. split; [exact (gapb_ok _ _ _ _ H)|exact (IH _ _ H0)].
  - destruct (n =? 0)%N eqn:E0.
    + apply N.eqb_eq in E0. subst n. cbn [map toSeg segsOK]. exists (expand ss0). split; [reflexivity|exact (IH _ _ H)].
    + apply N.eqb_neq in E0. destruct ss0 as [|[h|a m] t]; try discriminate; bz.
      * apply N.eqb_eq in H. pose proof (IH _ _ H0) as HR. cbn [map toSeg segsOK] in HR |- *. destruct HR as (t' & Et & HR).
        exists t'. split; [|exact HR]. cbn [expand exps app]. rewrite Et.
        replace (N.to_nat n) with (S (N.to_nat (n - 1))) by lia. cbn [dsegN app]. subst h. do 3 f_equal. lia.
      * apply N.eqb_eq in H1. pose proof (IH _ _ H0) as HR. cbn [map toSeg segsOK] in HR |- *. destruct HR as (t' & Et & HR).
        exists t'. split; [|exact HR]. cbn [expand exps]. rewrite Et, app_assoc.
        replace (N.to_nat n) with (m + N.to_nat (n - N.of_nat m)) by lia. rewrite dseg_split. do 3 f_equal. lia.
Qed.
Inductive kob := KA (ss0 : list seg) (g : N) | KB (p : nat) (g2 : N).
Definition toS (x : kob) : sobj := match x with KA ss0 g => OA (expand ss0) g | KB p g2 => OB p g2 end.
Definition kobb (o : kob) (x : itb) : bool :=
  match o, x with
  | KA ss0 g, JOc (OAb ss rho blo bhi) => segsS (2 * length ss0 + 2 * length ss + 4) ss0 ss && gapb g rho blo bhi
  | KB p g2, JOc (OBb p' rho blo bhi) => (N.of_nat p =? p')%N && gapb g2 rho blo bhi
  | _, _ => false
  end.
Fixpoint kobsb (os : list kob) (xs : list itb) : bool :=
  match os, xs with [], [] => true | o :: os', x :: xs' => kobb o x && kobsb os' xs' | _, _ => false end.
Lemma kobsb_ok os : forall xs, kobsb os xs = true -> exists ys, Forall2 inOB (map toS os) ys /\ map toIt xs = map JOb ys.
Proof.
  induction os as [|o os IH]; intros [|x xs] H; try discriminate.
  - exists (@nil objB). split; [constructor|reflexivity].
  - cbn [kobsb] in H. bz. destruct (IH xs H0) as (ys & F & E).
    destruct o as [ss0 g|p g2]; destruct x as [[ss rho blo bhi|p' rho blo bhi|ss rho blo bhi]|]; try discriminate; cbn [kobb] in H; bz.
    + exists (toOb (OAb ss rho blo bhi) :: ys). split; [cbn [map toS]; constructor; [split; [exact (segsS_ok _ _ _ H)|exact (gapb_ok _ _ _ _ H1)]|exact F]|cbn [map toIt]; rewrite E; reflexivity].
    + apply N.eqb_eq in H. exists (toOb (OBb p' rho blo bhi) :: ys). split; [cbn [map toS]; constructor; [split; [cbn; lia|exact (gapb_ok _ _ _ _ H1)]|exact F]|cbn [map toIt]; rewrite E; reflexivity].
Qed.
