From L3 Require lin3e23_val2 lin3m2_rcfg lin3s6_kd.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3d18_frame lin3d25_comp lin3d27_death lin3e22_chk lin3e65_lock lin3e35_kap lin3e35_cst.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e72_ind lin3e74_c0 lin3e23_end lin3e23_val3 lin3e74_rec.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma UO_le P s : (s <= 2 * Lp P)%nat -> lin3d18_frame.UO P t1 s <= 4 * Z.of_nat s.
Proof.
  induction s as [|s IH]; intro Hs; [rewrite lin3d18_frame.UO_zero; lia|].
  destruct (lin3d18_frame.UO_step P t1 (S s) (or_intror eq_refl) ltac:(lia)) as (c & E & Hc & _).
  replace (S s - 1)%nat with s in E by lia. specialize (IH ltac:(lia)). lia.
Qed.
Lemma KdU_bnd q : (1 <= q)%nat -> lin3d27_death.Kd q + lin3d25_comp.Uout q + 4 <= 10 * Z.of_N (LpN q).
Proof.
  intro Hq. rewrite <- lin3m2_rcfg.KdF_eq, <- lin3s6_kd.KdC_eq, (lin3e35_cst.KdC_gen q Hq).
  pose proof (UO_le q (2 * Lp q - 2) ltac:(lia)) as U. fold (lin3d25_comp.Uout q) in U.
  pose proof (LpN_eq q) as EL. pose proof (Lp_pos q). lia.
Qed.
Definition roomNeed (n : nat) : Z :=
  let p := lp (seqL n) in let K := KfL p in
  10 * Z.of_N (LpN (P0K (S n + 2))) + 4 + (EvEK p (lin3e23_end.x0N (S n + 2)) + 2 * Z.of_nat (2 * p + 4) + Z.of_N (gBv K)) + Z.of_N (cOvv K).
Theorem room_all n Fb0 : roomNeed n <= Z.of_N Fb0 ->
  lin3d27_death.Kd (P0K (S n + 2)) + lin3d25_comp.Uout (P0K (S n + 2)) + 4 <=
  gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0.
Proof.
  unfold roomNeed, gK. cbv zeta. intro H.
  pose proof (KdU_bnd (P0K (S n + 2)) ltac:(unfold P0K; lia)). lia.
Qed.
Definition roomB (n : nat) (Fb0 : N) : bool := (roomNeed n <=? Z.of_N Fb0) && (4100 <=? Fb0)%N &&
  (EvEK (lp (seqL n)) (lin3e23_end.x0N (S n + 2)) + 6 * Z.of_nat (lp (seqL n)) + 20 <=? Z.of_N Fb0).
Lemma roomB_ok n Fb0 : roomB n Fb0 = true -> roomNeed n <= Z.of_N Fb0 /\ Good0 (S n) (seqL n) Fb0.
Proof.
  unfold roomB. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1, H3. apply N.leb_le in H2. split; [exact H1|]. split; [exact H2 | exact H3].
Qed.
Lemma room3 : roomB 0 lin3e23_val2.Fb00_e2 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma room4 : roomB 1 lin3e23_val3.Fb00_e3 = true.
Proof. unfold roomB, roomNeed. rewrite seq1_eq. cbn [lp setM]. vm_compute. reflexivity. Qed.
