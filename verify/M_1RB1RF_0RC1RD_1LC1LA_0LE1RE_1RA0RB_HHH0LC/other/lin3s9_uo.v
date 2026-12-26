From L3 Require lin3d25_window lin3e0_fastphi lin3e1b_fastphi2 lin3s2_train lin3s4_traing lin3s5_vdesc.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3s9_fresh lin3b2_fast.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition freshU (q p : nat) : N :=
  let j := N.of_nat (q - p) in
  let lp := LpN p in
  N.shiftl 1 (N.of_nat (2 * q + 3)) - 6 + (j + cellsW (blkN p (lp - (1 + j)))) - (j + cellsW (blkN p (lp - (3 + j)))).
Lemma freshU_eq q p T : findp 64 1 q = Some p -> freshU q p = lin3s5_vdesc.usedWQ (FO q T) (sF q) (sF q).
Proof.
  intro Hp. destruct (findp_spec 64 1 q p Hp) as (Hp1 & Hpq & HL).
  pose proof (usedWQ_fresh q T ltac:(lia)) as EU.
  assert (Eq : q = ((q - p) + p)%nat) by lia.
  pose proof (blk_top (q - p) p 1 ltac:(lia)) as EA.
  pose proof (blk_top (q - p) p 3 ltac:(lia)) as EB.
  rewrite <- Eq in EA, EB. rewrite EA, EB, !cellsW_top in EU.
  unfold freshU. cbv zeta. rewrite shiftl_LpN. unfold sF in *. pose proof (LpN_pos q).
  set (U := lin3s5_vdesc.usedWQ (FO q T) (2 * LpN q - 2) (2 * LpN q - 2)) in *. lia.
Qed.
Local Close Scope N_scope.
Definition UoQ (P : nat) : Z :=
  match findp 64 1 P with
  | Some p => Z.of_N (freshU P p)
  | None => lin3d25_window.UoN P
  end.
Theorem UoQ_eq P : UoQ P = lin3d25_window.UoN P.
Proof.
  unfold UoQ. destruct (findp 64 1 P) as [p|] eqn:Hp; [|reflexivity].
  unfold lin3d25_window.UoN. rewrite (freshU_eq P p t1 Hp).
  rewrite lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq. unfold sF. reflexivity.
Qed.
Definition freshW (P p : nat) : list nat :=
  (2 :: 0 :: dg (repeat pA (P - p) ++ blkN p (LpN p - (3 + N.of_nat (P - p))%N)) ++ [0])%nat.
Lemma phiONW2_fresh P : (1 <= P)%nat ->
  lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2)%N = (2 :: 0 :: dg (blkN P (LpN P - 3)%N) ++ [0])%nat.
Proof.
  intro HP. destruct P as [|p]; [lia|].
  assert (H5 : (5 <= LpN (S p))%N) by (rewrite LpN_S; pose proof (LpN_pos p); lia).
  unfold lin3e1b_fastphi2.phiONW2. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec (2 * LpN (S p) - 2) 0) as [E|_]; [lia|].
  destruct (N.leb_spec (2 * LpN (S p) - 2) (LpN (S p))) as [E|_]; [lia|].
  replace (2 * LpN (S p) - 2 - LpN (S p) - 1)%N with (LpN (S p) - 3)%N by lia.
  rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, blkFast_eq. reflexivity.
Qed.
Definition memOKQ (P : nat) (Dg : list nat) : bool :=
  match findp 64 1 P with
  | Some p => (Nat.leb 1 P && list_nat_eqb Dg (freshW P p))%bool
  | None => lin3s2_train.memOK P Dg
  end.
Theorem memOKQ_eq P Dg : memOKQ P Dg = lin3s2_train.memOK P Dg.
Proof.
  unfold memOKQ, lin3s2_train.memOK. destruct (findp 64 1 P) as [p|] eqn:Hp; [|reflexivity].
  destruct (findp_spec 64 1 P p Hp) as (Hp1 & HpP & HL).
  rewrite phiONW2_fresh by lia. f_equal. f_equal. unfold freshW. f_equal. f_equal. f_equal.
  assert (Eq : P = ((P - p) + p)%nat) by lia.
  pose proof (blk_top (P - p) p 3 ltac:(lia)) as EB. rewrite <- Eq in EB. rewrite EB. reflexivity.
Qed.
