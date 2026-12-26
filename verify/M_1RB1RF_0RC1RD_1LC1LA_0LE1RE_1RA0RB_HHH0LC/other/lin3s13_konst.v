From BusyCoq Require BB62.
From L3 Require lin3d14_kappa lin3d25_window lin3d39_inst lin3e0_fastphi lin3e1b_fastphi2 lin3m1_shed lin3m2_rcfg lin3m3_beven lin3m3_child lin3s2_train lin3s4_traing lin3s6_kd lin3s9_fresh lin3s9_uo.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s10_lm.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition SW13 (p : nat) : nat :=
  match lin3s9_fresh.findp 64 1 p with
  | Some p0 => (p - p0) + dsum (dg (blkN p0 (LpN p0 - (1 + N.of_nat (p - p0)))))
  | None => lin3m2_rcfg.SWF p
  end.
Lemma dsum_dgA j : dsum (dg (repeat pA j)) = j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. lia. Qed.
Theorem SW13_eq p : SW13 p = lin3m2_rcfg.SWF p.
Proof.
  unfold SW13. destruct (lin3s9_fresh.findp 64 1 p) as [p0|] eqn:Hp; [|reflexivity].
  destruct (lin3s9_fresh.findp_spec 64 1 p p0 Hp) as (H1 & H2 & HL).
  unfold lin3m2_rcfg.SWF. rewrite blkFast_eq.
  pose proof (lin3s9_fresh.blk_top (p - p0) p0 1 ltac:(lia)) as E.
  replace (p - p0 + p0) with p in E by lia. rewrite E, dg_app, lin3d14_kappa.dsum_app, dsum_dgA.
  replace (1 + N.of_nat (p - p0))%N with (N.of_nat (p - p0) + 1)%N by lia. reflexivity.
Qed.
Local Open Scope Z_scope.
Definition TN13 (P : nat) : Z := 3 * Z.of_nat P + 2 + (Z.of_nat (SW13 P) - Z.of_nat P).
Lemma TN13_eq P : TN13 P = lin3d25_window.TN P.
Proof. unfold TN13, lin3d25_window.TN. rewrite SW13_eq. reflexivity. Qed.
Definition c1N13 (P : nat) : Z := 2 * Z.of_nat P + Z.of_nat (SW13 P) + 4.
Definition cAN13 (P : nat) : Z :=
  (2 + Z.of_nat (SW13 (S P)) - Z.of_nat (SW13 P)) - (c1N13 (S P) - 4 * c1N13 P + 4).
Lemma cAN13_eq P : cAN13 P = lin3d39_inst.cAN P.
Proof.
  unfold cAN13, c1N13, lin3d39_inst.cAN, lin3d39_inst.betaN, lin3d39_inst.c1N, lin3d25_window.dN.
  rewrite !SW13_eq. reflexivity.
Qed.
Definition KturnF13 (p : nat) : Z :=
  Z.shiftl 1 (Z.of_nat (2 * p + 3)) - (2 + Z.of_nat (SW13 (S p)) - Z.of_nat (SW13 p)).
Lemma KturnF13_eq p : KturnF13 p = lin3m2_rcfg.KturnF p.
Proof. unfold KturnF13, lin3m2_rcfg.KturnF. rewrite !SW13_eq. reflexivity. Qed.
Definition KdF13 (q : nat) : Z :=
  match q with
  | O => 0
  | S _ => 8 + lin3s6_kd.geoK q - 2 * (Z.of_nat q - 1) - Z.of_nat (SW13 q) + Z.of_nat (SW13 1)
  end.
Lemma KdF13_eq q : KdF13 q = lin3m2_rcfg.KdF q.
Proof.
  rewrite <- lin3s6_kd.KdC_eq. unfold KdF13, lin3s6_kd.KdC. destruct q; [reflexivity|].
  rewrite !SW13_eq, <- !lin3s6_kd.SWQ_eq. reflexivity.
Qed.
Definition konst13 (P : nat) : Z * Z * Z * Z := (TN13 P, lin3s9_uo.UoQ P, cAN13 P, lin3s2_train.pw2 P).
Lemma konst13_eq P : konst13 P = lin3s2_train.konst P.
Proof. unfold konst13, lin3s2_train.konst. rewrite TN13_eq, lin3s9_uo.UoQ_eq, cAN13_eq. reflexivity. Qed.
Definition bevenChk13 (P : nat) (G H' : N) : option (Z * Z) :=
  let p1 := (P - 1)%nat in
  let up1 := lin3s9_uo.UoQ p1 in
  let e' := (Z.of_N G - lin3s9_uo.UoQ P - KturnF13 p1)%Z in
  let st := lin3s2_train.stepZ up1 (cAN13 p1) (lin3s2_train.pw2 p1) e' H' in
  if (Nat.leb 3 P && Z.leb 0 (e' + up1) && Z.leb e' (- TN13 p1) && Z.even e' && Z.leb 0 (st + up1) &&
      Z.leb (KdF13 p1) st)%bool
  then Some (e', st) else None.
Lemma bevenChk13_eq P G H' : bevenChk13 P G H' = lin3m3_beven.bevenChk P G H'.
Proof.
  unfold bevenChk13, lin3m3_beven.bevenChk.
  rewrite !lin3s9_uo.UoQ_eq, KturnF13_eq, cAN13_eq, TN13_eq, KdF13_eq. reflexivity.
Qed.
Definition g1chk13 (P : nat) (e : Z) (H : N) : option (Z * N) :=
  let s0 := (2 * lin3e0_fastphi.LpF P - 2)%N in
  let U := lin3s9_uo.UoQ P in
  if (Nat.leb 2 P && Z.leb e (- TN13 P) && Z.eqb (Z.modulo e 4) 1 && Z.leb 1 (U + e))%bool then
    let G := Z.to_N (U + e) in
    let k0 := lin3m3_child.jumpKW (lin3s4_traing.FO1 P) s0 (G - 1) in
    if (N.leb (k0 + 1) s0 && N.eqb (lin3m3_child.usedW (lin3s4_traing.FO1 P) s0 k0) (G - 1) &&
        N.eqb (lin3m3_child.usedW (lin3s4_traing.FO1 P) s0 (k0 + 1)) (G + 3))%bool then
      let s := (s0 - k0)%N in
      if (N.leb 2 s && N.leb (s - 1) (lin3e0_fastphi.LpF P) &&
          lin3m1_shed.c1w (lin3e1b_fastphi2.blkW2 P (s - 2)))%bool then
        let e' := (4 * e + (Z.of_N H - lin3s2_train.pw2 P) + cAN13 P - 24)%Z in
        if Z.leb 0 (U + e') then Some (e', Z.to_N (lin3s2_train.pw2 P - cAN13 P - 3 * e - 1 + 24))
        else None
      else None
    else None
  else None.
Lemma g1chk13_eq P e H : g1chk13 P e H = lin3s4_traing.g1chk P e H.
Proof. unfold g1chk13, lin3s4_traing.g1chk. rewrite lin3s9_uo.UoQ_eq, TN13_eq, cAN13_eq. reflexivity. Qed.
Fixpoint twalk2_13 (P : nat) (T U C W : Z) (e : Z) (R : list run) (acc : list N) (ng : nat) {struct R}
  : Z * list N * list run * nat :=
  match R with
  | (S1, k) :: R1 =>
    match R1 with
    | (S0, H) :: R2 =>
      if lin3s2_train.twOK T U C W k e H then
        twalk2_13 P T U C W (lin3s2_train.stepZ U C W e H) R2 (Z.to_N (W - C - 3 * e - 1) :: acc) ng
      else if N.eqb k 6 then
        match g1chk13 P e H with
        | Some (e', m) => twalk2_13 P T U C W e' R2 (m :: acc) (S ng)
        | None => (e, acc, R, ng)
        end
      else (e, acc, R, ng)
    | _ => (e, acc, R, ng)
    end
  | _ => (e, acc, R, ng)
  end.
Lemma twalk2_13_eq_n P T U C W n : forall R e acc ng, (length R <= n)%nat ->
  twalk2_13 P T U C W e R acc ng = lin3s4_traing.twalk2 P T U C W e R acc ng.
Proof.
  induction n as [|n IH]; intros R e acc ng HR.
  - destruct R; [reflexivity|cbn in HR; lia].
  - destruct R as [|[s k] R]; [reflexivity|].
    destruct s; [reflexivity|]. destruct R as [|[s2 H] R2]; [reflexivity|].
    cbn [twalk2_13 lin3s4_traing.twalk2]. destruct s2; [|reflexivity].
    cbn [length] in HR.
    destruct (lin3s2_train.twOK T U C W k e H).
    + apply IH. lia.
    + rewrite g1chk13_eq. destruct (N.eqb k 6); [|reflexivity].
      destruct (lin3s4_traing.g1chk P e H) as [[e' m]|]; [|reflexivity]. apply IH. lia.
Qed.
Lemma twalk2_13_eq P T U C W R e acc ng :
  twalk2_13 P T U C W e R acc ng = lin3s4_traing.twalk2 P T U C W e R acc ng.
Proof. apply (twalk2_13_eq_n P T U C W (length R)). lia. Qed.
Definition try_beven_v13 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  let P := vP v in
  if (vmem v && tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: (S1, m6) :: (S0, H') :: Rt =>
    if N.eqb m6 6 then
    match bevenChk13 P G H' with
    | Some (e', st) =>
      Some ((C, vL0 v, S1, lin3m3_beven.deathRunsL (lin3m3_beven.mshedBN P (vn v))
                             (Z.to_N (lin3m3_beven.mmemZ (P - 1) e') :: lin3m2_rcfg.MdeathN (P - 1) 2)
                             (Z.to_N (st - KdF13 (P - 1))) Rt), 0%N)
    | None => None
    end
    else None
  | _ => None
  end
  else None.
Lemma try_beven_v13_eq v c : try_beven_v13 v c = try_beven_v v c.
Proof.
  unfold try_beven_v13, try_beven_v. cbv zeta. destruct (_ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] G] [|[[] m6] [|[[] H'] Rt]]]; try reflexivity.
  destruct (N.eqb m6 6); [|reflexivity]. rewrite bevenChk13_eq, KdF13_eq. reflexivity.
Qed.
Definition try_train_v13 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let '(T', U, Cc, W) := konst13 P in
      let '(e', acc, R') := lin3s2_train.twalk T' U Cc W (Z.of_N G - U) Rt [] in
      match acc with
      | [] => None
      | _ => Some (lm_out (lin3s2_train.stkR acc (vL0 v)) 2 (vX v) t1 (pushn S0 (Z.to_N (U + e')) R'), 0%N)
      end
    | _ => None
    end
    else None
  else None.
Lemma try_train_v13_eq v c : try_train_v13 v c = try_train_v v c.
Proof.
  unfold try_train_v13, try_train_v. cbv zeta. destruct (N.eqb (vn v) 2); [|reflexivity].
  destruct (_ && _)%bool; [|reflexivity]. destruct (vR v) as [|[[] G] Rt]; try reflexivity.
  rewrite konst13_eq. reflexivity.
Qed.
Definition try_traing_v13 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let '(T', U, Cc, W) := konst13 P in
      let '(e', acc, R', ng) := twalk2_13 P T' U Cc W (Z.of_N G - U) Rt [] 0 in
      match ng with
      | O => None
      | _ => Some (lm_out (lin3s2_train.stkR acc (vL0 v)) 2 (vX v) t1 (pushn S0 (Z.to_N (U + e')) R'), 0%N)
      end
    | _ => None
    end
    else None
  else None.
Lemma try_traing_v13_eq v c : try_traing_v13 v c = try_traing_v v c.
Proof.
  unfold try_traing_v13, try_traing_v. cbv zeta. destruct (N.eqb (vn v) 2); [|reflexivity].
  destruct (_ && _)%bool; [|reflexivity]. destruct (vR v) as [|[[] G] Rt]; try reflexivity.
  rewrite konst13_eq. destruct (lin3s2_train.konst (vP v)) as [[[T' U] Cc] W].
  rewrite twalk2_13_eq. reflexivity.
Qed.
