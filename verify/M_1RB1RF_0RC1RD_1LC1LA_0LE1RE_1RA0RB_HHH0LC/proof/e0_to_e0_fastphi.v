(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith Lia.
From L3 Require lin3b1_jump.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3z04_blk.
Import lin3k_phi lin3b1_jump.
Definition dsplit (t : N) : N * N :=
  match t with
  | N0 => (0, 0)
  | Npos p => match p with
    | xH => (1, 0) | xO xH => (2, 0) | xI xH => (3, 0)
    | xO (xO q) => (0, Npos q) | xI (xO q) => (1, Npos q) | xO (xI q) => (2, Npos q) | xI (xI q) => (3, Npos q)
    end
  end.
Lemma dsplit_ok t : let '(d, t') := dsplit t in t = 4 * t' + d /\ d < 4.
Proof. destruct t as [|p]; [cbn; lia|]. destruct p as [[q|q|]|[q|q|]|]; cbn [dsplit]; lia. Qed.
Lemma pow_L n : 4 ^ N.of_nat (S n) = 3 * LpN n + 1.
Proof. induction n as [|n IH]; [reflexivity|]. rewrite Nat2N.inj_succ, N.pow_succ_r', IH. cbn [LpN]. lia. Qed.
End lin3z04_blk.

Module lin3e0_fastphi.
Import lin3k_phi lin3b1_jump.
Fixpoint lpos (p : nat) : positive := match p with O => xH | S p' => xI (xO (lpos p')) end.
Definition LpF (p : nat) : N := Npos (lpos p).
Lemma LpF_eq p : LpF p = LpN p.
Proof.
  induction p as [|p IH]; [reflexivity|]. unfold LpF in *. cbn [lpos LpN]. rewrite <- IH. lia.
Qed.
Lemma LpN_q p : 3 * LpN p + 1 = 4 ^ N.of_nat (S p).
Proof. symmetry. apply lin3z04_blk.pow_L. Qed.
Lemma blkN_x p rho : let l := LpN p in
  blkN (S p) rho =
  (if rho =? 0 then pDp :: blkN p (l - 1)
   else if rho <=? l then pD :: blkN p (rho - 1)
   else if rho <=? 2 * l then pC :: blkN p (rho - l - 1)
   else if rho =? 2 * l + 1 then pBp :: blkN p (l - 1)
   else if rho <=? 3 * l + 1 then pB :: blkN p (rho - 2 * l - 2)
   else pA :: blkN p (rho - 3 * l - 2)).
Proof. reflexivity. Qed.
Definition blkW := blkFast.
Theorem blkW_eq P rho : blkW P rho = blkN P rho.
Proof. apply blkFast_eq. Qed.
Definition maxSNW (F : fam) : N :=
  match F with FE P _ | FVE P => LpF P - 1 | FO P _ | FVO P => 2 * LpF P end.
Lemma blkW_fast P rho : blkW P rho = blkFast P rho.
Proof. reflexivity. Qed.
Theorem maxSNW_eq F : maxSNW F = maxSN F.
Proof. destruct F; cbn [maxSNW maxSN]; rewrite LpF_eq; reflexivity. Qed.
End lin3e0_fastphi.
