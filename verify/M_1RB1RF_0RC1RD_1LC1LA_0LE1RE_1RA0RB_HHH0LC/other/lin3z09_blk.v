From L3 Require lin3e0_fastphi lin3e1b_fastphi2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3z04_blk.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive dls : Type := dYL (l : list (N * N)) | dY0 (l : dls) | dY1 (l : dls) | dY2 (l : dls) | dY3 (l : dls).
Fixpoint zer (n : nat) (a : dls) : dls := match n with O => a | S n' => zer n' (dY0 a) end.
Fixpoint mkS (n : nat) (t : positive) (a : dls) {struct n} : dls :=
  match n with
  | O => a
  | S n' => match t with
    | xH => zer n' (dY1 a) | xO xH => zer n' (dY2 a) | xI xH => zer n' (dY3 a)
    | xO (xO q) => mkS n' q (dY0 a) | xI (xO q) => mkS n' q (dY1 a) | xO (xI q) => mkS n' q (dY2 a) | xI (xI q) => mkS n' q (dY3 a)
    end
  end.
Section Y.
Variable cap : N.
Fixpoint un (a : dls) : list (N * N) :=
  match a with dYL l => l | dY0 l => (0, cap) :: un l | dY1 l => (1, cap) :: un l | dY2 l => (2, cap) :: un l | dY3 l => (3, cap) :: un l end.
Fixpoint mkU (n : nat) (t w low : N) (acc : list (N * N)) : dls :=
  match n with
  | O => dYL acc
  | S n' =>
    if cap <=? low then match t with N0 => zer n (dYL acc) | Npos p => mkS n p (dYL acc) end
    else let '(d, t') := dsplit t in mkU n' t' (N.min cap (4 * w)) (N.min cap (low + d * w)) ((d, low) :: acc)
  end.
Lemma mk_sat n : forall t w w' acc, mk cap n t w cap acc = mk cap n t w' cap acc.
Proof.
  induction n as [|n IH]; intros t w w' acc; [reflexivity|]. cbn [mk]. destruct (dsplit t) as [d t'].
  rewrite !(N.min_l cap (cap + _)) by lia. apply IH.
Qed.
Lemma mk_S n t w acc : mk cap (S n) t w cap acc = let '(d, t') := dsplit t in mk cap n t' w cap ((d, cap) :: acc).
Proof. cbn [mk]. destruct (dsplit t) as [d t']. rewrite (N.min_l cap (cap + _)) by lia. apply mk_sat. Qed.
Lemma zer_ok n : forall w a, un (zer n a) = mk cap n 0 w cap (un a).
Proof. induction n as [|n IH]; intros w a; [reflexivity|]. rewrite mk_S. cbn [dsplit zer]. rewrite (IH w). reflexivity. Qed.
Lemma mkS_ok n : forall t w a, un (mkS n t a) = mk cap n (Npos t) w cap (un a).
Proof.
  induction n as [|n IH]; intros t w a; [reflexivity|]. rewrite mk_S. cbn [mkS].
  destruct t as [[q|q|]|[q|q|]|]; cbn [dsplit]; first [rewrite (IH _ w)|rewrite (zer_ok _ w)]; reflexivity.
Qed.
Lemma mkU_ok n : forall t w low acc, low <= cap -> un (mkU n t w low acc) = mk cap n t w low acc.
Proof.
  induction n as [|n IH]; intros t w low acc Hl; [reflexivity|]. cbn [mkU].
  destruct (N.leb_spec cap low) as [H|H].
  - assert (low = cap) by lia. subst low. destruct t as [|p]; [apply (zer_ok (S n) w (dYL acc))|apply (mkS_ok (S n) p w (dYL acc))].
  - cbn [mk]. destruct (dsplit t) as [d t']. apply IH. lia.
Qed.
Fixpoint xwalkY (k : nat) (l : dls) (o : nat) {struct k} : list ps :=
  match k with
  | O => xwalk O (un l) (N.of_nat o)
  | S k' => match l with
    | dYL u => xwalk k u (N.of_nat o)
    | dY0 l' => pD :: xwalkY k' l' (S (S (S o)))
    | dY1 l' => pC :: xwalkY k' l' (S (S o))
    | dY2 l' => pB :: xwalkY k' l' (S (S (S (S o))))
    | dY3 l' => pA :: xwalkY k' l' (S (S (S o)))
    end
  end.
Lemma xw_sat k d l o : o + 8 <= cap -> xwalk (S k) ((d, cap) :: l) o =
  if d =? 0 then pD :: xwalk k l (o + 3) else if d =? 1 then pC :: xwalk k l (o + 2) else if d =? 2 then pB :: xwalk k l (o + 4) else pA :: xwalk k l (o + 3).
Proof.
  intro H. cbn [xwalk]. replace (cap <? o) with false by (symmetry; apply N.ltb_ge; lia). cbv zeta.
  replace (cap - o =? 1) with false by (symmetry; apply N.eqb_neq; lia). replace (cap - o =? 0) with false by (symmetry; apply N.eqb_neq; lia).
  replace (cap - o =? 2) with false by (symmetry; apply N.eqb_neq; lia). reflexivity.
Qed.
Lemma xwalkY_ok k : forall l o, N.of_nat o + 4 * N.of_nat k + 8 <= cap -> xwalkY k l o = xwalk k (un l) (N.of_nat o).
Proof.
  induction k as [|k IH]; intros l o H; [reflexivity|]. destruct l as [u|l|l|l|l]; [reflexivity| | | |];
    cbn [xwalkY un]; rewrite xw_sat by lia; cbn [N.eqb Pos.eqb]; rewrite IH by lia; do 2 f_equal; lia.
Qed.
Fixpoint cw (K : N) (k : nat) (l : dls) (nb nc : nat) {struct k} : N :=
  let fin u := let j := K - N.of_nat k in let e := j + N.of_nat nb - N.of_nat nc in e + cellsW (xwalk k u (2 * j + e)) in
  match k with
  | O => fin (un l)
  | S k' => match l with
    | dYL u => fin u
    | dY0 l' => cw K k' l' nb nc
    | dY1 l' => cw K k' l' nb (S nc)
    | dY2 l' => cw K k' l' (S nb) nc
    | dY3 l' => cw K k' l' nb nc
    end
  end.
Lemma cw_ok K k : forall l nb nc j, K = j + N.of_nat k -> N.of_nat nc + N.of_nat nb <= j -> 3 * j + N.of_nat nb + 4 * N.of_nat k + 8 <= cap ->
  cw K k l nb nc = j + N.of_nat nb - N.of_nat nc + cellsW (xwalk k (un l) (3 * j + N.of_nat nb - N.of_nat nc)).
Proof.
  induction k as [|k IH]; intros l nb nc j HK Hc Hcap.
  - cbn [cw]. cbv zeta. replace (K - N.of_nat 0) with j by lia.
    replace (2 * j + (j + N.of_nat nb - N.of_nat nc)) with (3 * j + N.of_nat nb - N.of_nat nc) by lia. reflexivity.
  - destruct l as [u|l|l|l|l]; cbn [cw]; cbv zeta.
    1: replace (K - N.of_nat (S k)) with j by lia;
      replace (2 * j + (j + N.of_nat nb - N.of_nat nc)) with (3 * j + N.of_nat nb - N.of_nat nc) by lia; reflexivity.
    all: rewrite (IH _ _ _ (j + 1)) by lia; cbn [un]; rewrite xw_sat by lia; cbn [N.eqb Pos.eqb cellsW ccl].
    all: match goal with |- _ + cellsW (xwalk ?kk ?ll ?a) = _ + (_ + cellsW (xwalk ?kk ?ll ?b)) => replace a with b by lia end; lia.
Qed.
End Y.
Definition okY (P : nat) (rho : N) : bool :=
  if Nat.ltb K0 P then if rho <? lin3e0_fastphi.LpF P then 4 * N.of_nat P + 64 <=? 1073741824 else false else false.
Definition dgsY (P : nat) (rho : N) : dls := mkU (4 * N.of_nat P + 64) (S P) (3 * rho + 1) 1 0 [].
Definition blkY (P : nat) (rho : N) : list ps :=
  if okY P rho then xwalkY (4 * N.of_nat P + 64) (P - K0) (dgsY P rho) 0 else blkX P rho.
Definition cellY (P : nat) (rho : N) : N :=
  if okY P rho then cw (4 * N.of_nat P + 64) (N.of_nat (P - K0)) (P - K0) (dgsY P rho) 0 0 else cellsW (blkX P rho).
Lemma okY_blk P rho : okY P rho = true ->
  xwalk (P - K0) (un (4 * N.of_nat P + 64) (dgsY P rho)) 0 = blkN P rho.
Proof.
  intro H. rewrite <- blkX_N. unfold okY in H. unfold blkX, dgsY.
  destruct (Nat.ltb K0 P); [|discriminate]. destruct (rho <? lin3e0_fastphi.LpF P); [|discriminate].
  cbv zeta. rewrite H, mkU_ok by lia. reflexivity.
Qed.
Theorem blkY_eq P rho : blkY P rho = blkN P rho.
Proof.
  unfold blkY. destruct (okY P rho) eqn:E; [|apply blkX_N]. rewrite <- (okY_blk P rho E). apply (xwalkY_ok _ _ _ O). lia.
Qed.
Theorem cellY_eq P rho : cellY P rho = cellsW (blkN P rho).
Proof.
  unfold cellY. destruct (okY P rho) eqn:E; [|rewrite blkX_N; reflexivity]. rewrite (cw_ok _ _ _ _ _ _ 0) by lia.
  change (3 * 0 + N.of_nat 0 - N.of_nat 0) with 0. rewrite (okY_blk P rho E). lia.
Qed.
Theorem blkY_W2 P rho : blkY P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof. rewrite blkY_eq, lin3e1b_fastphi2.blkW2_eq. symmetry. apply lin3e0_fastphi.blkW_eq. Qed.
