From L3 Require lin3c4_cdiv lin3e1b_fastphi2 lin3e47_chain.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s9_blk lin3s10_blk lin3s22_wide.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition okCD (P : nat) (w : list ps) : bool :=
  if nfb w then lin3c4_cdiv.critb8D P (TvF w) (sD w)
  else match rv w with
       | pDp :: ru => let u := rv ru in (nfb u && lin3c4_cdiv.critb8D (P - 1) (TvF u) (sD u))%bool
       | _ => false
       end.
Lemma okCD_eq P w : okCD P w = okC P w.
Proof. unfold okCD, okC. rewrite !lin3c4_cdiv.critb8D_eq. destruct (nfb w); [reflexivity|]. destruct (rv w) as [|[] ru]; try reflexivity. cbv zeta. rewrite lin3c4_cdiv.critb8D_eq. reflexivity. Qed.
Definition checkWD (P : nat) (rho : N) (w : list ps) : bool :=
  (Nat.eqb (length w) P && (TvF w + sD w =? 3 * rho) && okCD P w)%bool.
Lemma checkWD_eq P rho w : checkWD P rho w = checkW P rho w.
Proof. unfold checkWD, checkW. rewrite okCD_eq. reflexivity. Qed.
Definition candD (P : nat) (y : N) : list ps :=
  let ds := digN (N.shiftr y 2) in
  map pairOf (rv (ds ++ repeat 0 (P - length ds)%nat)).
Lemma candD_eq P y : candD P y = cand P y.
Proof. unfold candD, cand. rewrite (N.shiftr_div_pow2 y 2). reflexivity. Qed.
Definition candsD (P : nat) (rho : N) : list (list ps) :=
  let y := 3 * rho in
  let w0 := candD P y in
  let w1 := candD P (y - sD w0) in
  let w2 := candD P (y - sD w1) in
  let w3 := candD P (y - sD (frz w2)) in
  [w2; frz w2; w3; frz w3].
Lemma candsD_eq P rho : candsD P rho = cands P rho.
Proof. unfold candsD, cands. cbv zeta. rewrite !candD_eq. reflexivity. Qed.
Fixpoint firstOKD (P : nat) (rho : N) (ws : list (list ps)) : option (list ps) :=
  match ws with
  | [] => None
  | w :: ws' => if checkWD P rho w then Some w else firstOKD P rho ws'
  end.
Lemma firstOKD_eq P rho ws : firstOKD P rho ws = firstOK P rho ws.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn [firstOKD firstOK]. rewrite checkWD_eq, IH. reflexivity. Qed.
Definition blkMidChkD (P k : nat) (rho : N) (u : list ps) : option (list ps) :=
  if (Nat.eqb (length u + k) P && nfb u)%bool then
    let b := valTop u k in
    if b <=? rho then
      let r := rho - b in
      if r <? LpN k then
        match nfAbove 64 k r with
        | Some v' =>
          if (Nat.eqb (length v') k && nfb v' && (r <=? valW v') &&
              lin3c4_cdiv.critb8D P (TvF (u ++ v')) (sD (u ++ v')))%bool
          then Some (u ++ blkN k r) else None
        | None => None
        end
      else None
    else None
  else None.
Lemma blkMidChkD_eq P k rho u : blkMidChkD P k rho u = blkMidChk P k rho u.
Proof.
  unfold blkMidChkD, blkMidChk. destruct (_ && _)%bool; [|reflexivity]. cbv zeta.
  destruct (valTop u k <=? rho); [|reflexivity]. destruct (rho - valTop u k <? LpN k); [|reflexivity].
  destruct (nfAbove 64 k (rho - valTop u k)) as [v'|]; [|reflexivity]. rewrite lin3c4_cdiv.critb8D_eq. reflexivity.
Qed.
Definition uCandD (P k : nat) (rho s : N) : list ps :=
  let ds := digN (N.shiftr (3 * rho - s) (2 * N.of_nat (S k))) in
  map pairOf (rv (ds ++ repeat 0 (P - k - length ds)%nat)).
Lemma uCandD_eq P k rho s : uCandD P k rho s = uCand P k rho s.
Proof. unfold uCandD, uCand. rewrite N.shiftr_div_pow2, <- lin3c4_cdiv.pow4_2. reflexivity. Qed.
Definition uCandsD (P k : nat) (rho : N) : list (list ps) :=
  let u1 := uCandD P k rho 0 in
  let u2 := uCandD P k rho (sD u1) in
  let u3 := uCandD P k rho (sD u2) in
  let u4 := uCandD P k rho (sD u3) in
  [u3; u4].
Lemma uCandsD_eq P k rho : uCandsD P k rho = uCands P k rho.
Proof. unfold uCandsD, uCands. cbv zeta. rewrite !uCandD_eq. reflexivity. Qed.
Fixpoint firstMidD (P k : nat) (rho : N) (us : list (list ps)) : option (list ps) :=
  match us with
  | [] => None
  | u :: us' => match blkMidChkD P k rho u with Some w => Some w | None => firstMidD P k rho us' end
  end.
Lemma firstMidD_eq P k rho us : firstMidD P k rho us = firstMid P k rho us.
Proof. induction us as [|u us IH]; [reflexivity|]. cbn [firstMidD firstMid]. rewrite blkMidChkD_eq, IH. reflexivity. Qed.
Fixpoint iterGD (fuel P : nat) (rho y : N) (w : list ps) (fz : bool) : option (list ps) :=
  match fuel with
  | O => None
  | S f =>
    let c := if fz then frz w else w in
    if checkG P rho c then Some c else iterGD f P rho y (candD P (y - sD c)) fz
  end.
Lemma iterGD_eq fuel P rho y : forall w fz, iterGD fuel P rho y w fz = iterG fuel P rho y w fz.
Proof. induction fuel as [|f IH]; intros w fz; [reflexivity|]. cbn [iterGD iterG]. cbv zeta. rewrite candD_eq, IH. reflexivity. Qed.
Definition firstGD (P : nat) (rho : N) : option (list ps) :=
  let y := 3 * rho in
  match iterGD 5 P rho y (candD P y) false with
  | Some w => Some w
  | None => iterGD 6 P rho y (candD P y) true
  end.
Lemma firstGD_eq P rho : firstGD P rho = firstG P rho.
Proof. unfold firstGD, firstG. cbv zeta. rewrite !iterGD_eq, !candD_eq. reflexivity. Qed.
Definition blkDD (P : nat) (rho : N) : list ps :=
  match blkTop P rho with
  | Some w => w
  | None =>
    match firstOKD P rho (candsD P rho) with
    | Some w => w
    | None =>
      match firstMidD P KMID rho (uCandsD P KMID rho) with
      | Some w => w
      | None =>
        match firstGD P rho with
        | Some w => w
        | None => lin3e1b_fastphi2.blkW2 P rho
        end
      end
    end
  end.
Lemma blkDD_eq P rho : blkDD P rho = blkD P rho.
Proof. unfold blkDD, blkD. rewrite firstOKD_eq, candsD_eq, firstMidD_eq, uCandsD_eq, firstGD_eq. reflexivity. Qed.
Definition blkED (P : nat) (rho : N) : list ps :=
  match P with
  | S p => if rho =? 0 then pDp :: blkDD p (LpF p - 1) else blkDD P rho
  | O => blkDD P rho
  end.
Theorem blkED_eq P rho : blkED P rho = blkE P rho.
Proof. unfold blkED, blkE. destruct P as [|p]; rewrite ?blkDD_eq; reflexivity. Qed.
Definition blkH2 (P : nat) (rho : N) : list ps :=
  if Nat.ltb lin3e0_fastphi.K0 P then
    let ds0 := lin3e0_fastphi.digN (3 * rho + 1) in
    if Nat.leb (length ds0) (S P) then
      let ds := ds0 ++ repeat 0%N (S P - length ds0) in
      let jm := lin3e0_fastphi.fnz ds 0 in
      match lin3e1b_fastphi2.walkF (rev_append ds []) P jm (lin3e0_fastphi.lowv ds lin3e0_fastphi.K0) false 0 (P - lin3e0_fastphi.K0) (Nat.leb P jm) (P - jm) with
      | Some (ws, m, dl) => ws ++ blkN lin3e0_fastphi.K0 ((lin3e0_fastphi.Vm ds m lin3e0_fastphi.K0 - dl - 1) / 3)
      | None => blkED P rho
      end
    else blkED P rho
  else blkN P rho.
Lemma blkH2_eqH P rho : blkH2 P rho = lin3e47_chain.blkH P rho.
Proof. unfold blkH2, lin3e47_chain.blkH. rewrite blkED_eq. reflexivity. Qed.
Lemma blkH2_eq P rho : blkH2 P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof. rewrite blkH2_eqH. apply lin3e47_chain.blkH_eq. Qed.
